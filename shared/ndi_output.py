"""
NDI Output for Timeline Editor and Timeline Player.

Provides a lightweight NDI sender that works with raw BGRA byte buffers
(no PyQt6 dependency). Uses the same NDI runtime DLL as Lighting Designer.

Usage:
    from shared.ndi_output import NDI_AVAILABLE, NDISenderRaw, get_ndi_status

    if NDI_AVAILABLE:
        sender = NDISenderRaw("TimelineEditor", 1280, 720, 30)
        sender.send_frame_bgra(bgra_bytes, 1280, 720, 1280 * 4)
        sender.destroy()
"""

from __future__ import annotations

import ctypes
import ctypes.wintypes
import os
import sys
import threading
from typing import Optional

# ---------------------------------------------------------------------------
#  Locate NDI runtime (same search as lighting_designer/ndi_sender.py)
# ---------------------------------------------------------------------------

_ndi_dll: Optional[ctypes.CDLL] = None
NDI_AVAILABLE: bool = False
_NDI_LOAD_ERROR: str = ""
_DLL_NAME = "Processing.NDI.Lib.x64.dll"


def _find_ndi_dll() -> Optional[str]:
    """Return path to the NDI DLL, or None."""
    # 1. PyInstaller bundled
    if getattr(sys, 'frozen', False):
        app_dir = os.path.dirname(sys.executable)
        for sub in ("", "_internal", "libs", "_internal/libs",
                     "_internal/lighting_designer/libs"):
            candidate = os.path.join(app_dir, sub, _DLL_NAME)
            if os.path.isfile(candidate):
                return candidate
    # 2. Source tree: lighting_designer/libs/
    src_dir = os.path.dirname(os.path.abspath(__file__))
    for rel in (
        os.path.join("..", "lighting_designer", "libs"),
        os.path.join("lighting_designer", "libs"),
        "libs",
    ):
        candidate = os.path.join(src_dir, rel, _DLL_NAME)
        if os.path.isfile(candidate):
            return candidate
    # 3. NDI environment variables
    for var in ("NDI_RUNTIME_DIR_V6", "NDI_RUNTIME_DIR_V5"):
        d = os.environ.get(var, "")
        if d:
            candidate = os.path.join(d, _DLL_NAME)
            if os.path.isfile(candidate):
                return candidate
    # 4. Common install locations
    for prog in (
        os.environ.get("ProgramFiles", r"C:\Program Files"),
        os.environ.get("ProgramFiles(x86)", r"C:\Program Files (x86)"),
    ):
        for sub in ("NDI\\NDI 6 Runtime\\v6", "NDI\\NDI 5 Runtime\\v5",
                     "NDI\\NDI 6 Tools\\Runtime\\v6", "NDI\\NDI 5 Tools\\Runtime\\v5",
                     "NewTek\\NDI 6 Runtime\\v6", "NewTek\\NDI 5 Runtime\\v5"):
            candidate = os.path.join(prog, sub, _DLL_NAME)
            if os.path.isfile(candidate):
                return candidate
    return None


def _try_load_ndi():
    global _ndi_dll, NDI_AVAILABLE, _NDI_LOAD_ERROR
    try:
        path = _find_ndi_dll()
        if path is None:
            _NDI_LOAD_ERROR = (
                "NDI runtime not found. Install NDI Tools from https://ndi.video/tools/"
            )
            return
        _ndi_dll = ctypes.CDLL(path)
        NDI_AVAILABLE = True
    except Exception as exc:
        _NDI_LOAD_ERROR = f"Failed to load NDI DLL: {exc}"
        NDI_AVAILABLE = False


_try_load_ndi()


def get_ndi_status() -> str:
    """Human-readable NDI availability status."""
    if NDI_AVAILABLE:
        return "NDI runtime loaded \u2014 ready to send"
    return _NDI_LOAD_ERROR or "NDI not available"


# ---------------------------------------------------------------------------
#  NDI C-API structures
# ---------------------------------------------------------------------------

class _NDISendCreateT(ctypes.Structure):
    _fields_ = [
        ("p_ndi_name", ctypes.c_char_p),
        ("p_groups", ctypes.c_char_p),
        ("clock_video", ctypes.c_bool),
        ("clock_audio", ctypes.c_bool),
    ]


NDIlib_FourCC_video_type_BGRA = (
    ord('B') | (ord('G') << 8) | (ord('R') << 16) | (ord('A') << 24)
)
NDIlib_frame_format_type_progressive = 1


class _NDIVideoFrameV2(ctypes.Structure):
    _fields_ = [
        ("xres", ctypes.c_int),
        ("yres", ctypes.c_int),
        ("FourCC", ctypes.c_int),
        ("frame_rate_N", ctypes.c_int),
        ("frame_rate_D", ctypes.c_int),
        ("picture_aspect_ratio", ctypes.c_float),
        ("frame_format_type", ctypes.c_int),
        ("timecode", ctypes.c_int64),
        ("p_data", ctypes.c_void_p),
        ("line_stride_in_bytes", ctypes.c_int),
        ("p_metadata", ctypes.c_char_p),
        ("timestamp", ctypes.c_int64),
    ]


# ---------------------------------------------------------------------------
#  Raw NDI Sender (no PyQt6 dependency)
# ---------------------------------------------------------------------------

class NDISenderRaw:
    """NDI sender that accepts raw BGRA byte buffers."""

    _FAILURE_THRESHOLD = 10

    def __init__(self, source_name: str = "Timeline Video",
                 width: int = 1280, height: int = 720, fps: int = 30,
                 bind_ip: str = ""):
        self._source_name = source_name.encode("utf-8")
        self._width = width
        self._height = height
        self._fps = fps
        self._bind_ip = bind_ip
        self._send_instance = None
        self._initialized = False
        self._frame_count = 0
        self._consecutive_failures = 0
        self._frame_buf = None  # kept alive across calls

        if NDI_AVAILABLE and _ndi_dll is not None:
            self._init_ndi()

    def _init_ndi(self):
        try:
            if self._bind_ip:
                os.environ['NDILIB_BIND_IP'] = self._bind_ip
            else:
                os.environ.pop('NDILIB_BIND_IP', None)

            init_fn = _ndi_dll.NDIlib_initialize
            init_fn.restype = ctypes.c_bool
            if not init_fn():
                return

            create_desc = _NDISendCreateT(
                p_ndi_name=self._source_name,
                p_groups=None,
                clock_video=False,
                clock_audio=False,
            )
            try:
                create_fn = _ndi_dll.NDIlib_send_create_v2
            except AttributeError:
                create_fn = _ndi_dll.NDIlib_send_create
            create_fn.restype = ctypes.c_void_p
            create_fn.argtypes = [ctypes.POINTER(_NDISendCreateT)]
            self._send_instance = create_fn(ctypes.byref(create_desc))
            if self._send_instance:
                self._initialized = True
                print(f"[NDI] Sender created: {self._source_name.decode()}")
        except Exception as exc:
            print(f"[NDI] Init failed: {exc}")
            self._initialized = False

    @property
    def is_active(self) -> bool:
        return self._initialized and self._send_instance is not None

    @property
    def is_healthy(self) -> bool:
        return self.is_active and self._consecutive_failures < self._FAILURE_THRESHOLD

    def reinitialize(self) -> bool:
        """Recreate the NDI send instance after failures."""
        if self._send_instance and _ndi_dll is not None:
            try:
                fn = _ndi_dll.NDIlib_send_destroy
                fn.argtypes = [ctypes.c_void_p]
                fn.restype = None
                fn(self._send_instance)
            except Exception:
                pass
            self._send_instance = None
            self._initialized = False
        self._consecutive_failures = 0
        self._frame_count = 0

        if _ndi_dll is None:
            return False

        try:
            init_fn = _ndi_dll.NDIlib_initialize
            init_fn.restype = ctypes.c_bool
            init_fn()

            create_desc = _NDISendCreateT(
                p_ndi_name=self._source_name,
                p_groups=None,
                clock_video=False,
                clock_audio=False,
            )
            try:
                create_fn = _ndi_dll.NDIlib_send_create_v2
            except AttributeError:
                create_fn = _ndi_dll.NDIlib_send_create
            create_fn.restype = ctypes.c_void_p
            create_fn.argtypes = [ctypes.POINTER(_NDISendCreateT)]
            self._send_instance = create_fn(ctypes.byref(create_desc))
            if self._send_instance:
                self._initialized = True
                print(f"[NDI] Reinitialized successfully")
            else:
                print("[NDI] Reinitialize — send_create returned NULL")
        except Exception as exc:
            print(f"[NDI] Reinitialize failed: {exc}")
            self._initialized = False
        return self.is_active

    def send_frame_bgra(self, data: bytes, width: int, height: int,
                        stride: int):
        """Send a raw BGRA frame via NDI.

        Args:
            data: BGRA pixel data (bytes or ctypes buffer)
            width: Frame width in pixels
            height: Frame height in pixels
            stride: Line stride in bytes (typically width * 4)
        """
        if not self.is_active:
            return
        try:
            # Keep a ctypes buffer alive for the duration of the send
            self._frame_buf = (ctypes.c_char * len(data)).from_buffer_copy(data)
            data_addr = ctypes.addressof(self._frame_buf)

            tc = int(self._frame_count * (10_000_000 / max(1, self._fps)))
            self._frame_count += 1

            frame = _NDIVideoFrameV2(
                xres=width,
                yres=height,
                FourCC=NDIlib_FourCC_video_type_BGRA,
                frame_rate_N=self._fps,
                frame_rate_D=1,
                picture_aspect_ratio=float(width) / float(height) if height else 16.0 / 9.0,
                frame_format_type=NDIlib_frame_format_type_progressive,
                timecode=tc,
                p_data=data_addr,
                line_stride_in_bytes=stride,
                p_metadata=None,
                timestamp=0,
            )

            send_fn = _ndi_dll.NDIlib_send_send_video_v2
            send_fn.argtypes = [ctypes.c_void_p, ctypes.POINTER(_NDIVideoFrameV2)]
            send_fn.restype = None
            send_fn(self._send_instance, ctypes.byref(frame))
            self._consecutive_failures = 0
        except Exception as exc:
            self._consecutive_failures += 1
            if self._consecutive_failures <= 3 or self._consecutive_failures % 30 == 0:
                print(f"[NDI] send_frame error #{self._consecutive_failures}: {exc}")

    def send_frame_direct(self, data_ptr: int, width: int, height: int,
                          stride: int):
        """Zero-copy send: *data_ptr* is a ctypes-addressof integer.

        The caller must guarantee the buffer stays valid for this call.
        """
        if not self.is_active:
            return
        try:
            tc = int(self._frame_count * (10_000_000 / max(1, self._fps)))
            self._frame_count += 1

            frame = _NDIVideoFrameV2(
                xres=width,
                yres=height,
                FourCC=NDIlib_FourCC_video_type_BGRA,
                frame_rate_N=self._fps,
                frame_rate_D=1,
                picture_aspect_ratio=float(width) / float(height) if height else 16.0 / 9.0,
                frame_format_type=NDIlib_frame_format_type_progressive,
                timecode=tc,
                p_data=data_ptr,
                line_stride_in_bytes=stride,
                p_metadata=None,
                timestamp=0,
            )
            send_fn = _ndi_dll.NDIlib_send_send_video_v2
            send_fn.argtypes = [ctypes.c_void_p, ctypes.POINTER(_NDIVideoFrameV2)]
            send_fn.restype = None
            send_fn(self._send_instance, ctypes.byref(frame))
            self._consecutive_failures = 0
        except Exception as exc:
            self._consecutive_failures += 1
            if self._consecutive_failures <= 3 or self._consecutive_failures % 30 == 0:
                print(f"[NDI] send_frame_direct error #{self._consecutive_failures}: {exc}")

    def destroy(self, timeout: float = 3.0):
        """Release NDI resources (non-blocking)."""
        send_inst = self._send_instance
        self._send_instance = None
        self._initialized = False

        if send_inst is None or _ndi_dll is None:
            return

        def _blocking():
            try:
                fn = _ndi_dll.NDIlib_send_destroy
                fn.argtypes = [ctypes.c_void_p]
                fn.restype = None
                fn(send_inst)
            except Exception:
                pass
            try:
                _ndi_dll.NDIlib_destroy()
            except Exception:
                pass

        t = threading.Thread(target=_blocking, daemon=True)
        t.start()
        t.join(timeout=timeout)

    def __del__(self):
        try:
            self.destroy(timeout=1.0)
        except Exception:
            pass
