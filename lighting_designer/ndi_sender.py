"""
NDI Sender — ctypes-based NDI output for the Visualizer.

Uses the NDI® runtime DLL directly via ctypes so no compiled extension is
needed.  If the NDI runtime is not installed the module degrades gracefully
and ``NDI_AVAILABLE`` will be ``False``.

Requirements:
    - NDI® Tools (free download from https://ndi.video/tools/ ) must be
      installed on the machine.  The installer sets the environment variable
      ``NDI_RUNTIME_DIR_V6`` (or V5) pointing at the directory that contains
      ``Processing.NDI.Lib.x64.dll``.
"""

from __future__ import annotations

import ctypes
import ctypes.wintypes
import os
import struct
import sys
from fractions import Fraction as _Fraction
from typing import Optional

from PyQt6.QtGui import QImage

# ---------------------------------------------------------------------------
#  Locate NDI runtime
# ---------------------------------------------------------------------------

_ndi_dll: Optional[ctypes.CDLL] = None
NDI_AVAILABLE: bool = False
_NDI_ADVANCED: bool = False  # True when the Advanced SDK DLL is loaded
_NDI_LOAD_ERROR: str = ""

_DLL_NAME_STD = "Processing.NDI.Lib.x64.dll"
_DLL_NAME_ADV = "Processing.NDI.Lib.Advanced.x64.dll"


_ndi_search_log: list[str] = []  # diagnostic log of DLL search paths


def _find_ndi_dll() -> list[str]:
    """Return a list of candidate NDI DLL paths, best first.

    Search order (Standard DLL preferred for reliability):
      1. NDI environment variables (system-installed NDI Tools runtime)
      2. Common NDI Tools install locations
      3. Bundled with the application (next to the exe / in _internal)
      4. Alongside this .py file (dev layout: lighting_designer/libs/)

    System-installed runtimes (from NDI Tools) are preferred because
    they support NDI|HX sending.  The bundled Standard DLL is the
    fallback for Full NDI (BGRA/UYVY) when NDI Tools is not installed.
    """
    global _ndi_search_log
    candidates: list[str] = []
    _ndi_search_log = []
    _ndi_search_log.append(f"frozen={getattr(sys, 'frozen', False)}")
    if getattr(sys, 'frozen', False):
        _ndi_search_log.append(f"exe={sys.executable}")
    _ndi_search_log.append(f"__file__={os.path.abspath(__file__)}")

    def _check(path: str, tag: str):
        found = os.path.isfile(path)
        _ndi_search_log.append(f"  [{tag}] {'FOUND' if found else 'miss'}: {path}")
        if found:
            candidates.append(path)

    # --- 1. NDI environment variables (NDI Tools runtime) ---------
    for var in ("NDI_RUNTIME_DIR_V6", "NDI_RUNTIME_DIR_V5"):
        d = os.environ.get(var, "")
        if d:
            _check(os.path.join(d, _DLL_NAME_STD), "env")

    # --- 2. Common NDI Tools install locations --------------------
    for prog in (
        os.environ.get("ProgramFiles", r"C:\Program Files"),
        os.environ.get("ProgramFiles(x86)", r"C:\Program Files (x86)"),
    ):
        for sub in ("NDI\\NDI 6 Runtime\\v6", "NDI\\NDI 5 Runtime\\v5",
                     "NDI\\NDI 6 Tools\\Runtime\\v6", "NDI\\NDI 5 Tools\\Runtime\\v5",
                     "NewTek\\NDI 6 Runtime\\v6", "NewTek\\NDI 5 Runtime\\v5"):
            _check(os.path.join(prog, sub, _DLL_NAME_STD), "common")

    # --- 3. Bundled with the running application (PyInstaller) ----
    if getattr(sys, 'frozen', False):
        app_dir = os.path.dirname(sys.executable)
        for sub in ("", "_internal", "libs"):
            _check(os.path.join(app_dir, sub, _DLL_NAME_STD), "bundle")

    # --- 4. Next to this source file / in a libs subfolder --------
    src_dir = os.path.dirname(os.path.abspath(__file__))
    for sub in ("", "libs", os.path.join("..", "libs")):
        _check(os.path.join(src_dir, sub, _DLL_NAME_STD), "src")

    if candidates:
        _ndi_search_log.append(f"Candidates: {candidates}")
    else:
        _ndi_search_log.append("No NDI DLL found in any searched location")

    return candidates


def _try_load_ndi():
    """Attempt to load the NDI DLL and bind the C API. Sets module globals.

    Tries each candidate in order; if one fails to load (e.g. missing
    runtime deps for the Advanced SDK), falls back to the next.
    """
    global _ndi_dll, NDI_AVAILABLE, _NDI_ADVANCED, _NDI_LOAD_ERROR
    candidates = _find_ndi_dll()
    if not candidates:
        detail = "\n".join(_ndi_search_log)
        _NDI_LOAD_ERROR = (
            "NDI runtime DLL not found.\n\n"
            f"Search log:\n{detail}"
        )
        print(f"[NDI] DLL not found. Search log:\n{detail}")
        return

    errors: list[str] = []
    seen: set[str] = set()
    for path in candidates:
        # Deduplicate (same file found via bundle + src paths)
        real = os.path.normcase(os.path.realpath(path))
        if real in seen:
            continue
        seen.add(real)

        try:
            dll = ctypes.CDLL(path)
        except Exception as exc:
            errors.append(f"{os.path.basename(path)}: load failed: {exc}")
            _ndi_search_log.append(f"  LOAD FAILED: {path} -> {exc}")
            print(f"[NDI] Failed to load {path}: {exc}")
            continue

        # Verify NDIlib_initialize() actually works with this DLL
        try:
            init_fn = dll.NDIlib_initialize
            init_fn.restype = ctypes.c_bool
            if not init_fn():
                errors.append(f"{os.path.basename(path)}: NDIlib_initialize() returned False")
                _ndi_search_log.append(f"  INIT FAILED: {path} -> NDIlib_initialize() returned False")
                print(f"[NDI] NDIlib_initialize() returned False for {path}, trying next candidate...")
                # Try to clean up
                try:
                    dll.NDIlib_destroy()
                except Exception:
                    pass
                continue
        except Exception as exc:
            errors.append(f"{os.path.basename(path)}: NDIlib_initialize error: {exc}")
            _ndi_search_log.append(f"  INIT FAILED: {path} -> {exc}")
            print(f"[NDI] NDIlib_initialize error for {path}: {exc}")
            continue

        _ndi_dll = dll
        NDI_AVAILABLE = True
        # Detect Advanced features (HX sending support)
        try:
            _ndi_dll.NDIlib_send_send_video_scatter
            _NDI_ADVANCED = True
        except AttributeError:
            _NDI_ADVANCED = False
        tag = "Advanced" if _NDI_ADVANCED else "Standard"
        _ndi_search_log.append(f"  LOADED+INIT OK: {path} ({tag})")
        print(f"[NDI] Loaded and initialized {tag} SDK from {path}")
        return

    # All candidates failed
    detail = "\n".join(_ndi_search_log)
    err_summary = "; ".join(errors)
    _NDI_LOAD_ERROR = f"Found NDI DLL(s) but all failed to load:\n{err_summary}\n\nSearch log:\n{detail}"
    print(f"[NDI] All candidates failed: {err_summary}\nSearch log:\n{detail}")
    NDI_AVAILABLE = False


_try_load_ndi()

# ---------------------------------------------------------------------------
#  NDI C-API structures (minimal subset for sending BGRA frames)
# ---------------------------------------------------------------------------

# NDI_send_create_t
class _NDISendCreateT(ctypes.Structure):
    _fields_ = [
        ("p_ndi_name", ctypes.c_char_p),
        ("p_groups", ctypes.c_char_p),
        ("clock_video", ctypes.c_bool),
        ("clock_audio", ctypes.c_bool),
    ]

# NDI_video_frame_v2_t
# FourCC codes are 4 ASCII bytes packed little-endian into a uint32.
NDIlib_FourCC_video_type_BGRA = ord('B') | (ord('G') << 8) | (ord('R') << 16) | (ord('A') << 24)  # 0x41524742
NDIlib_FourCC_video_type_RGBA = ord('R') | (ord('G') << 8) | (ord('B') << 16) | (ord('A') << 24)  # 0x41424752
NDIlib_FourCC_video_type_UYVY = ord('U') | (ord('Y') << 8) | (ord('V') << 16) | (ord('Y') << 24)
# NDI|HX compressed FourCC — NDI SDK v5.5+ / v6
# Highest-bandwidth variants (uppercase) include more codec info per frame
NDIlib_FourCC_video_type_H264_HB = ord('H') | (ord('2') << 8) | (ord('6') << 16) | (ord('4') << 24)
NDIlib_FourCC_video_type_HEVC_HB = ord('H') | (ord('E') << 8) | (ord('V') << 16) | (ord('C') << 24)
# Lowest-bandwidth variants (lowercase)
NDIlib_FourCC_video_type_H264_LB = ord('h') | (ord('2') << 8) | (ord('6') << 16) | (ord('4') << 24)
NDIlib_FourCC_video_type_HEVC_LB = ord('h') | (ord('e') << 8) | (ord('v') << 16) | (ord('c') << 24)
NDIlib_frame_format_type_progressive = 1
NDIlib_send_timecode_synthesize = 0x7FFFFFFFFFFFFFFF  # let SDK assign timecodes

# Compressed FourCC values used inside NDIlib_compressed_packet_t
# (these are the same uppercase codes but used in the *packet header* fourCC field)
NDIlib_compressed_FourCC_type_H264 = NDIlib_FourCC_video_type_H264_HB  # 'H264'
NDIlib_compressed_FourCC_type_HEVC = NDIlib_FourCC_video_type_HEVC_HB  # 'HEVC'

# NDIlib_compressed_packet_t — 44-byte header prepended to compressed frame data
# struct layout (pack=1):
#   int32  version           (= 44, i.e. sizeof)
#   int32  fourCC            (H264 or HEVC)
#   int64  pts               (in 10 000 000 intervals)
#   int64  dts               (in 10 000 000 intervals)
#   uint64 reserved          (0)
#   uint32 flags             (1 = keyframe, 0 = none)
#   uint32 data_size         (size of frame data after header)
#   uint32 extra_data_size   (size of SPS/PPS appended after frame data; 0 for non-IDR)
_COMPRESSED_PACKET_VERSION = 44
_COMPRESSED_PACKET_FMT = '<iiqqQIII'  # 4+4+8+8+8+4+4+4 = 44 bytes
_COMPRESSED_FLAGS_NONE = 0
_COMPRESSED_FLAGS_KEYFRAME = 1

# PyAV availability for H.264/H.265 encoding
_AV_AVAILABLE: bool = False
try:
    import av as _av_mod
    _AV_AVAILABLE = True
except ImportError:
    _av_mod = None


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


class _NDIAudioFrameV2(ctypes.Structure):
    """NDIlib_audio_frame_v2_t — planar float32 audio."""
    _fields_ = [
        ("sample_rate", ctypes.c_int),
        ("no_channels", ctypes.c_int),
        ("no_samples", ctypes.c_int),
        ("timecode", ctypes.c_int64),
        ("p_data", ctypes.c_void_p),
        ("channel_stride_in_bytes", ctypes.c_int),
        ("p_metadata", ctypes.c_char_p),
        ("timestamp", ctypes.c_int64),
    ]


# ---------------------------------------------------------------------------
#  NDI Sender wrapper
# ---------------------------------------------------------------------------

class NDISender:
    """Wraps NDI send functionality.  Create one, call ``send_frame()`` each tick."""

    # After this many consecutive send failures we mark the sender as
    # unhealthy so the engine can try to reconnect.
    _FAILURE_THRESHOLD = 10

    def __init__(self, source_name: str = "Lighting Designer Visualizer",
                 width: int = 1920, height: int = 1080, fps: int = 30,
                 bind_ip: str = "", compress: str = "none"):
        self._source_name = source_name.encode("utf-8")
        self._width = width
        self._height = height
        self._fps = fps
        self._bind_ip = bind_ip  # IP to bind NDI to (empty = all interfaces)
        self._send_instance = None  # ctypes void pointer
        self._initialized = False
        self._frame_count = 0  # monotonic counter for timecodes
        self._consecutive_failures = 0

        # Format: "none" = BGRA, "uyvy" = UYVY, "h264" = NDI|HX H.264, "h265" = NDI|HX H.265
        self._pixel_format = compress.lower() if compress else "none"
        self._uyvy_buf = None
        self._encoder = None
        self._encoder_extradata = b""   # SPS/PPS (H.264) or VPS/SPS/PPS (H.265)
        self._encoded_buf = None
        self._frame_interval = 1.0 / max(1, fps)  # manual pacing for compressed
        self._last_send_time = 0.0
        self._frame_buf = None  # reusable ctypes buffer for BGRA send
        self._send_video_fn = None  # cached ctypes function for send_video_v2

        if not NDI_AVAILABLE or _ndi_dll is None:
            return

        self._init_ndi()
        if self._initialized and self._pixel_format in ("h264", "h265"):
            self._init_encoder()

    # ---- lifecycle --------------------------------------------------------

    def _init_ndi(self):
        """Initialize NDI library and create a send instance."""
        self._init_error = ""
        try:
            # Set interface binding before init — NDI reads NDILIB_BIND_IP
            # at NDIlib_initialize() time.
            if self._bind_ip:
                os.environ['NDILIB_BIND_IP'] = self._bind_ip
                print(f"[NDISender] Binding to interface: {self._bind_ip}")
            else:
                os.environ.pop('NDILIB_BIND_IP', None)
                print("[NDISender] Using all network interfaces")

            init_fn = _ndi_dll.NDIlib_initialize
            init_fn.restype = ctypes.c_bool
            if not init_fn():
                self._init_error = "NDIlib_initialize() returned False"
                print(f"[NDISender] {self._init_error}")
                return

            # NDIlib_send_create
            create_desc = _NDISendCreateT(
                p_ndi_name=self._source_name,
                p_groups=None,
                clock_video=False,  # render timer provides pacing; True blocks the UI thread
                clock_audio=False,
            )
            # NDI 6 exports NDIlib_send_create (not _v2)
            try:
                create_fn = _ndi_dll.NDIlib_send_create_v2
            except AttributeError:
                create_fn = _ndi_dll.NDIlib_send_create
            create_fn.restype = ctypes.c_void_p
            create_fn.argtypes = [ctypes.POINTER(_NDISendCreateT)]
            self._send_instance = create_fn(ctypes.byref(create_desc))
            if not self._send_instance and self._bind_ip:
                failed_binding = self._bind_ip
                os.environ.pop('NDILIB_BIND_IP', None)
                self._send_instance = create_fn(ctypes.byref(create_desc))
                if self._send_instance:
                    self._bind_ip = ''
                    print(f'[NDISender] Could not use binding {failed_binding}; using all interfaces')
            if self._send_instance:
                self._initialized = True
                # Cache the send function binding so we don't re-resolve on every frame
                try:
                    self._send_video_fn = _ndi_dll.NDIlib_send_send_video_v2
                    self._send_video_fn.argtypes = [ctypes.c_void_p, ctypes.POINTER(_NDIVideoFrameV2)]
                    self._send_video_fn.restype = None
                except AttributeError:
                    self._send_video_fn = None
                print(f"[NDISender] Send instance created OK — source: {self._source_name.decode()}")
                print(f"[NDISender] Ensure Windows Firewall allows this app for NDI discovery (UDP 5353, TCP/UDP 5960+)")
            else:
                self._init_error = "NDIlib_send_create returned NULL"
                print(f"[NDISender] {self._init_error}")
        except Exception as exc:
            self._init_error = f"Init exception: {exc}"
            print(f"[NDISender] Init failed: {exc}")
            self._initialized = False

    @property
    def is_active(self) -> bool:
        return self._initialized and self._send_instance is not None

    @property
    def is_healthy(self) -> bool:
        """True when the sender is active and hasn't hit repeated failures."""
        return self.is_active and self._consecutive_failures < self._FAILURE_THRESHOLD

    def reinitialize(self) -> bool:
        """Tear down the current send instance and recreate it.

        Useful for recovering from transient network or SDK errors without
        destroying and re-creating the whole NDISender object.
        Returns True if the new instance is active.
        """
        # Destroy the old send instance (but don't tear down the DLL)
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

        # Recreate the send instance (NDIlib_initialize is idempotent)
        try:
            # Re-apply interface binding so reinit uses the same adapter
            if self._bind_ip:
                os.environ['NDILIB_BIND_IP'] = self._bind_ip
            else:
                os.environ.pop('NDILIB_BIND_IP', None)

            init_fn = _ndi_dll.NDIlib_initialize
            init_fn.restype = ctypes.c_bool
            init_fn()  # safe to call again

            create_desc = _NDISendCreateT(
                p_ndi_name=self._source_name,
                p_groups=None,
                clock_video=False,  # must match _init_ndi(); True blocks the UI thread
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
                print("[NDISender] Reinitialized successfully")
            else:
                print("[NDISender] Reinitialize — send_create returned NULL")
        except Exception as exc:
            print(f"[NDISender] Reinitialize failed: {exc}")
            self._initialized = False
        return self.is_active

    # ---- H.264 / H.265 encoder (PyAV) -------------------------------------

    def _init_encoder(self):
        """Create a software H.264 or H.265 encoder via PyAV.

        The encoder outputs Annex B NAL units.  We extract the SPS/PPS
        (or VPS/SPS/PPS for HEVC) so they can be prepended to every
        IDR frame — NDI|HX hardware decoders need this.
        """
        if not _AV_AVAILABLE or _av_mod is None:
            print("[NDISender] PyAV not installed — falling back to BGRA")
            self._pixel_format = "none"
            return
        codec_name = "libx265" if self._pixel_format == "h265" else "libx264"
        try:
            codec = _av_mod.codec.Codec(codec_name, 'w')
            self._encoder = _av_mod.codec.CodecContext.create(codec)
            self._encoder.width = self._width
            self._encoder.height = self._height
            self._encoder.pix_fmt = 'yuv420p'
            self._encoder.time_base = _Fraction(1, self._fps)
            self._encoder.framerate = _Fraction(self._fps, 1)
            self._encoder.gop_size = self._fps  # keyframe every second
            self._encoder.max_b_frames = 0      # no B-frames for low latency
            if self._pixel_format == "h265":
                self._encoder.options = {
                    'preset': 'ultrafast',
                    'x265-params': 'bframes=0:rc-lookahead=0:keyint=30:repeat-headers=1',
                    'crf': '23',
                }
            else:
                # Use Baseline profile for maximum HW decoder compatibility
                self._encoder.options = {
                    'preset': 'ultrafast',
                    'tune': 'zerolatency',
                    'crf': '23',
                    'repeat-headers': '1',
                    'profile': 'baseline',
                    'level': '4.1',
                }
            # Do NOT set GLOBAL_HEADER flag — we want inline Annex B headers
            self._encoder.open()
            # Grab extradata (SPS/PPS) in case the encoder stores it separately
            if self._encoder.extradata:
                self._encoder_extradata = bytes(self._encoder.extradata)
            else:
                self._encoder_extradata = b""
            print(f"[NDISender] {codec_name} encoder ready "
                  f"({self._width}x{self._height}@{self._fps}, "
                  f"extradata={len(self._encoder_extradata)} bytes)")
        except Exception as exc:
            print(f"[NDISender] Failed to init {codec_name}: {exc} — falling back to BGRA")
            self._encoder = None
            self._pixel_format = "none"

    def _destroy_encoder(self):
        if self._encoder is not None:
            try:
                # PyAV CodecContext doesn't have .close(); just discard it
                del self._encoder
            except Exception:
                pass
            self._encoder = None

    # ---- frame send -------------------------------------------------------

    def send_frame(self, qimage: QImage):
        """Send a QImage frame via NDI."""
        if not self.is_active:
            return

        if self._pixel_format in ("h264", "h265") and self._encoder is not None:
            self._send_compressed(qimage)
            return

        if self._pixel_format == "uyvy":
            self._send_uyvy(qimage)
            return

        # Default BGRA path
        try:
            if qimage.format() != QImage.Format.Format_ARGB32:
                qimage = qimage.convertToFormat(QImage.Format.Format_ARGB32)

            w = qimage.width()
            h = qimage.height()
            stride = qimage.bytesPerLine()

            ptr = qimage.bits()
            if hasattr(ptr, 'asarray'):
                data_addr = int(ptr)
            elif hasattr(ptr, '__int__'):
                data_addr = int(ptr)
            else:
                buf = bytes(ptr)
                nbytes = len(buf)
                # Reuse ctypes buffer to avoid per-frame allocation
                if self._frame_buf is None or ctypes.sizeof(self._frame_buf) != nbytes:
                    self._frame_buf = (ctypes.c_char * nbytes)()
                ctypes.memmove(self._frame_buf, buf, nbytes)
                data_addr = ctypes.addressof(self._frame_buf)

            tc = int(self._frame_count * (10_000_000 / max(1, self._fps)))
            self._frame_count += 1

            frame = _NDIVideoFrameV2(
                xres=w,
                yres=h,
                FourCC=NDIlib_FourCC_video_type_BGRA,
                frame_rate_N=self._fps,
                frame_rate_D=1,
                picture_aspect_ratio=float(w) / float(h) if h else 16.0 / 9.0,
                frame_format_type=NDIlib_frame_format_type_progressive,
                timecode=tc,
                p_data=data_addr,
                line_stride_in_bytes=stride,
                p_metadata=None,
                timestamp=0,
            )

            send_fn = self._send_video_fn
            if send_fn is None:
                send_fn = _ndi_dll.NDIlib_send_send_video_v2
                send_fn.argtypes = [ctypes.c_void_p, ctypes.POINTER(_NDIVideoFrameV2)]
                send_fn.restype = None
            send_fn(self._send_instance, ctypes.byref(frame))
            self._consecutive_failures = 0
        except Exception as exc:
            self._consecutive_failures += 1
            if self._consecutive_failures <= 3 or self._consecutive_failures % 30 == 0:
                print(f"[NDISender] send_frame error #{self._consecutive_failures}: {exc}")

    def _send_uyvy(self, qimage: QImage):
        """Convert *qimage* to UYVY and send via NDI.

        UYVY is a packed YUV 4:2:2 format (2 bytes per pixel).  The NDI SDK
        compresses UYVY frames using SpeedHQ internally for network transport,
        giving roughly 10:1 compression.  This is compatible with all NDI
        receivers including NDI|HX devices.
        """
        try:
            import numpy as np

            if qimage.format() != QImage.Format.Format_ARGB32:
                qimage = qimage.convertToFormat(QImage.Format.Format_ARGB32)

            w = qimage.width()
            h = qimage.height()
            stride = qimage.bytesPerLine()
            ptr = qimage.bits()
            if hasattr(ptr, 'asarray'):
                raw = np.frombuffer(ptr.asarray(stride * h), dtype=np.uint8).reshape((h, stride))
            else:
                raw = np.frombuffer(bytes(ptr), dtype=np.uint8).reshape((h, stride))
            bgra = raw[:, :w * 4].reshape((h, w, 4))

            # BGRA channels (on little-endian, Format_ARGB32 is stored as BGRA)
            b = bgra[:, :, 0].astype(np.float32)
            g = bgra[:, :, 1].astype(np.float32)
            r = bgra[:, :, 2].astype(np.float32)

            # BT.601 RGB → YUV
            y = ( 0.299 * r + 0.587 * g + 0.114 * b).clip(0, 255).astype(np.uint8)
            u = (-0.169 * r - 0.331 * g + 0.500 * b + 128).clip(0, 255).astype(np.uint8)
            v = ( 0.500 * r - 0.419 * g - 0.081 * b + 128).clip(0, 255).astype(np.uint8)

            # Subsample U and V horizontally (4:2:2)
            u_sub = u[:, 0::2]  # every other column
            v_sub = v[:, 0::2]

            # Pack as UYVY: [U0, Y0, V0, Y1, U2, Y2, V2, Y3, ...]
            w2 = w // 2
            uyvy = np.empty((h, w2, 4), dtype=np.uint8)
            uyvy[:, :, 0] = u_sub[:, :w2]
            uyvy[:, :, 1] = y[:, 0::2][:, :w2]
            uyvy[:, :, 2] = v_sub[:, :w2]
            uyvy[:, :, 3] = y[:, 1::2][:, :w2]

            uyvy_bytes = uyvy.tobytes()
            self._uyvy_buf = (ctypes.c_char * len(uyvy_bytes)).from_buffer_copy(uyvy_bytes)
            data_addr = ctypes.addressof(self._uyvy_buf)

            tc = int(self._frame_count * (10_000_000 / max(1, self._fps)))
            self._frame_count += 1

            frame = _NDIVideoFrameV2(
                xres=w,
                yres=h,
                FourCC=NDIlib_FourCC_video_type_UYVY,
                frame_rate_N=self._fps,
                frame_rate_D=1,
                picture_aspect_ratio=float(w) / float(h) if h else 16.0 / 9.0,
                frame_format_type=NDIlib_frame_format_type_progressive,
                timecode=tc,
                p_data=data_addr,
                line_stride_in_bytes=w * 2,  # 2 bytes per pixel in UYVY
                p_metadata=None,
                timestamp=0,
            )

            send_fn = self._send_video_fn
            if send_fn is None:
                send_fn = _ndi_dll.NDIlib_send_send_video_v2
                send_fn.argtypes = [ctypes.c_void_p, ctypes.POINTER(_NDIVideoFrameV2)]
                send_fn.restype = None
            send_fn(self._send_instance, ctypes.byref(frame))
            self._consecutive_failures = 0
        except Exception as exc:
            self._consecutive_failures += 1
            if self._consecutive_failures <= 3 or self._consecutive_failures % 30 == 0:
                print(f"[NDISender] UYVY send error #{self._consecutive_failures}: {exc}")

    def _send_compressed(self, qimage: QImage):
        """Encode *qimage* to H.264/H.265 and send via NDI|HX.

        Each compressed frame is wrapped in an ``NDIlib_compressed_packet_t``
        44-byte header before being passed to ``NDIlib_send_send_video_v2``.
        The header tells the NDI DLL the codec, timestamps, keyframe flag,
        and optional SPS/PPS (extra data) appended after the NAL units.

        ``line_stride_in_bytes`` MUST be 0 for compressed frames.
        """
        try:
            import numpy as np

            if qimage.format() != QImage.Format.Format_ARGB32:
                qimage = qimage.convertToFormat(QImage.Format.Format_ARGB32)

            w = qimage.width()
            h = qimage.height()
            stride = qimage.bytesPerLine()
            ptr = qimage.bits()
            if hasattr(ptr, 'asarray'):
                raw = np.frombuffer(ptr.asarray(stride * h), dtype=np.uint8).reshape((h, stride))
            else:
                raw = np.frombuffer(bytes(ptr), dtype=np.uint8).reshape((h, stride))
            arr = raw[:, :w * 4].reshape((h, w, 4))

            # BGRA → BGR for PyAV
            bgr = arr[:, :, :3].copy()
            av_frame = _av_mod.VideoFrame.from_ndarray(bgr, format='bgr24')
            av_frame.pts = self._frame_count

            packets = self._encoder.encode(av_frame)
            for pkt in packets:
                raw_nal = bytes(pkt)
                is_key = pkt.is_keyframe

                # Timestamps in 100-nanosecond intervals (NDI convention)
                ts_100ns = int(self._frame_count * (10_000_000 / max(1, self._fps)))

                # FourCC for the compressed_packet_t header AND the video frame
                codec_fourcc = (NDIlib_compressed_FourCC_type_HEVC if self._pixel_format == "h265"
                                else NDIlib_compressed_FourCC_type_H264)

                # For keyframes, provide SPS/PPS as extra_data so the NDI
                # receiver can initialise the decoder without parsing the
                # bitstream.  The encoder also has repeat-headers=1 so
                # SPS/PPS are inline in the Annex B stream as a fallback.
                extra_data = self._encoder_extradata if is_key else b""

                # Build the 44-byte NDIlib_compressed_packet_t header
                header = struct.pack(
                    _COMPRESSED_PACKET_FMT,
                    _COMPRESSED_PACKET_VERSION,   # version (44 = sizeof)
                    codec_fourcc,                  # fourCC
                    ts_100ns,                      # pts
                    ts_100ns,                      # dts (no B-frames → same as pts)
                    0,                             # reserved
                    _COMPRESSED_FLAGS_KEYFRAME if is_key else _COMPRESSED_FLAGS_NONE,
                    len(raw_nal),                  # data_size
                    len(extra_data),               # extra_data_size
                )

                # Payload: header + compressed NAL units + extra data (SPS/PPS)
                payload = header + raw_nal + extra_data

                self._encoded_buf = (ctypes.c_char * len(payload)).from_buffer_copy(payload)
                data_addr = ctypes.addressof(self._encoded_buf)

                ndi_frame = _NDIVideoFrameV2(
                    xres=w,
                    yres=h,
                    FourCC=codec_fourcc,
                    frame_rate_N=self._fps,
                    frame_rate_D=1,
                    picture_aspect_ratio=float(w) / float(h) if h else 16.0 / 9.0,
                    frame_format_type=NDIlib_frame_format_type_progressive,
                    timecode=NDIlib_send_timecode_synthesize,
                    p_data=data_addr,
                    line_stride_in_bytes=0,        # MUST be 0 for compressed
                    p_metadata=None,
                    timestamp=0,
                )

                send_fn = self._send_video_fn
                if send_fn is None:
                    send_fn = _ndi_dll.NDIlib_send_send_video_v2
                    send_fn.argtypes = [ctypes.c_void_p, ctypes.POINTER(_NDIVideoFrameV2)]
                    send_fn.restype = None
                send_fn(self._send_instance, ctypes.byref(ndi_frame))

                # First-frame diagnostic
                if self._frame_count == 0:
                    print(f"[NDISender] First compressed frame: {w}x{h}, "
                          f"FourCC=0x{codec_fourcc:08X}, "
                          f"header=44 bytes, nal={len(raw_nal)} bytes, "
                          f"extra={len(extra_data)} bytes, "
                          f"keyframe={is_key}, line_stride=0")

            self._frame_count += 1
            self._consecutive_failures = 0

            # Periodic diagnostic — log every 5 seconds of frames
            if self._frame_count % (self._fps * 5) == 0:
                conns = self.get_connection_count()
                print(f"[NDISender] H.26x stats: {self._frame_count} frames sent, "
                      f"{conns} receiver(s) connected")

        except Exception as exc:
            self._consecutive_failures += 1
            if self._consecutive_failures <= 3 or self._consecutive_failures % 30 == 0:
                print(f"[NDISender] compressed send error #{self._consecutive_failures}: {exc}")

    def get_connection_count(self) -> int:
        """Return the number of receivers currently connected to this sender."""
        if not self.is_active or _ndi_dll is None:
            return 0
        try:
            fn = _ndi_dll.NDIlib_send_get_no_connections
            fn.argtypes = [ctypes.c_void_p, ctypes.c_uint]
            fn.restype = ctypes.c_int
            return fn(self._send_instance, 0)
        except Exception:
            return -1

    def send_audio(self, planar_data: bytes, sample_rate: int, channels: int,
                   samples_per_channel: int):
        """Send planar float32 audio via NDI.

        *planar_data* must contain ``channels * samples_per_channel`` float32
        values laid out channel-by-channel (planar), i.e. all samples for
        channel 0 followed by all samples for channel 1, etc.
        """
        if not self.is_active or _ndi_dll is None:
            return
        try:
            self._audio_buf = (ctypes.c_char * len(planar_data)).from_buffer_copy(planar_data)
            data_addr = ctypes.addressof(self._audio_buf)

            frame = _NDIAudioFrameV2(
                sample_rate=sample_rate,
                no_channels=channels,
                no_samples=samples_per_channel,
                timecode=0x7FFFFFFFFFFFFFFF,  # NDIlib_send_timecode_synthesize
                p_data=data_addr,
                channel_stride_in_bytes=samples_per_channel * 4,  # float32
                p_metadata=None,
                timestamp=0,
            )

            send_fn = _ndi_dll.NDIlib_send_send_audio_v2
            send_fn.argtypes = [ctypes.c_void_p, ctypes.POINTER(_NDIAudioFrameV2)]
            send_fn.restype = None
            send_fn(self._send_instance, ctypes.byref(frame))
        except Exception as exc:
            self._consecutive_failures += 1
            if self._consecutive_failures <= 3 or self._consecutive_failures % 30 == 0:
                print(f"[NDISender] send_audio error #{self._consecutive_failures}: {exc}")

    # ---- cleanup ----------------------------------------------------------

    def destroy(self, timeout: float = 3.0):
        """Release NDI resources.

        NDIlib_send_destroy and NDIlib_destroy can block for several seconds
        while the SDK notifies connected receivers and tears down mDNS.
        To avoid hanging the UI on exit we run the blocking calls in a
        disposable thread with a short *timeout*.  If the thread does not
        finish in time the resources are abandoned — the OS will reclaim
        them when the process exits.
        """
        import threading

        self._destroy_encoder()

        send_inst = self._send_instance
        self._send_instance = None
        self._initialized = False

        if send_inst is None or _ndi_dll is None:
            return

        def _blocking_destroy():
            try:
                fn = _ndi_dll.NDIlib_send_destroy
                fn.argtypes = [ctypes.c_void_p]
                fn.restype = None
                fn(send_inst)
            except Exception:
                pass

        t = threading.Thread(target=_blocking_destroy, daemon=True)
        t.start()
        t.join(timeout=timeout)
        if t.is_alive():
            print("[NDISender] NDI cleanup timed out — abandoning (safe at exit)")

    def __del__(self):
        self.destroy(timeout=1.0)


def get_ndi_status_message() -> str:
    """Return a human-readable status string about NDI availability."""
    if NDI_AVAILABLE:
        tag = "Advanced" if _NDI_ADVANCED else "Standard"
        return f"NDI {tag} SDK loaded — ready to send"
    return _NDI_LOAD_ERROR or "NDI not available"


def is_hx_available() -> bool:
    """Return True if PyAV is installed (NDI SDK 5.5+ supports compressed FourCC)."""
    return NDI_AVAILABLE and _AV_AVAILABLE
