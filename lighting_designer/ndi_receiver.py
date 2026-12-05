"""
NDI Receiver — ctypes-based NDI input (source discovery + video receive).

Reuses the same DLL handle loaded by ``ndi_sender.py`` so only one copy
of the NDI runtime is ever active.  If the runtime is not installed the
module degrades gracefully and ``NDI_AVAILABLE`` will be ``False``.
"""

from __future__ import annotations

import ctypes
import threading
import time
from typing import Optional, List

from PyQt6.QtGui import QImage

# Re-use the DLL handle from ndi_sender so we don't load it twice.
try:
    from .ndi_sender import _ndi_dll, NDI_AVAILABLE
except ImportError:
    from ndi_sender import _ndi_dll, NDI_AVAILABLE

# ---------------------------------------------------------------------------
#  NDI C-API structures for Find & Receive
# ---------------------------------------------------------------------------

class _NDISourceT(ctypes.Structure):
    """NDIlib_source_t — describes a discovered NDI source."""
    _fields_ = [
        ("p_ndi_name", ctypes.c_char_p),
        ("p_url_address", ctypes.c_char_p),
    ]


class _NDIFindCreateT(ctypes.Structure):
    """NDIlib_find_create_t — settings for source discovery."""
    _fields_ = [
        ("show_local_sources", ctypes.c_bool),
        ("p_groups", ctypes.c_char_p),
        ("p_extra_ips", ctypes.c_char_p),
    ]


class _NDIMetadataFrameT(ctypes.Structure):
    _fields_ = [
        ("length", ctypes.c_int),
        ("timecode", ctypes.c_int64),
        ("p_data", ctypes.c_char_p),
    ]


class _NDIRecvCreateV3T(ctypes.Structure):
    """NDIlib_recv_create_v3_t — settings for creating a receiver."""
    _fields_ = [
        ("source_to_connect_to", _NDISourceT),
        ("color_format", ctypes.c_int),
        ("bandwidth", ctypes.c_int),
        ("allow_video_fields", ctypes.c_bool),
        ("p_ndi_recv_name", ctypes.c_char_p),
    ]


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


# Constants
_RECV_COLOR_FORMAT_BGRX_BGRA = 0
_RECV_BANDWIDTH_HIGHEST = 100
_FRAME_TYPE_NONE = 0
_FRAME_TYPE_VIDEO = 1
_FRAME_TYPE_AUDIO = 2
_FRAME_TYPE_METADATA = 3
_FRAME_TYPE_ERROR = 4
_FRAME_TYPE_STATUS_CHANGE = 100


# ---------------------------------------------------------------------------
#  Data class for discovered NDI sources
# ---------------------------------------------------------------------------

class NDISource:
    """Lightweight value object representing a discovered NDI source."""
    __slots__ = ("name", "url")

    def __init__(self, name: str, url: str = ""):
        self.name = name
        self.url = url

    def __repr__(self):
        return f"NDISource({self.name!r})"

    def __eq__(self, other):
        if isinstance(other, NDISource):
            return self.name == other.name and self.url == other.url
        return NotImplemented

    def __hash__(self):
        return hash((self.name, self.url))


# ---------------------------------------------------------------------------
#  NDI Source Finder — runs discovery in a background thread
# ---------------------------------------------------------------------------

class NDIFinder:
    """Discovers NDI sources on the local network.

    Usage::

        finder = NDIFinder()
        finder.start()              # begins background polling
        sources = finder.sources    # snapshot of current sources
        finder.stop()               # clean up
    """

    def __init__(self, poll_interval: float = 2.0):
        self._poll_interval = poll_interval
        self._find_instance: ctypes.c_void_p | None = None
        self._sources: List[NDISource] = []
        self._lock = threading.Lock()
        self._running = False
        self._thread: threading.Thread | None = None

    @property
    def sources(self) -> List[NDISource]:
        """Return a snapshot of the currently discovered sources."""
        with self._lock:
            return list(self._sources)

    def start(self):
        """Start background source discovery."""
        if not NDI_AVAILABLE or _ndi_dll is None:
            return
        if self._running:
            return

        try:
            # Ensure NDI is initialised (idempotent)
            init_fn = _ndi_dll.NDIlib_initialize
            init_fn.restype = ctypes.c_bool
            init_fn()

            desc = _NDIFindCreateT(
                show_local_sources=True,
                p_groups=None,
                p_extra_ips=None,
            )
            try:
                create_fn = _ndi_dll.NDIlib_find_create_v2
            except AttributeError:
                create_fn = _ndi_dll.NDIlib_find_create
            create_fn.argtypes = [ctypes.POINTER(_NDIFindCreateT)]
            create_fn.restype = ctypes.c_void_p
            self._find_instance = create_fn(ctypes.byref(desc))
            if not self._find_instance:
                print("[NDIFinder] find_create returned NULL")
                return
        except Exception as exc:
            print(f"[NDIFinder] Failed to create finder: {exc}")
            return

        self._running = True
        self._thread = threading.Thread(target=self._poll_loop, daemon=True)
        self._thread.start()
        print("[NDIFinder] Source discovery started")

    def stop(self):
        """Stop discovery and release resources."""
        self._running = False
        if self._thread is not None:
            self._thread.join(timeout=5.0)
            self._thread = None
        if self._find_instance and _ndi_dll is not None:
            try:
                fn = _ndi_dll.NDIlib_find_destroy
                fn.argtypes = [ctypes.c_void_p]
                fn.restype = None
                fn(self._find_instance)
            except Exception:
                pass
            self._find_instance = None
        with self._lock:
            self._sources.clear()
        print("[NDIFinder] Source discovery stopped")

    # -- internal -----------------------------------------------------------

    def _poll_loop(self):
        """Background thread: periodically query for NDI sources."""
        while self._running and self._find_instance:
            try:
                # Wait briefly for new sources (non-blocking-ish)
                wait_fn = _ndi_dll.NDIlib_find_wait_for_sources
                wait_fn.argtypes = [ctypes.c_void_p, ctypes.c_uint32]
                wait_fn.restype = ctypes.c_bool
                wait_fn(self._find_instance, 1000)  # 1 s

                num = ctypes.c_uint32(0)
                get_fn = _ndi_dll.NDIlib_find_get_current_sources
                get_fn.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_uint32)]
                get_fn.restype = ctypes.POINTER(_NDISourceT)
                ptr = get_fn(self._find_instance, ctypes.byref(num))

                new_sources: List[NDISource] = []
                for i in range(num.value):
                    try:
                        name = ptr[i].p_ndi_name.decode("utf-8", errors="replace") if ptr[i].p_ndi_name else ""
                        url = ptr[i].p_url_address.decode("utf-8", errors="replace") if ptr[i].p_url_address else ""
                        new_sources.append(NDISource(name, url))
                    except Exception:
                        pass

                with self._lock:
                    self._sources = new_sources
            except Exception as exc:
                print(f"[NDIFinder] Poll error: {exc}")

            # Sleep in small increments so stop() doesn't block long
            deadline = time.monotonic() + self._poll_interval
            while self._running and time.monotonic() < deadline:
                time.sleep(0.25)


# ---------------------------------------------------------------------------
#  NDI Receiver — connects to one source and delivers BGRA QImages
# ---------------------------------------------------------------------------

class NDIReceiver:
    """Receives BGRA video frames from a single NDI source.

    The receiver runs a capture loop in a background thread that deposits
    the latest frame in a double-buffer.  The main thread calls
    ``latest_frame()`` to retrieve it.
    """

    def __init__(self, source: NDISource, receiver_name: str = "Lighting Designer Input"):
        self._source = source
        self._recv_name = receiver_name.encode("utf-8")
        self._recv_instance: ctypes.c_void_p | None = None
        self._running = False
        self._thread: threading.Thread | None = None
        self._frame_lock = threading.Lock()
        self._latest_qimage: QImage | None = None
        self._connected = False
        self._fps_n = 30
        self._fps_d = 1

    @property
    def is_connected(self) -> bool:
        return self._connected and self._running

    @property
    def source_name(self) -> str:
        return self._source.name

    def start(self):
        """Create the NDI receiver and start capturing in a background thread."""
        if not NDI_AVAILABLE or _ndi_dll is None:
            print("[NDIReceiver] NDI not available")
            return False
        if self._running:
            return True

        try:
            init_fn = _ndi_dll.NDIlib_initialize
            init_fn.restype = ctypes.c_bool
            init_fn()

            src = _NDISourceT(
                p_ndi_name=self._source.name.encode("utf-8"),
                p_url_address=self._source.url.encode("utf-8") if self._source.url else None,
            )
            desc = _NDIRecvCreateV3T(
                source_to_connect_to=src,
                color_format=_RECV_COLOR_FORMAT_BGRX_BGRA,
                bandwidth=_RECV_BANDWIDTH_HIGHEST,
                allow_video_fields=True,
                p_ndi_recv_name=self._recv_name,
            )
            try:
                create_fn = _ndi_dll.NDIlib_recv_create_v3
            except AttributeError:
                create_fn = _ndi_dll.NDIlib_recv_create
            create_fn.argtypes = [ctypes.POINTER(_NDIRecvCreateV3T)]
            create_fn.restype = ctypes.c_void_p
            self._recv_instance = create_fn(ctypes.byref(desc))
            if not self._recv_instance:
                print("[NDIReceiver] recv_create returned NULL")
                return False
        except Exception as exc:
            print(f"[NDIReceiver] Failed to create receiver: {exc}")
            return False

        self._running = True
        self._connected = True
        self._thread = threading.Thread(target=self._capture_loop, daemon=True)
        self._thread.start()
        print(f"[NDIReceiver] Receiving from: {self._source.name}")
        return True

    def stop(self):
        """Stop receiving and release resources."""
        self._running = False
        self._connected = False
        if self._thread is not None:
            self._thread.join(timeout=3.0)
            self._thread = None
        if self._recv_instance and _ndi_dll is not None:
            try:
                fn = _ndi_dll.NDIlib_recv_destroy
                fn.argtypes = [ctypes.c_void_p]
                fn.restype = None
                fn(self._recv_instance)
            except Exception:
                pass
            self._recv_instance = None
        with self._frame_lock:
            self._latest_qimage = None
        print(f"[NDIReceiver] Stopped: {self._source.name}")

    def latest_frame(self) -> QImage | None:
        """Return the most recently received video frame (or None)."""
        with self._frame_lock:
            return self._latest_qimage

    # -- internal -----------------------------------------------------------

    def _capture_loop(self):
        """Background thread: capture NDI frames and convert to QImage."""
        video_frame = _NDIVideoFrameV2()
        audio_frame = _NDIAudioFrameV2()
        meta_frame = _NDIMetadataFrameT()

        # Bind functions once
        try:
            capture_fn = _ndi_dll.NDIlib_recv_capture_v2
            capture_fn.argtypes = [
                ctypes.c_void_p,
                ctypes.POINTER(_NDIVideoFrameV2),
                ctypes.POINTER(_NDIAudioFrameV2),
                ctypes.POINTER(_NDIMetadataFrameT),
                ctypes.c_uint32,
            ]
            capture_fn.restype = ctypes.c_int

            free_video_fn = _ndi_dll.NDIlib_recv_free_video_v2
            free_video_fn.argtypes = [ctypes.c_void_p, ctypes.POINTER(_NDIVideoFrameV2)]
            free_video_fn.restype = None

            free_audio_fn = _ndi_dll.NDIlib_recv_free_audio_v2
            free_audio_fn.argtypes = [ctypes.c_void_p, ctypes.POINTER(_NDIAudioFrameV2)]
            free_audio_fn.restype = None

            free_meta_fn = _ndi_dll.NDIlib_recv_free_metadata
            free_meta_fn.argtypes = [ctypes.c_void_p, ctypes.POINTER(_NDIMetadataFrameT)]
            free_meta_fn.restype = None
        except Exception as exc:
            print(f"[NDIReceiver] Failed to bind capture functions: {exc}")
            self._connected = False
            return

        while self._running and self._recv_instance:
            try:
                ft = capture_fn(
                    self._recv_instance,
                    ctypes.byref(video_frame),
                    ctypes.byref(audio_frame),
                    ctypes.byref(meta_frame),
                    33,  # timeout ~1 frame at 30fps
                )

                if ft == _FRAME_TYPE_VIDEO:
                    w = video_frame.xres
                    h = video_frame.yres
                    stride = video_frame.line_stride_in_bytes
                    self._fps_n = video_frame.frame_rate_N if video_frame.frame_rate_N > 0 else 30
                    self._fps_d = video_frame.frame_rate_D if video_frame.frame_rate_D > 0 else 1

                    if video_frame.p_data and w > 0 and h > 0 and stride > 0:
                        try:
                            nbytes = stride * h
                            # Single copy: memmove NDI buffer into a QImage's own buffer
                            qimg = QImage(w, h, QImage.Format.Format_ARGB32)
                            if qimg.bytesPerLine() == stride:
                                ctypes.memmove(int(qimg.bits()), video_frame.p_data, nbytes)
                            else:
                                # Stride mismatch — copy row by row
                                dst_stride = qimg.bytesPerLine()
                                dst = int(qimg.bits())
                                src = video_frame.p_data
                                row_bytes = min(stride, dst_stride)
                                for row in range(h):
                                    ctypes.memmove(dst + row * dst_stride,
                                                   src + row * stride, row_bytes)
                            with self._frame_lock:
                                self._latest_qimage = qimg
                        except Exception as exc:
                            print(f"[NDIReceiver] Frame conversion error: {exc}")

                    free_video_fn(self._recv_instance, ctypes.byref(video_frame))

                elif ft == _FRAME_TYPE_AUDIO:
                    free_audio_fn(self._recv_instance, ctypes.byref(audio_frame))

                elif ft == _FRAME_TYPE_METADATA:
                    free_meta_fn(self._recv_instance, ctypes.byref(meta_frame))

                elif ft == _FRAME_TYPE_ERROR:
                    print("[NDIReceiver] Received error frame — source may have disconnected")
                    self._connected = False

                # _FRAME_TYPE_NONE — timeout, loop again

            except Exception as exc:
                print(f"[NDIReceiver] Capture error: {exc}")
                time.sleep(0.1)


# ---------------------------------------------------------------------------
#  USB / HDMI Capture — OpenCV-based capture from local devices
# ---------------------------------------------------------------------------

try:
    import cv2 as _cv2
    _CV2_AVAILABLE = True
except ImportError:
    _cv2 = None
    _CV2_AVAILABLE = False

try:
    import numpy as _np
except ImportError:
    _np = None


class USBCaptureDevice:
    """Value object representing a detected USB/HDMI capture device."""
    __slots__ = ("index", "name")

    def __init__(self, index: int, name: str = ""):
        self.index = index
        self.name = name or f"Capture Device {index}"

    def __repr__(self):
        return f"USBCaptureDevice({self.index}, {self.name!r})"

    def __eq__(self, other):
        if isinstance(other, USBCaptureDevice):
            return self.index == other.index
        return NotImplemented

    def __hash__(self):
        return hash(self.index)


def enumerate_usb_capture_devices(max_check: int = 5,
                                exclude_indices: set | None = None) -> List[USBCaptureDevice]:
    """Probe device indices 0..max_check-1 and return those that open.

    On Windows, DirectShow is used for device access.
    *exclude_indices* — device indices to skip (e.g. one already being captured).
    OpenCV log level is temporarily set to SILENT to suppress noisy DSHOW
    warnings for indices that have no attached device.
    """
    if not _CV2_AVAILABLE:
        return []
    if exclude_indices is None:
        exclude_indices = set()

    # Suppress OpenCV VIDEOIO(DSHOW) warnings while probing
    _logging = None
    prev_log_level = None
    try:
        _logging = _cv2.utils.logging
        prev_log_level = _logging.getLogLevel()
        _logging.setLogLevel(_logging.LOG_LEVEL_SILENT)
    except Exception:
        pass

    devices: List[USBCaptureDevice] = []
    try:
        for idx in range(max_check):
            if idx in exclude_indices:
                # Already in use — keep it in the list without probing
                devices.append(USBCaptureDevice(idx, f"Capture Device {idx}"))
                continue
            try:
                cap = _cv2.VideoCapture(idx, _cv2.CAP_DSHOW)
                if cap is not None and cap.isOpened():
                    # Try to get device name via backend
                    name = ""
                    try:
                        name = cap.getBackendName()
                    except Exception:
                        pass
                    if not name or name == "DSHOW":
                        name = f"Capture Device {idx}"
                    devices.append(USBCaptureDevice(idx, name))
                    cap.release()
                else:
                    if cap is not None:
                        cap.release()
            except Exception:
                pass
    finally:
        # Restore previous log level
        if _logging is not None and prev_log_level is not None:
            try:
                _logging.setLogLevel(prev_log_level)
            except Exception:
                pass

    return devices


class USBCaptureReceiver:
    """Captures video from a local USB/HDMI capture card via OpenCV.

    Provides the same ``latest_frame()`` / ``start()`` / ``stop()`` API
    as ``NDIReceiver`` so the visualizer engine can treat them identically.
    """

    def __init__(self, device: USBCaptureDevice):
        self._device = device
        self._cap = None  # cv2.VideoCapture
        self._running = False
        self._thread: threading.Thread | None = None
        self._frame_lock = threading.Lock()
        self._latest_qimage: QImage | None = None
        self._connected = False

    @property
    def is_connected(self) -> bool:
        return self._connected and self._running

    @property
    def source_name(self) -> str:
        return self._device.name

    def start(self) -> bool:
        """Open the capture device and start grabbing frames."""
        if not _CV2_AVAILABLE:
            print("[USBCapture] OpenCV not available")
            return False
        if self._running:
            return True

        try:
            self._cap = _cv2.VideoCapture(self._device.index, _cv2.CAP_DSHOW)
            if self._cap is None or not self._cap.isOpened():
                print(f"[USBCapture] Cannot open device {self._device.index}")
                return False
        except Exception as exc:
            print(f"[USBCapture] Open error: {exc}")
            return False

        self._running = True
        self._connected = True
        self._thread = threading.Thread(target=self._capture_loop, daemon=True)
        self._thread.start()
        print(f"[USBCapture] Receiving from: {self._device.name} (index {self._device.index})")
        return True

    def stop(self):
        """Stop capturing and release the device."""
        self._running = False
        self._connected = False
        if self._thread is not None:
            self._thread.join(timeout=3.0)
            self._thread = None
        if self._cap is not None:
            try:
                self._cap.release()
            except Exception:
                pass
            self._cap = None
        with self._frame_lock:
            self._latest_qimage = None
        print(f"[USBCapture] Stopped: {self._device.name}")

    def latest_frame(self) -> QImage | None:
        """Return the most recently captured video frame (or None)."""
        with self._frame_lock:
            return self._latest_qimage

    # -- internal -----------------------------------------------------------

    def _capture_loop(self):
        """Background thread: read frames from the capture device."""
        if _np is None:
            print("[USBCapture] numpy not available — cannot convert frames")
            self._connected = False
            return

        while self._running and self._cap is not None:
            try:
                ret, bgr_frame = self._cap.read()
                if not ret or bgr_frame is None:
                    time.sleep(0.01)
                    continue

                h, w = bgr_frame.shape[:2]
                # Convert BGR → BGRA for QImage (Format_ARGB32 = BGRA on LE)
                bgra = _cv2.cvtColor(bgr_frame, _cv2.COLOR_BGR2BGRA)
                qimg = QImage(bgra.data, w, h, bgra.strides[0],
                              QImage.Format.Format_ARGB32).copy()
                with self._frame_lock:
                    self._latest_qimage = qimg
            except Exception as exc:
                print(f"[USBCapture] Frame error: {exc}")
                time.sleep(0.05)
