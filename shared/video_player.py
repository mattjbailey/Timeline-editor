"""
Video playback utilities for Timeline Editor and Timeline Player.

Provides:
- Video file loading and playback via VLC
- Monitor detection for fullscreen output
- Preview window embedding in Tkinter
- Synchronized playback with position tracking
- Audio from video file

Requires: python-vlc (pip install python-vlc)
         VLC media player installed on system
"""

import os
import sys
import threading
import time
from dataclasses import dataclass
from typing import Any, Callable, Dict, List, Optional, Tuple

# Try to import VLC
HAS_VLC = False
vlc = None

try:
    import vlc as vlc_module
    vlc = vlc_module
    HAS_VLC = True
except ImportError:
    pass
except OSError:
    # VLC DLL not found
    pass


def video_available() -> bool:
    """Check if video playback is available."""
    return HAS_VLC


@dataclass
class MonitorInfo:
    """Information about a display monitor."""
    index: int
    name: str
    x: int
    y: int
    width: int
    height: int
    is_primary: bool


def get_monitors() -> List[MonitorInfo]:
    """
    Get list of available monitors.
    
    Returns:
        List of MonitorInfo objects
    """
    monitors = []
    
    try:
        # Try using screeninfo library if available
        try:
            from screeninfo import get_monitors as si_get_monitors
            raw_monitors = list(si_get_monitors())
            print(f"[Video] screeninfo detected {len(raw_monitors)} monitors")
            for i, m in enumerate(raw_monitors):
                print(f"[Video] Monitor {i}: {m.name} at ({m.x},{m.y}) {m.width}x{m.height} primary={getattr(m, 'is_primary', 'N/A')}")
                monitors.append(MonitorInfo(
                    index=i,
                    name=m.name or f"Monitor {i + 1}",
                    x=m.x,
                    y=m.y,
                    width=m.width,
                    height=m.height,
                    is_primary=m.is_primary if hasattr(m, 'is_primary') else (i == 0)
                ))
            if monitors:
                return monitors
        except ImportError as e:
            print(f"[Video] screeninfo not available: {e}")
        except Exception as e:
            print(f"[Video] screeninfo failed: {e}")
        
        # Fallback: Try Windows-specific detection
        if sys.platform == 'win32':
            try:
                import ctypes
                user32 = ctypes.windll.user32
                
                # Get number of monitors
                monitors_count = user32.GetSystemMetrics(80)  # SM_CMONITORS
                
                # Enumerate monitors
                MONITOR_DEFAULTTONULL = 0
                MONITORINFOF_PRIMARY = 1
                
                class RECT(ctypes.Structure):
                    _fields_ = [
                        ('left', ctypes.c_long),
                        ('top', ctypes.c_long),
                        ('right', ctypes.c_long),
                        ('bottom', ctypes.c_long)
                    ]
                
                class MONITORINFO(ctypes.Structure):
                    _fields_ = [
                        ('cbSize', ctypes.c_ulong),
                        ('rcMonitor', RECT),
                        ('rcWork', RECT),
                        ('dwFlags', ctypes.c_ulong)
                    ]
                
                def callback(hMonitor, hdcMonitor, lprcMonitor, dwData):
                    mi = MONITORINFO()
                    mi.cbSize = ctypes.sizeof(MONITORINFO)
                    user32.GetMonitorInfoW(hMonitor, ctypes.byref(mi))
                    
                    idx = len(monitors)
                    monitors.append(MonitorInfo(
                        index=idx,
                        name=f"Monitor {idx + 1}",
                        x=mi.rcMonitor.left,
                        y=mi.rcMonitor.top,
                        width=mi.rcMonitor.right - mi.rcMonitor.left,
                        height=mi.rcMonitor.bottom - mi.rcMonitor.top,
                        is_primary=(mi.dwFlags & MONITORINFOF_PRIMARY) != 0
                    ))
                    return True
                
                MonitorEnumProc = ctypes.WINFUNCTYPE(
                    ctypes.c_bool,
                    ctypes.POINTER(ctypes.c_int),
                    ctypes.POINTER(ctypes.c_int),
                    ctypes.POINTER(RECT),
                    ctypes.c_double
                )
                user32.EnumDisplayMonitors(None, None, MonitorEnumProc(callback), 0)
                
            except Exception as e:
                print(f"[Video] Windows monitor detection failed: {e}")
        
        # If still no monitors, create a default entry
        if not monitors:
            monitors.append(MonitorInfo(
                index=0,
                name="Primary Monitor",
                x=0,
                y=0,
                width=1920,
                height=1080,
                is_primary=True
            ))
    
    except Exception as e:
        print(f"[Video] Monitor detection error: {e}")
        monitors.append(MonitorInfo(
            index=0,
            name="Primary Monitor",
            x=0,
            y=0,
            width=1920,
            height=1080,
            is_primary=True
        ))
    
    return monitors


def get_video_formats() -> List[str]:
    """Get list of supported video file extensions."""
    return ['.mp4', '.mov', '.avi', '.mkv', '.wmv', '.webm', '.m4v', '.flv']


def is_video_file(path: str) -> bool:
    """Check if a file is a supported video format."""
    if not path:
        return False
    ext = os.path.splitext(path)[1].lower()
    return ext in get_video_formats()


def get_media_formats() -> List[str]:
    """Get all supported media formats (audio + video)."""
    audio_formats = ['.mp3', '.wav', '.flac', '.ogg', '.aac', '.m4a', '.wma']
    return audio_formats + get_video_formats()


class VideoPlayer:
    """
    VLC-based video player with monitor targeting and preview support.
    
    Usage:
        player = VideoPlayer()
        player.load("video.mp4")
        player.set_fullscreen_monitor(1)  # Second monitor
        player.play()
        ...
        player.stop()
        player.release()
    """
    
    def __init__(self):
        """Initialize the video player."""
        self._instance: Optional[Any] = None
        self._fullscreen_instance: Optional[Any] = None  # Separate VLC instance for fullscreen
        self._audio_instance: Optional[Any] = None  # THIRD instance for audio only
        self._player: Optional[Any] = None  # Preview player (VIDEO ONLY, no audio)
        self._fullscreen_player: Optional[Any] = None  # Fullscreen player (VIDEO ONLY, no audio)
        self._audio_player: Optional[Any] = None  # Audio-only player (no video)
        self._media: Optional[Any] = None
        self._fullscreen_media: Optional[Any] = None
        self._audio_media: Optional[Any] = None
        self._file_path: Optional[str] = None
        self._duration: float = 0.0
        self._is_loaded: bool = False
        self._fullscreen_window: Optional[Any] = None
        self._preview_hwnd: Optional[int] = None
        self._preview_enabled: bool = True  # Whether preview player should play
        self._target_monitor: Optional[MonitorInfo] = None
        self._on_end_callback: Optional[Callable] = None
        self._on_position_callback: Optional[Callable[[float], None]] = None
        self._position_thread: Optional[threading.Thread] = None
        self._stop_position_thread: bool = False
        self._lock = threading.Lock()
        self._last_seek_position: float = 0.0  # Normalised 0-1 position from last seek()
        self._output_mode: str = 'preview'  # 'preview' or 'fullscreen' or 'both'
        self._wnd_proc = None  # Keep reference to window procedure
        self._dummy_hwnd = None  # Hidden window for VLC to render to during init
        
        # NDI output support
        self._ndi_sender = None  # NDISenderRaw instance
        self._ndi_enabled: bool = False
        self._ndi_source_name: str = "Timeline Video"
        self._ndi_instance = None  # Dedicated VLC instance for NDI frame capture
        self._ndi_player = None  # Dedicated VLC player for NDI
        self._ndi_media = None
        self._ndi_width: int = 1280
        self._ndi_height: int = 720
        self._ndi_fps: int = 30
        self._ndi_frame_buf: Optional[Any] = None  # ctypes buffer for vmem
        self._ndi_lock = threading.Lock()
        self._ndi_health_thread: Optional[threading.Thread] = None
        self._ndi_health_stop = threading.Event()
        
        if HAS_VLC:
            try:
                # Create VLC instance with options to suppress default video window
                vlc_args = [
                    '--quiet', 
                    '--no-xlib', 
                    '--no-video-title-show',
                    '--no-snapshot-preview',
                    '--no-osd',
                    '--no-video-deco',
                    '--no-disable-screensaver'
                ]
                
                # On Windows, create a tiny hidden window for VLC to render to during init
                if sys.platform == 'win32':
                    try:
                        import ctypes
                        user32 = ctypes.windll.user32
                        WS_POPUP = 0x80000000
                        self._dummy_hwnd = user32.CreateWindowExW(
                            0, "STATIC", "", WS_POPUP,
                            0, 0, 1, 1,
                            None, None, None, None
                        )
                        if self._dummy_hwnd:
                            user32.ShowWindow(self._dummy_hwnd, 0)  # SW_HIDE
                            vlc_args.append(f'--drawable-hwnd={self._dummy_hwnd}')
                            print(f"[Video] Created dummy HWND {self._dummy_hwnd} for VLC init")
                    except Exception as e:
                        print(f"[Video] Failed to create dummy HWND: {e}")
                        vlc_args.append('--drawable-hwnd=0')
                
                # THREE SEPARATE VLC INSTANCES:
                # 1. Preview instance - VIDEO ONLY, always muted
                self._instance = vlc.Instance(*vlc_args)
                self._player = self._instance.media_player_new()
                
                # 2. Fullscreen instance - VIDEO ONLY, always muted
                self._fullscreen_instance = vlc.Instance(*vlc_args)
                self._fullscreen_player = self._fullscreen_instance.media_player_new()
                
                # 3. Audio instance - AUDIO ONLY with explicit audio output
                # Use separate args with forced audio output and no video
                vlc_args_audio = [
                    '--quiet',
                    '--no-xlib',
                    '--vout=none',  # Disable video output completely
                    '--aout=directsound',  # Force DirectSound audio output on Windows
                ]
                self._audio_instance = vlc.Instance(*vlc_args_audio)
                self._audio_player = self._audio_instance.media_player_new()
                print(f"[Video] Audio player created with vout=none, aout=directsound")
                
                # Set HWNDs for video players to prevent popups
                if sys.platform == 'win32' and self._dummy_hwnd:
                    try:
                        self._player.set_hwnd(self._dummy_hwnd)
                        self._fullscreen_player.set_hwnd(self._dummy_hwnd)
                        print(f"[Video] Video players HWND set to dummy {self._dummy_hwnd}")
                    except Exception as e:
                        print(f"[Video] Failed to set dummy HWND: {e}")
                elif sys.platform == 'win32':
                    try:
                        self._player.set_hwnd(0)
                        self._fullscreen_player.set_hwnd(0)
                    except Exception:
                        pass
                
                # BOTH video players are ALWAYS MUTED - audio comes from audio_player only
                try:
                    self._player.audio_set_volume(0)
                    self._player.audio_set_mute(True)
                    self._fullscreen_player.audio_set_volume(0)
                    self._fullscreen_player.audio_set_mute(True)
                    # Audio player has the sound
                    self._audio_player.audio_set_volume(100)
                    self._audio_player.audio_set_mute(False)
                except Exception:
                    pass
                
                print(f"[Video] Created THREE VLC instances: preview(muted) + fullscreen(muted) + audio")
            except Exception as e:
                print(f"[Video] Failed to create VLC instance: {e}")
                self._instance = None
                self._player = None
                self._fullscreen_player = None
    
    # ---- NDI output -----------------------------------------------------

    def start_ndi(self, source_name: str = "Timeline Video",
                  width: int = 1280, height: int = 720, fps: int = 30,
                  bind_ip: str = "") -> bool:
        """Start NDI output for the currently loaded (or future) video.

        Creates a dedicated VLC instance with vmem output to capture frames,
        then sends them to NDI.

        Args:
            source_name: NDI source name visible on the network
            width: NDI output width
            height: NDI output height
            fps: Target frame rate
            bind_ip: Network interface to bind (empty = all)

        Returns:
            True if NDI sender started successfully
        """
        try:
            from shared.ndi_output import NDI_AVAILABLE as _ndi_ok, NDISenderRaw
        except ImportError:
            print("[NDI] shared.ndi_output not available")
            return False

        if not _ndi_ok:
            print("[NDI] NDI runtime not found")
            return False

        self.stop_ndi()  # clean up any previous sender

        self._ndi_source_name = source_name
        self._ndi_width = width
        self._ndi_height = height
        self._ndi_fps = fps

        try:
            self._ndi_sender = NDISenderRaw(
                source_name=source_name,
                width=width, height=height, fps=fps,
                bind_ip=bind_ip,
            )
            if not self._ndi_sender.is_active:
                print("[NDI] Sender failed to initialise")
                self._ndi_sender = None
                return False

            self._ndi_enabled = True

            # Create a dedicated VLC instance that renders to vmem so we can
            # grab raw BGRA frames without disturbing the preview/fullscreen
            # players.
            if HAS_VLC:
                self._setup_ndi_vlc_player()

                # If the main player is already playing, start NDI player too
                if self._ndi_player and self._player:
                    try:
                        state = self._player.get_state()
                        audio_state = self._audio_player.get_state() if self._audio_player else None
                        fs_state = self._fullscreen_player.get_state() if self._fullscreen_player else None
                        print(f"[NDI] Player states: preview={state}, audio={audio_state}, fullscreen={fs_state}")
                        if state == vlc.State.Playing or audio_state == vlc.State.Playing or fs_state == vlc.State.Playing:
                            self._ndi_sync_play()
                    except Exception:
                        pass

            # Start health-check thread (reinitialise on repeated failures)
            self._ndi_health_stop.clear()
            self._ndi_health_thread = threading.Thread(
                target=self._ndi_health_loop, daemon=True
            )
            self._ndi_health_thread.start()

            print(f"[NDI] Output started: {source_name} ({width}x{height} @ {fps}fps)")
            return True
        except Exception as exc:
            print(f"[NDI] start_ndi error: {exc}")
            self._ndi_enabled = False
            return False

    def stop_ndi(self):
        """Stop NDI output and release associated resources."""
        self._ndi_enabled = False
        self._ndi_health_stop.set()

        # Stop and release the NDI VLC player
        try:
            if self._ndi_player:
                self._ndi_player.stop()
                self._ndi_player.release()
        except Exception:
            pass
        self._ndi_player = None

        try:
            if self._ndi_media:
                self._ndi_media.release()
        except Exception:
            pass
        self._ndi_media = None

        try:
            if self._ndi_instance:
                self._ndi_instance.release()
        except Exception:
            pass
        self._ndi_instance = None

        # Destroy the NDI sender
        if self._ndi_sender:
            try:
                self._ndi_sender.destroy()
            except Exception:
                pass
            self._ndi_sender = None

        self._ndi_frame_buf = None
        print("[NDI] Output stopped")

    @property
    def ndi_active(self) -> bool:
        return self._ndi_enabled and self._ndi_sender is not None and self._ndi_sender.is_active

    # ---- NDI internals ----------------------------------------------------

    def _setup_ndi_vlc_player(self):
        """Create a headless VLC player that renders into a memory buffer."""
        if not HAS_VLC or not self._file_path:
            return

        import ctypes as _ct

        w, h = self._ndi_width, self._ndi_height
        stride = w * 4  # BGRA

        # Allocate a frame buffer that VLC writes into
        self._ndi_frame_buf = (_ct.c_ubyte * (stride * h))()
        buf_addr = _ct.addressof(self._ndi_frame_buf)

        # Track frame delivery for diagnostics
        self._ndi_frames_sent = 0

        # vmem callback signatures (C calling convention)
        @_ct.CFUNCTYPE(_ct.c_void_p, _ct.c_void_p, _ct.POINTER(_ct.c_void_p))
        def _lock_cb(opaque, planes):
            planes[0] = buf_addr
            return 0  # picture id (unused)

        @_ct.CFUNCTYPE(None, _ct.c_void_p, _ct.c_void_p,
                        _ct.POINTER(_ct.c_void_p))
        def _unlock_cb(opaque, picture, planes):
            # Frame is ready — send directly to NDI (zero-copy)
            if self._ndi_enabled and self._ndi_sender and self._ndi_sender.is_active:
                try:
                    self._ndi_sender.send_frame_direct(buf_addr, w, h, stride)
                    self._ndi_frames_sent += 1
                    if self._ndi_frames_sent <= 3 or self._ndi_frames_sent % 300 == 0:
                        print(f"[NDI] Frame #{self._ndi_frames_sent} sent ({w}x{h})")
                except Exception as exc:
                    if getattr(self, '_ndi_frames_sent', 0) == 0:
                        print(f"[NDI] unlock_cb send error: {exc}")

        @_ct.CFUNCTYPE(None, _ct.c_void_p, _ct.c_void_p)
        def _display_cb(opaque, picture):
            pass

        # Keep references so they are not garbage-collected
        self._ndi_lock_cb = _lock_cb
        self._ndi_unlock_cb = _unlock_cb
        self._ndi_display_cb = _display_cb

        try:
            vlc_args = [
                '--quiet', '--no-xlib', '--no-video-title-show',
                '--no-osd', '--no-audio', '--vout=vmem',
                '--file-caching=0', '--live-caching=0',
                '--network-caching=0', '--disc-caching=0',
                '--clock-jitter=0',
            ]
            self._ndi_instance = vlc.Instance(*vlc_args)
            self._ndi_player = self._ndi_instance.media_player_new()

            # Set vmem output with our callbacks
            self._ndi_player.video_set_callbacks(
                _lock_cb, _unlock_cb, _display_cb, None
            )
            self._ndi_player.video_set_format(
                "RV32", w, h, stride  # RV32 = BGRA on little-endian
            )

            # Load the same media file
            self._ndi_media = self._ndi_instance.media_new(self._file_path)
            self._ndi_player.set_media(self._ndi_media)

            # Mute audio on NDI player (audio comes from the main audio player)
            try:
                self._ndi_player.audio_set_volume(0)
                self._ndi_player.audio_set_mute(True)
            except Exception:
                pass

            print(f"[NDI] VLC vmem player ready ({w}x{h})")
        except Exception as exc:
            print(f"[NDI] Failed to set up VLC vmem player: {exc}")
            self._ndi_player = None

    def _ndi_health_loop(self):
        """Background thread that checks NDI sender health and frame flow."""
        last_frame_count = 0
        stall_checks = 0
        while not self._ndi_health_stop.wait(5.0):
            if not self._ndi_enabled or not self._ndi_sender:
                break
            if not self._ndi_sender.is_healthy:
                print("[NDI] Sender unhealthy — reinitialising")
                try:
                    self._ndi_sender.reinitialize()
                except Exception as exc:
                    print(f"[NDI] Reinit failed: {exc}")

            # Check if VLC vmem is actually delivering frames
            current = getattr(self, '_ndi_frames_sent', 0)
            if current == last_frame_count and self._ndi_player:
                stall_checks += 1
                state = None
                try:
                    state = self._ndi_player.get_state()
                except Exception:
                    pass
                print(f"[NDI] Health: no new frames (total={current}, state={state}, stalls={stall_checks})")
                # After 2 consecutive stall checks (10s), try restarting the NDI player
                if stall_checks >= 2 and self._ndi_player:
                    print("[NDI] Health: restarting NDI VLC player")
                    try:
                        self._ndi_player.stop()
                        time.sleep(0.1)
                        if self._file_path and self._ndi_instance:
                            if self._ndi_media:
                                try:
                                    self._ndi_media.release()
                                except Exception:
                                    pass
                            self._ndi_media = self._ndi_instance.media_new(self._file_path)
                            self._ndi_player.set_media(self._ndi_media)
                            self._ndi_player.play()
                            time.sleep(0.5)
                            # Sync position
                            if self._player:
                                pos = self._player.get_position()
                                if pos > 0:
                                    self._ndi_player.set_position(pos)
                            print(f"[NDI] Health: restarted, state={self._ndi_player.get_state()}")
                    except Exception as exc:
                        print(f"[NDI] Health: restart failed — {exc}")
                    stall_checks = 0
            else:
                stall_checks = 0
            last_frame_count = current

    def _ndi_sync_play(self):
        """Start the NDI VLC player in sync with the main player."""
        if not self._ndi_player or not self._ndi_enabled:
            print("[NDI] sync_play skipped: player=%s enabled=%s" % (bool(self._ndi_player), self._ndi_enabled))
            return
        try:
            # Reload media if needed (after stop the player loses it)
            if not self._ndi_player.get_media() and self._file_path and self._ndi_instance:
                print("[NDI] Reloading media for NDI player")
                if self._ndi_media:
                    try:
                        self._ndi_media.release()
                    except Exception:
                        pass
                self._ndi_media = self._ndi_instance.media_new(self._file_path)
                self._ndi_player.set_media(self._ndi_media)

            self._ndi_player.play()
            # Wait for VLC to actually start playing
            for _w in range(20):
                time.sleep(0.05)
                st = self._ndi_player.get_state()
                if st == vlc.State.Playing:
                    break
            print(f"[NDI] sync_play: state={self._ndi_player.get_state()}")

            # Sync position with main preview player
            if self._player:
                pos = self._player.get_position()
                if pos > 0:
                    self._ndi_player.set_position(pos)
                    print(f"[NDI] sync_play: seeked to pos={pos:.3f}")

            # Ensure muted
            try:
                self._ndi_player.audio_set_volume(0)
                self._ndi_player.audio_set_mute(True)
            except Exception:
                pass
        except Exception as exc:
            print(f"[NDI] sync play error: {exc}")

    def _ndi_sync_pause(self):
        """Pause the NDI VLC player."""
        if not self._ndi_player:
            return
        try:
            self._ndi_player.pause()
        except Exception:
            pass

    def _ndi_sync_stop(self):
        """Stop the NDI VLC player."""
        if not self._ndi_player:
            return
        try:
            self._ndi_player.stop()
        except Exception:
            pass

    def _ndi_sync_seek(self, position_frac: float):
        """Seek the NDI VLC player to a normalised position (0.0-1.0)."""
        if not self._ndi_player or not self._ndi_enabled:
            return
        try:
            state = self._ndi_player.get_state()
            if state in (vlc.State.Stopped, vlc.State.NothingSpecial, vlc.State.Ended):
                self._ndi_player.play()
                time.sleep(0.05)
                self._ndi_player.pause()
                for _ in range(10):
                    time.sleep(0.01)
                    if self._ndi_player.get_state() == vlc.State.Paused:
                        break
            self._ndi_player.set_position(position_frac)
        except Exception:
            pass

    def is_available(self) -> bool:
        """Check if video player is available."""
        return self._player is not None
    
    def load(self, file_path: str) -> bool:
        """
        Load a video file.
        
        Args:
            file_path: Path to video file
            
        Returns:
            True if loaded successfully
        """
        if not self._player:
            print("[Video] Player not available")
            return False
        
        if not os.path.exists(file_path):
            print(f"[Video] File not found: {file_path}")
            return False
        
        try:
            with self._lock:
                # CRITICAL: Set HWND to dummy window BEFORE setting media to prevent VLC popup
                if sys.platform == 'win32':
                    try:
                        target_hwnd = self._dummy_hwnd if self._dummy_hwnd else 0
                        self._player.set_hwnd(target_hwnd)
                        if self._fullscreen_player:
                            self._fullscreen_player.set_hwnd(target_hwnd)
                        print(f"[Video] load(): HWND set to {target_hwnd} before media")
                    except Exception as e:
                        print(f"[Video] load(): Failed to set HWND: {e}")
                
                # Release previous media
                if self._media:
                    self._media.release()
                if self._fullscreen_media:
                    self._fullscreen_media.release()
                if self._audio_media:
                    self._audio_media.release()
                
                print(f"[Video] load(): Creating media objects...")
                # Create new media for preview player (VIDEO ONLY)
                self._media = self._instance.media_new(file_path)
                self._player.set_media(self._media)
                print(f"[Video] load(): Preview player media set")
                
                # Create separate media for fullscreen player (VIDEO ONLY)
                self._fullscreen_media = self._fullscreen_instance.media_new(file_path)
                if self._fullscreen_player:
                    self._fullscreen_player.set_media(self._fullscreen_media)
                    print(f"[Video] load(): Fullscreen player media set")
                
                # Create media for audio player (AUDIO ONLY)
                self._audio_media = self._audio_instance.media_new(file_path)
                if self._audio_player:
                    self._audio_player.set_media(self._audio_media)
                    print(f"[Video] load(): Audio player media set")
                
                self._file_path = file_path
                
                # Re-confirm HWND after setting media (use dummy or 0)
                if sys.platform == 'win32':
                    try:
                        target_hwnd = self._dummy_hwnd if self._dummy_hwnd else 0
                        self._player.set_hwnd(target_hwnd)
                        if self._fullscreen_player:
                            self._fullscreen_player.set_hwnd(target_hwnd)
                    except Exception:
                        pass
                
                print(f"[Video] load(): Parsing media...")
                # Parse media to get duration
                self._media.parse_with_options(vlc.MediaParseFlag.local, timeout=5000)
                
                # Wait for parsing (up to 2 seconds)
                for _ in range(20):
                    if self._media.is_parsed():
                        break
                    time.sleep(0.1)
                
                # Get duration
                duration_ms = self._media.get_duration()
                if duration_ms > 0:
                    self._duration = duration_ms / 1000.0
                else:
                    # Fallback: play briefly to get duration
                    # CRITICAL: Set HWND to dummy/0 IMMEDIATELY before play() to prevent VLC popup
                    if sys.platform == 'win32':
                        try:
                            target_hwnd = self._dummy_hwnd if self._dummy_hwnd else 0
                            self._player.set_hwnd(target_hwnd)
                            if self._fullscreen_player:
                                self._fullscreen_player.set_hwnd(target_hwnd)
                            time.sleep(0.01)  # Brief delay to ensure HWND takes effect
                        except Exception:
                            pass
                    self._player.play()
                    time.sleep(0.2)
                    duration_ms = self._player.get_length()
                    self._duration = duration_ms / 1000.0 if duration_ms > 0 else 0.0
                    self._player.stop()
                    # Re-confirm HWND after stop for safety
                    if sys.platform == 'win32':
                        try:
                            target_hwnd = self._dummy_hwnd if self._dummy_hwnd else 0
                            self._player.set_hwnd(target_hwnd)
                            if self._fullscreen_player:
                                self._fullscreen_player.set_hwnd(target_hwnd)
                        except Exception:
                            pass
                
                self._is_loaded = True
                print(f"[Video] Loaded: {file_path} ({self._duration:.2f}s)")
                
                # Set up NDI VLC player if NDI is active
                if self._ndi_enabled and self._ndi_sender:
                    self._setup_ndi_vlc_player()
                
                return True
                
        except Exception as e:
            print(f"[Video] Failed to load {file_path}: {e}")
            self._is_loaded = False
            return False
    
    def get_duration(self) -> float:
        """Get video duration in seconds."""
        return self._duration
    
    def get_file_path(self) -> Optional[str]:
        """Get currently loaded file path."""
        return self._file_path
    
    def is_loaded(self) -> bool:
        """Check if a video is loaded."""
        return self._is_loaded
    
    def play(self) -> bool:
        """
        Start or resume playback on both preview and fullscreen players.
        
        Returns:
            True if playback started
        """
        if not self._player or not self._is_loaded:
            print(f"[Video] play() failed: player={self._player is not None}, loaded={self._is_loaded}")
            return False
        
        # Reset stop flag so the volume-setting loop below doesn't abort
        # because of a previous stop() call.  The guard only matters if
        # stop() is called *while* this play() is running.
        self._stop_position_thread = False
        
        try:
            print(f"[Video] play(): output_mode={self._output_mode}, fs_window={self._fullscreen_window}, fs_player={self._fullscreen_player is not None}, preview_hwnd={self._preview_hwnd}, preview_enabled={self._preview_enabled}")
            
            # THREE PLAYER STRATEGY - AUDIO FROM DEDICATED THIRD PLAYER:
            # 1. Preview player: VIDEO ONLY (volume=0)
            # 2. Fullscreen player: VIDEO ONLY (volume=0)  
            # 3. Audio player: AUDIO ONLY (volume=100)
            
            # Set up preview player HWND
            if sys.platform == 'win32':
                if self._preview_hwnd:
                    self._player.set_hwnd(self._preview_hwnd)
                else:
                    target_hwnd = self._dummy_hwnd if self._dummy_hwnd else 0
                    self._player.set_hwnd(target_hwnd)
            
            # Set up fullscreen player HWND and ensure media is set
            if self._output_mode == 'both' and self._fullscreen_player and self._fullscreen_window:
                if sys.platform == 'win32':
                    self._fullscreen_player.set_hwnd(self._fullscreen_window)
                    print(f"[Video] Fullscreen HWND set to {self._fullscreen_window}")
                
                # Ensure fullscreen has media (may have been lost after stop)
                fs_state = self._fullscreen_player.get_state()
                print(f"[Video] Fullscreen player state: {fs_state}")
                if fs_state in (vlc.State.Stopped, vlc.State.NothingSpecial, vlc.State.Ended) or not self._fullscreen_player.get_media():
                    print(f"[Video] Re-setting fullscreen media")
                    if self._fullscreen_media and self._fullscreen_instance and self._file_path:
                        try:
                            self._fullscreen_media.release()
                        except:
                            pass
                        self._fullscreen_media = self._fullscreen_instance.media_new(self._file_path)
                        self._fullscreen_player.set_media(self._fullscreen_media)
            
            # CRITICAL: Recreate audio media fresh every time to ensure clean state
            if self._audio_player and self._audio_instance and self._file_path:
                print(f"[Video] Recreating audio media for clean playback")
                self._audio_player.stop()
                if self._audio_media:
                    try:
                        self._audio_media.release()
                    except:
                        pass
                self._audio_media = self._audio_instance.media_new(self._file_path)
                self._audio_player.set_media(self._audio_media)
            
            # Remember the seek position so we can re-apply after players start
            target_position = self._last_seek_position

            # Start all three players
            print(f"[Video] Starting all 3 players: preview, fullscreen, audio (target_pos={target_position:.3f})")
            
            self._player.play()
            
            if self._output_mode == 'both' and self._fullscreen_player and self._fullscreen_window:
                self._fullscreen_player.play()
                print(f"[Video] Fullscreen player started")
            
            if self._audio_player:
                self._audio_player.play()
            
            # Wait for playback to initialize
            time.sleep(0.2)
            
            # Re-set fullscreen HWND after play (VLC can reset it)
            if self._output_mode == 'both' and self._fullscreen_player and self._fullscreen_window:
                if sys.platform == 'win32':
                    self._fullscreen_player.set_hwnd(self._fullscreen_window)
            
            # Verify fullscreen player is actually playing
            if self._output_mode == 'both' and self._fullscreen_player and self._fullscreen_window:
                for fs_check in range(5):
                    if self._fullscreen_player.is_playing():
                        print(f"[Video] Fullscreen player confirmed playing")
                        break
                    print(f"[Video] Fullscreen not playing yet, retry {fs_check+1}")
                    self._fullscreen_player.play()
                    time.sleep(0.1)
            
            # Sync ALL players to the saved seek position
            # This is essential because audio media was recreated above (losing its position)
            if target_position > 0:
                try:
                    self._player.set_position(target_position)
                    if self._fullscreen_player and self._output_mode == 'both':
                        self._fullscreen_player.set_position(target_position)
                    if self._audio_player:
                        self._audio_player.set_position(target_position)
                    print(f"[Video] Synced all players to position {target_position:.3f}")
                except Exception as e:
                    print(f"[Video] Position sync error: {e}")
            
            # Set volumes: video players = 0, audio player = 100
            # Do this AFTER playback starts and give it time
            time.sleep(0.1)
            
            for attempt in range(15):
                # Bail out immediately if stop was called while we were setting up
                if self._stop_position_thread:
                    print(f"[Video] Stop detected during play setup, aborting")
                    return False
                try:
                    # Mute video players
                    self._player.audio_set_volume(0)
                    if self._fullscreen_player:
                        self._fullscreen_player.audio_set_volume(0)
                    
                    # Set audio player volume
                    if self._audio_player:
                        self._audio_player.audio_set_volume(100)
                        vol = self._audio_player.audio_get_volume()
                        is_playing = self._audio_player.is_playing()
                        fs_playing = self._fullscreen_player.is_playing() if self._fullscreen_player else False
                        print(f"[Video] Check {attempt+1}: audio_vol={vol}, audio_playing={is_playing}, fs_playing={fs_playing}")
                        if vol >= 100 and is_playing:
                            print(f"[Video] Audio player ready!")
                            # One more fullscreen check
                            if self._output_mode == 'both' and self._fullscreen_player and not fs_playing:
                                print(f"[Video] Fullscreen still not playing, retrying")
                                self._fullscreen_player.play()
                            break
                except Exception as e:
                    print(f"[Video] Volume set error: {e}")
                time.sleep(0.1)
            
            print(f"[Video] play() complete - video players silent, audio from dedicated player")
            self._start_position_thread()
            
            # Start NDI player in sync
            if self._ndi_enabled and self._ndi_player:
                self._ndi_sync_play()
            
            return True
        except Exception as e:
            print(f"[Video] Play failed: {e}")
            import traceback
            traceback.print_exc()
            return False
    
    def pause(self) -> bool:
        """Pause playback on all players (preview, fullscreen, and audio)."""
        if not self._player:
            return False
        
        try:
            self._player.pause()
            if self._fullscreen_player:
                self._fullscreen_player.pause()
            if self._audio_player:
                self._audio_player.pause()
            # Pause NDI player
            if self._ndi_enabled:
                self._ndi_sync_pause()
            return True
        except Exception as e:
            print(f"[Video] Pause failed: {e}")
            return False
    
    def stop(self) -> bool:
        """Stop playback on all players (preview, fullscreen, and audio)."""
        if not self._player:
            return False
        
        try:
            self._stop_position_thread = True
            self._last_seek_position = 0.0
            # VLC stop() can block - use set_pause(1) then stop() for faster response
            # First pause to stop playback immediately
            try:
                self._player.set_pause(1)
                if self._fullscreen_player:
                    self._fullscreen_player.set_pause(1)
                if self._audio_player:
                    self._audio_player.set_pause(1)
            except Exception:
                pass
            self._player.stop()
            if self._fullscreen_player:
                self._fullscreen_player.stop()
            if self._audio_player:
                self._audio_player.stop()
            # Stop NDI player
            if self._ndi_enabled:
                self._ndi_sync_stop()
            return True
        except Exception as e:
            print(f"[Video] Stop failed: {e}")
            return False
    
    def stop_and_show_frame(self, position: float = 0.0) -> bool:
        """
        Stop playback but keep showing a frame at the given position.
        This pauses the video at the specified position so the preview shows something.
        
        Args:
            position: Position in seconds to show (default: 0.0 for first frame)
        """
        if not self._player:
            return False
        
        try:
            self._stop_position_thread = True
            # Use seek which will play/pause to show the frame
            self.seek(position)
            # Ensure paused state
            state = self._player.get_state()
            if state == vlc.State.Playing:
                self._player.pause()
            return True
        except Exception as e:
            print(f"[Video] Stop and show frame failed: {e}")
            return False
    
    def seek(self, seconds: float) -> bool:
        """
        Seek to position in video (both preview and fullscreen players).
        
        Args:
            seconds: Position in seconds
            
        Returns:
            True if seek successful
        """
        if not self._player or not self._is_loaded:
            return False
        
        try:
            if self._duration > 0:
                position = max(0.0, min(1.0, seconds / self._duration))
                
                # CRITICAL: Ensure HWND is set before any play() call to prevent VLC popup
                if sys.platform == 'win32':
                    if self._preview_hwnd:
                        self._player.set_hwnd(self._preview_hwnd)
                    else:
                        # No preview HWND - use dummy window or 0 to prevent popup
                        target_hwnd = self._dummy_hwnd if self._dummy_hwnd else 0
                        self._player.set_hwnd(target_hwnd)
                
                # Always seek preview player - it provides audio even if video window is hidden
                state = self._player.get_state()
                if state in (vlc.State.Stopped, vlc.State.NothingSpecial, vlc.State.Ended):
                    # Start playback briefly then pause to enable seeking
                    self._player.play()
                    time.sleep(0.05)
                    self._player.pause()
                    for _ in range(10):
                        time.sleep(0.01)
                        if self._player.get_state() == vlc.State.Paused:
                            break
                self._player.set_position(position)
                self._last_seek_position = position
                # Ensure preview player is paused after seeking
                if self._player.is_playing():
                    self._player.pause()
                    time.sleep(0.02)
                
                # Seek fullscreen player too if in 'both' mode AND we have a valid window
                if self._output_mode == 'both' and self._fullscreen_player and self._fullscreen_window:
                    if sys.platform == 'win32':
                        self._fullscreen_player.set_hwnd(self._fullscreen_window)
                    
                    fs_state = self._fullscreen_player.get_state()
                    if fs_state in (vlc.State.Stopped, vlc.State.NothingSpecial, vlc.State.Ended):
                        if sys.platform == 'win32':
                            self._fullscreen_player.set_hwnd(self._fullscreen_window)
                        self._fullscreen_player.play()
                        time.sleep(0.05)
                        self._fullscreen_player.pause()
                        for _ in range(10):
                            time.sleep(0.01)
                            if self._fullscreen_player.get_state() == vlc.State.Paused:
                                break
                    self._fullscreen_player.set_position(position)
                    # Ensure fullscreen player is paused after seeking
                    if self._fullscreen_player.is_playing():
                        self._fullscreen_player.pause()
                        time.sleep(0.02)
                elif self._fullscreen_player and sys.platform == 'win32':
                    target_hwnd = self._dummy_hwnd if self._dummy_hwnd else 0
                    self._fullscreen_player.set_hwnd(target_hwnd)
                
                # Seek audio player to same position
                if self._audio_player:
                    audio_state = self._audio_player.get_state()
                    if audio_state in (vlc.State.Stopped, vlc.State.NothingSpecial, vlc.State.Ended):
                        self._audio_player.play()
                        time.sleep(0.05)
                        self._audio_player.pause()
                        for _ in range(10):
                            time.sleep(0.01)
                            if self._audio_player.get_state() == vlc.State.Paused:
                                break
                    self._audio_player.set_position(position)
                    # Ensure audio is paused after seeking (VLC sometimes ignores pause after play)
                    if self._audio_player.is_playing():
                        self._audio_player.pause()
                        time.sleep(0.02)
                
                # Seek NDI player to same position
                if self._ndi_enabled:
                    self._ndi_sync_seek(position)
                
                return True
            return False
        except Exception as e:
            print(f"[Video] Seek failed: {e}")
            return False
    
    def get_position(self) -> float:
        """Get current playback position in seconds."""
        if not self._player:
            return 0.0
        
        try:
            pos = self._player.get_position()  # 0.0 to 1.0
            if pos >= 0 and self._duration > 0:
                return pos * self._duration
            return 0.0
        except Exception:
            return 0.0
    
    def get_time(self) -> float:
        """Get current playback time in seconds (alias for get_position)."""
        return self.get_position()
    
    def is_playing(self) -> bool:
        """Check if video is currently playing."""
        if not self._player:
            return False
        try:
            return self._player.is_playing() == 1
        except Exception:
            return False
    
    def set_volume(self, volume: int) -> bool:
        """
        Set audio volume on the dedicated audio player.
        
        Args:
            volume: Volume level 0-100
            
        Returns:
            True if set successfully
        """
        volume = max(0, min(100, volume))
        
        try:
            # Audio comes from dedicated audio player
            if self._audio_player:
                self._audio_player.audio_set_volume(volume)
                print(f"[Video] Set audio player volume to {volume}")
                return True
        except Exception as e:
            print(f"[Video] Set volume failed: {e}")
        
        return False
    
    def get_volume(self) -> int:
        """Get current volume level (0-100) from the audio player."""
        try:
            if self._audio_player:
                return self._audio_player.audio_get_volume()
        except Exception:
            pass
        return 0
    
    def set_mute(self, muted: bool) -> bool:
        """Set mute state on the audio player."""
        try:
            if self._audio_player:
                self._audio_player.audio_set_mute(muted)
                return True
        except Exception:
            pass
        return False
    
    def set_preview_window(self, window_id: int) -> bool:
        """
        Set the window handle for preview output.
        
        Args:
            window_id: Platform-specific window handle (HWND on Windows)
            
        Returns:
            True if set successfully
        """
        if not self._player:
            return False
        
        try:
            self._preview_hwnd = window_id
            print(f"[Video] set_preview_window({window_id})")
            # Always set preview HWND - both players can run independently
            if sys.platform == 'win32':
                self._player.set_hwnd(window_id)
                print(f"[Video] Preview HWND set to {window_id}")
            elif sys.platform == 'darwin':
                self._player.set_nsobject(window_id)
            else:
                self._player.set_xwindow(window_id)
            return True
        except Exception as e:
            print(f"[Video] Set preview window failed: {e}")
            import traceback
            traceback.print_exc()
            return False
    
    def set_preview_enabled(self, enabled: bool):
        """
        Enable or disable the preview player.
        
        When disabled, the preview player won't render during playback,
        preventing VLC from creating unwanted windows.
        
        Args:
            enabled: Whether preview playback should be enabled
        """
        self._preview_enabled = enabled
        print(f"[Video] Preview enabled: {enabled}")
        
        # If disabling while preview player exists, set HWND to 0
        if not enabled and self._player and sys.platform == 'win32':
            try:
                self._player.set_hwnd(0)
            except Exception:
                pass
        # If enabling and we have a stored HWND, restore it
        elif enabled and self._preview_hwnd and self._player and sys.platform == 'win32':
            try:
                self._player.set_hwnd(self._preview_hwnd)
            except Exception:
                pass
    
    def set_fullscreen_monitor(self, monitor_index: int) -> bool:
        """
        Set which monitor to use for fullscreen playback.
        
        Args:
            monitor_index: Index of monitor (from get_monitors())
            
        Returns:
            True if monitor found and set
        """
        monitors = get_monitors()
        if 0 <= monitor_index < len(monitors):
            self._target_monitor = monitors[monitor_index]
            print(f"[Video] Target monitor set to: {self._target_monitor.name} ({self._target_monitor.width}x{self._target_monitor.height})")
            return True
        return False
    
    def show_fullscreen(self, tk_root=None) -> bool:
        """
        Show video fullscreen on target monitor.
        
        Args:
            tk_root: Optional Tkinter root for window creation
            
        Returns:
            True if fullscreen window created
        """
        if not self._player or not self._target_monitor:
            print("[Video] Cannot show fullscreen - no player or target monitor")
            return False
        
        try:
            self._close_fullscreen_window()
            
            if sys.platform == 'win32':
                return self._create_fullscreen_window_win32()
            else:
                # Fallback: Use VLC's built-in fullscreen
                self._player.set_fullscreen(True)
                return True
                
        except Exception as e:
            print(f"[Video] Show fullscreen failed: {e}")
            return False
    
    def _create_fullscreen_window_win32(self) -> bool:
        """Create a fullscreen window on Windows."""
        try:
            import ctypes
            from ctypes import wintypes
            
            user32 = ctypes.windll.user32
            
            # Window class - use c_longlong for LRESULT on 64-bit Windows
            # LRESULT is pointer-sized, so use c_void_p compatible type
            if ctypes.sizeof(ctypes.c_void_p) == 8:
                LRESULT = ctypes.c_longlong
            else:
                LRESULT = ctypes.c_long
            
            WNDPROC = ctypes.WINFUNCTYPE(LRESULT, wintypes.HWND, ctypes.c_uint, 
                                          wintypes.WPARAM, wintypes.LPARAM)
            
            class WNDCLASS(ctypes.Structure):
                _fields_ = [
                    ('style', ctypes.c_uint),
                    ('lpfnWndProc', WNDPROC),
                    ('cbClsExtra', ctypes.c_int),
                    ('cbWndExtra', ctypes.c_int),
                    ('hInstance', wintypes.HINSTANCE),
                    ('hIcon', wintypes.HICON),
                    ('hCursor', wintypes.HCURSOR),
                    ('hbrBackground', wintypes.HBRUSH),
                    ('lpszMenuName', wintypes.LPCWSTR),
                    ('lpszClassName', wintypes.LPCWSTR),
                ]
            
            # Set proper return type for DefWindowProcW
            user32.DefWindowProcW.restype = LRESULT
            user32.DefWindowProcW.argtypes = [wintypes.HWND, ctypes.c_uint, wintypes.WPARAM, wintypes.LPARAM]
            
            def wnd_proc(hwnd, msg, wparam, lparam):
                try:
                    WM_DESTROY = 0x0002
                    WM_KEYDOWN = 0x0100
                    VK_ESCAPE = 0x1B
                    
                    if msg == WM_KEYDOWN and wparam == VK_ESCAPE:
                        self._close_fullscreen_window()
                        return 0
                    
                    return user32.DefWindowProcW(hwnd, msg, wparam, lparam)
                except Exception:
                    # Safety fallback - avoid crash in callback
                    return 0
            
            # Keep reference to prevent garbage collection
            self._wnd_proc = WNDPROC(wnd_proc)
            
            class_name = "VideoPlayerFullscreen"
            hInstance = ctypes.windll.kernel32.GetModuleHandleW(None)
            
            wc = WNDCLASS()
            wc.style = 0
            wc.lpfnWndProc = self._wnd_proc
            wc.cbClsExtra = 0
            wc.cbWndExtra = 0
            wc.hInstance = hInstance
            wc.hIcon = None
            wc.hCursor = user32.LoadCursorW(None, 32512)  # IDC_ARROW
            wc.hbrBackground = ctypes.windll.gdi32.GetStockObject(4)  # BLACK_BRUSH
            wc.lpszMenuName = None
            wc.lpszClassName = class_name
            
            # Register class (ignore if already registered)
            user32.RegisterClassW(ctypes.byref(wc))
            
            # Create window
            WS_POPUP = 0x80000000
            WS_VISIBLE = 0x10000000
            
            m = self._target_monitor
            hwnd = user32.CreateWindowExW(
                0,  # Extended style
                class_name,
                "Video Output",
                WS_POPUP | WS_VISIBLE,
                m.x, m.y, m.width, m.height,
                None,  # Parent
                None,  # Menu
                hInstance,
                None   # Param
            )
            
            if hwnd:
                self._fullscreen_window = hwnd
                # Don't set VLC HWND here - we'll do it in activate_fullscreen_output()
                # This keeps the window black until playback starts
                
                # Bring to front and make sure it's visible
                user32.SetForegroundWindow(hwnd)
                user32.ShowWindow(hwnd, 5)  # SW_SHOW
                
                # Force window to top
                HWND_TOPMOST = -1
                SWP_NOMOVE = 0x0002
                SWP_NOSIZE = 0x0001
                SWP_SHOWWINDOW = 0x0040
                user32.SetWindowPos(hwnd, HWND_TOPMOST, 0, 0, 0, 0, 
                                    SWP_NOMOVE | SWP_NOSIZE | SWP_SHOWWINDOW)
                
                print(f"[Video] Fullscreen window created on {m.name} at ({m.x},{m.y}) size {m.width}x{m.height}")
                print(f"[Video] Fullscreen HWND: {hwnd}")
                return True
            else:
                print("[Video] Failed to create fullscreen window")
                return False
                
        except Exception as e:
            print(f"[Video] Win32 fullscreen creation failed: {e}")
            return False
    
    def _close_fullscreen_window(self):
        """Close the fullscreen window."""
        print(f"[Video] _close_fullscreen_window called, window={self._fullscreen_window}")
        if self._fullscreen_window:
            try:
                # First detach VLC fullscreen player from this window to avoid crash
                if self._fullscreen_player:
                    try:
                        # Detach VLC output before destroying window
                        self._fullscreen_player.set_hwnd(0)
                        time.sleep(0.05)  # Give VLC time to detach
                    except Exception:
                        pass
                
                # Check if it's a Tk window first
                if hasattr(self, '_tk_fullscreen_window') and self._tk_fullscreen_window:
                    try:
                        self._tk_fullscreen_window.destroy()
                        self._tk_fullscreen_window = None
                        self._tk_fullscreen_frame = None
                    except Exception as e:
                        print(f"[Video] Close Tk fullscreen failed: {e}")
                    self._fullscreen_window = None
                elif sys.platform == 'win32':
                    import ctypes
                    hwnd = self._fullscreen_window
                    self._fullscreen_window = None  # Clear first to prevent double-destroy
                    try:
                        # Hide window first
                        ctypes.windll.user32.ShowWindow(hwnd, 0)  # SW_HIDE
                        time.sleep(0.02)
                        # Use PostMessage with WM_CLOSE instead of DestroyWindow
                        # This is safer across threads
                        WM_CLOSE = 0x0010
                        ctypes.windll.user32.PostMessageW(hwnd, WM_CLOSE, 0, 0)
                    except Exception as e:
                        print(f"[Video] Close fullscreen window failed: {e}")
                else:
                    self._fullscreen_window = None
                
                self._output_mode = 'preview'
                
                # Restore preview window if set
                if self._preview_hwnd and self._player:
                    try:
                        self._player.set_hwnd(self._preview_hwnd)
                    except Exception:
                        pass
                    
            except Exception as e:
                print(f"[Video] Close fullscreen failed: {e}")
    
    def hide_fullscreen(self):
        """Hide fullscreen and return to preview mode."""
        self._close_fullscreen_window()
    
    def create_persistent_fullscreen(self, tk_root=None) -> bool:
        """
        Create a persistent fullscreen window that stays black when video isn't playing.
        This window stays open until explicitly closed.
        
        Args:
            tk_root: Optional Tkinter root window for creating Tk-based fullscreen
        
        Returns:
            True if window created successfully
        """
        if not self._target_monitor:
            print("[Video] Cannot create fullscreen - no target monitor set")
            return False
        
        # Don't recreate if already exists
        if self._fullscreen_window:
            return True
        
        try:
            if sys.platform == 'win32':
                # Try Tkinter-based window first if tk_root provided
                if tk_root:
                    success = self._create_fullscreen_window_tk(tk_root)
                    if success:
                        print("[Video] Persistent Tk fullscreen window created (black)")
                        return success
                
                # Fall back to Win32 window
                success = self._create_fullscreen_window_win32()
                if success:
                    # Don't set VLC HWND yet - leave window black
                    # VLC output will be set when play() is called
                    print("[Video] Persistent fullscreen window created (black)")
                return success
            return False
        except Exception as e:
            print(f"[Video] Create persistent fullscreen failed: {e}")
            return False
    
    def _create_fullscreen_window_tk(self, tk_root) -> bool:
        """Create a Tkinter-based fullscreen window."""
        try:
            import tkinter as tk
            
            m = self._target_monitor
            
            # Create toplevel window
            self._tk_fullscreen_window = tk.Toplevel(tk_root)
            self._tk_fullscreen_window.title("Video Output")
            self._tk_fullscreen_window.configure(bg='black')
            self._tk_fullscreen_window.overrideredirect(True)  # Remove window decorations
            self._tk_fullscreen_window.geometry(f"{m.width}x{m.height}+{m.x}+{m.y}")
            
            # Create a frame to embed video
            self._tk_fullscreen_frame = tk.Frame(self._tk_fullscreen_window, bg='black')
            self._tk_fullscreen_frame.pack(fill='both', expand=True)
            
            # Force window update to get HWND
            self._tk_fullscreen_window.update_idletasks()
            self._tk_fullscreen_window.update()
            
            # Get the frame's HWND
            hwnd = self._tk_fullscreen_frame.winfo_id()
            if hwnd:
                self._fullscreen_window = hwnd
                self._tk_fullscreen_window.lift()
                self._tk_fullscreen_window.attributes('-topmost', True)
                print(f"[Video] Tk fullscreen window created on {m.name} at ({m.x},{m.y}) size {m.width}x{m.height}")
                print(f"[Video] Tk fullscreen HWND: {hwnd}")
                return True
            else:
                print("[Video] Failed to get Tk frame HWND")
                self._tk_fullscreen_window.destroy()
                self._tk_fullscreen_window = None
                return False
                
        except Exception as e:
            print(f"[Video] Tk fullscreen creation failed: {e}")
            import traceback
            traceback.print_exc()
            return False
    
    def activate_fullscreen_output(self):
        """Set up the fullscreen player to output to fullscreen window."""
        print(f"[Video] activate_fullscreen_output: window={self._fullscreen_window}, player={self._fullscreen_player is not None}")
        if self._fullscreen_window and self._fullscreen_player:
            try:
                self._output_mode = 'both'  # Both preview and fullscreen active
                
                # Set fullscreen player's HWND to fullscreen window
                self._fullscreen_player.set_hwnd(self._fullscreen_window)
                print(f"[Video] Fullscreen player HWND set to {self._fullscreen_window}, mode={self._output_mode}")
                return True
            except Exception as e:
                print(f"[Video] Activate fullscreen output failed: {e}")
        else:
            print(f"[Video] Cannot activate fullscreen: window={self._fullscreen_window}, fullscreen_player={self._fullscreen_player}")
        return False
    
    def deactivate_fullscreen_output(self):
        """Stop fullscreen player output, return to preview-only mode.
        The fullscreen window stays but shows black (no VLC output).
        """
        print(f"[Video] deactivate_fullscreen_output CALLED")
        try:
            self._output_mode = 'preview'
            # Stop the fullscreen player and detach HWND
            if self._fullscreen_player:
                self._fullscreen_player.stop()
                # Detach HWND so window shows black
                try:
                    self._fullscreen_player.set_hwnd(0)
                except Exception:
                    pass
                print("[Video] Fullscreen player stopped and HWND detached")
            return True
        except Exception as e:
            print(f"[Video] Deactivate fullscreen output failed: {e}")
        return False
    
    def close_persistent_fullscreen(self):
        """Close the persistent fullscreen window."""
        self._close_fullscreen_window()
    
    def has_fullscreen_window(self) -> bool:
        """Check if fullscreen window exists."""
        return self._fullscreen_window is not None
    
    def set_on_end_callback(self, callback: Optional[Callable]):
        """Set callback for when video ends."""
        self._on_end_callback = callback
        
        if self._player and callback:
            try:
                events = self._player.event_manager()
                events.event_attach(vlc.EventType.MediaPlayerEndReached, 
                                   lambda e: callback())
            except Exception as e:
                print(f"[Video] Failed to set end callback: {e}")
    
    def set_on_position_callback(self, callback: Optional[Callable[[float], None]]):
        """Set callback for position updates during playback."""
        self._on_position_callback = callback
    
    def _start_position_thread(self):
        """Start thread to report position updates."""
        if self._position_thread and self._position_thread.is_alive():
            return
        
        self._stop_position_thread = False
        self._position_thread = threading.Thread(target=self._position_loop, daemon=True)
        self._position_thread.start()
    
    def _position_loop(self):
        """Background thread to report position."""
        while not self._stop_position_thread:
            if self._player and self._player.is_playing():
                pos = self.get_position()
                if self._on_position_callback:
                    try:
                        self._on_position_callback(pos)
                    except Exception:
                        pass
            time.sleep(0.05)  # 50ms updates
    
    def release(self):
        """Release all resources."""
        self._stop_position_thread = True
        self._close_fullscreen_window()
        
        # Stop NDI before releasing VLC resources
        try:
            self.stop_ndi()
        except Exception:
            pass
        
        try:
            if self._player:
                self._player.stop()
                self._player.release()
                self._player = None
            
            if self._fullscreen_player:
                self._fullscreen_player.stop()
                self._fullscreen_player.release()
                self._fullscreen_player = None
            
            if self._audio_player:
                self._audio_player.stop()
                self._audio_player.release()
                self._audio_player = None
            
            if self._media:
                self._media.release()
                self._media = None
            
            if self._fullscreen_media:
                self._fullscreen_media.release()
                self._fullscreen_media = None
            
            if self._audio_media:
                self._audio_media.release()
                self._audio_media = None
            
            # Release all THREE VLC instances
            if self._instance:
                self._instance.release()
                self._instance = None
            
            if self._fullscreen_instance:
                self._fullscreen_instance.release()
                self._fullscreen_instance = None
            
            if self._audio_instance:
                self._audio_instance.release()
                self._audio_instance = None
            
            # Destroy dummy hidden window on Windows
            if sys.platform == 'win32' and self._dummy_hwnd:
                try:
                    import ctypes
                    ctypes.windll.user32.DestroyWindow(self._dummy_hwnd)
                    print(f"[Video] Dummy HWND {self._dummy_hwnd} destroyed")
                except Exception as e:
                    print(f"[Video] Failed to destroy dummy HWND: {e}")
                self._dummy_hwnd = None
                
        except Exception as e:
            print(f"[Video] Release error: {e}")
        
        self._is_loaded = False
        self._file_path = None
    
    def __del__(self):
        """Destructor."""
        self.release()


class VideoPreviewFrame:
    """
    Tkinter-embeddable video preview frame.
    
    Usage:
        preview = VideoPreviewFrame(parent_frame, video_player)
        preview.pack(fill="both", expand=True)
    """
    
    def __init__(self, parent, video_player: VideoPlayer, width: int = 320, height: int = 180,
                 on_ready: Optional[Callable] = None):
        """
        Create a video preview frame.
        
        Args:
            parent: Tkinter parent widget
            video_player: VideoPlayer instance to preview
            width: Preview width
            height: Preview height
            on_ready: Optional callback when preview is ready (HWND set)
        """
        try:
            import tkinter as tk
        except ImportError:
            raise ImportError("Tkinter not available")
        
        self._player = video_player
        self._on_ready = on_ready
        self._frame = tk.Frame(parent, bg='black', width=width, height=height)
        self._frame.pack_propagate(False)
        
        # Create canvas for video
        self._canvas = tk.Canvas(self._frame, bg='black', highlightthickness=0,
                                  width=width, height=height)
        self._canvas.pack(fill='both', expand=True)
        
        # Bind to get window handle after it's mapped
        self._canvas.bind('<Map>', self._on_map)
        self._hwnd = None
        self._preview_active = False
    
    def _on_map(self, event):
        """Called when canvas is mapped (visible)."""
        self._update_hwnd()
        # Enable preview BEFORE calling ready callback (so seek has HWND set)
        self.enable_preview()
        # Call ready callback if provided (e.g., to seek to current frame)
        if self._on_ready:
            try:
                self._on_ready()
            except Exception as e:
                print(f"[Video Preview] on_ready callback failed: {e}")
    
    def _update_hwnd(self):
        """Update the window handle and set it on the video player."""
        try:
            if sys.platform == 'win32':
                self._hwnd = self._canvas.winfo_id()
                print(f"[Video Preview] Canvas HWND: {self._hwnd}")
        except Exception as e:
            print(f"[Video] Failed to get preview window handle: {e}")
    
    def set_player(self, video_player: 'VideoPlayer'):
        """Update the video player reference (for when a new video is loaded)."""
        self._player = video_player
        self._preview_active = False  # Reset so enable_preview will run
        print(f"[Video Preview] Player reference updated")
        # Re-enable preview with new player
        if self._hwnd:
            self.enable_preview()
    
    def enable_preview(self):
        """Enable video rendering to preview window."""
        # Make sure HWND is retrieved if not already
        if not self._hwnd:
            self._update_hwnd()
        
        if self._player and self._hwnd and not self._preview_active:
            try:
                # Use the VideoPlayer's set_preview_window method
                self._player.set_preview_window(self._hwnd)
                self._preview_active = True
                print(f"[Video Preview] Enabled with HWND {self._hwnd}")
            except Exception as e:
                print(f"[Video Preview] Enable failed: {e}")
    
    def disable_preview(self):
        """Disable video rendering to preview window (VLC handles its own output)."""
        self._preview_active = False
    
    def get_frame(self):
        """Get the Tkinter frame widget."""
        return self._frame
    
    def pack(self, **kwargs):
        """Pack the frame."""
        self._frame.pack(**kwargs)
    
    def grid(self, **kwargs):
        """Grid the frame."""
        self._frame.grid(**kwargs)
    
    def place(self, **kwargs):
        """Place the frame."""
        self._frame.place(**kwargs)
    
    def pack_forget(self):
        """Hide the frame."""
        self._frame.pack_forget()
    
    def destroy(self):
        """Destroy the frame."""
        self._frame.destroy()


# Convenience functions

def get_media_duration(file_path: str) -> Optional[float]:
    """
    Get duration of a media file (audio or video).
    
    Args:
        file_path: Path to media file
        
    Returns:
        Duration in seconds, or None if unable to determine
    """
    if not os.path.exists(file_path):
        return None
    
    if is_video_file(file_path):
        # Use VLC for video duration
        if HAS_VLC:
            try:
                instance = vlc.Instance('--quiet')
                media = instance.media_new(file_path)
                media.parse_with_options(vlc.MediaParseFlag.local, timeout=5000)
                
                for _ in range(20):
                    if media.is_parsed():
                        break
                    time.sleep(0.1)
                
                duration_ms = media.get_duration()
                media.release()
                instance.release()
                
                if duration_ms > 0:
                    return duration_ms / 1000.0
            except Exception as e:
                print(f"[Video] Failed to get duration: {e}")
        return None
    else:
        # Use audio module for audio files
        try:
            from . import audio
            return audio.get_audio_duration(file_path)
        except Exception:
            return None


def create_video_player() -> Optional[VideoPlayer]:
    """
    Create a new VideoPlayer instance if VLC is available.
    
    Returns:
        VideoPlayer instance, or None if not available
    """
    if not HAS_VLC:
        print("[Video] VLC not available - install python-vlc and VLC media player")
        return None
    
    player = VideoPlayer()
    if player.is_available():
        return player
    return None
