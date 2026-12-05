import tkinter as tk
from tkinter import filedialog, messagebox, ttk
import threading
import time
import socket
import base64
from datetime import timedelta
import wave
import struct
import os
import sys
import json
import webbrowser

_VERBOSE_ENABLED = False


def _resolve_verbose_file() -> str:
    candidates = []
    try:
        base_dir = os.path.dirname(os.path.abspath(__file__))
        candidates.append(os.path.abspath(os.path.join(base_dir, "..", "debug.txt")))
    except Exception:
        pass
    if os.name == "nt":
        for env_key in ("LOCALAPPDATA", "APPDATA"):
            try:
                base_path = os.environ.get(env_key)
                if base_path:
                    candidates.append(os.path.join(base_path, "TimelineEditor", "debug.txt"))
            except Exception:
                pass
    try:
        candidates.append(os.path.join(os.path.expanduser("~"), "TimelineEditor", "debug.txt"))
    except Exception:
        pass
    candidates.append(os.path.abspath("debug.txt"))

    for candidate in candidates:
        try:
            folder = os.path.dirname(candidate)
            if folder and not os.path.exists(folder):
                os.makedirs(folder, exist_ok=True)
            with open(candidate, "a", encoding="ascii", errors="replace", newline="\r\n"):
                pass
            return os.path.abspath(candidate)
        except Exception:
            continue
    return os.path.abspath("debug.txt")


_VERBOSE_FILE = _resolve_verbose_file()
_VERBOSE_MAX_BYTES = 5 * 1024 * 1024  # 5 MB simple rollover

def set_verbose_logging(enabled: bool):
    global _VERBOSE_ENABLED
    _VERBOSE_ENABLED = bool(enabled)

def debug_log(msg: str):
    # Suppress all logging unless verbose is enabled
    if not _VERBOSE_ENABLED:
        return
    try:
        print(msg)
    except Exception:
        pass
    try:
        # Simple rollover if file grows too large
        try:
            if os.path.exists(_VERBOSE_FILE) and os.path.getsize(_VERBOSE_FILE) > _VERBOSE_MAX_BYTES:
                with open(_VERBOSE_FILE, 'w', encoding='ascii', errors='replace', newline='\r\n') as f:
                    f.write("")
        except Exception:
            pass
        with open(_VERBOSE_FILE, 'a', encoding='ascii', errors='replace', newline='\r\n') as f:
            f.write(str(msg) + "\r\n")
    except Exception:
        pass

def force_log(msg: str):
    """Always log regardless of verbose setting."""
    try:
        print(msg)
    except Exception:
        pass
    try:
        with open(_VERBOSE_FILE, 'a', encoding='ascii', errors='replace', newline='\r\n') as f:
            f.write(str(msg) + "\r\n")
    except Exception:
        pass
try:
    import mutagen
    import soundfile as sf
    import numpy as np
    HAS_AUDIO = True
except Exception:
    HAS_AUDIO = False

# Video playback support via VLC
try:
    from shared.video_player import (
        video_available, VideoPlayer, VideoPreviewFrame,
        get_monitors, is_video_file, get_media_formats,
        get_video_formats, get_media_duration
    )
    HAS_VIDEO = video_available()
    if HAS_VIDEO:
        debug_log("VIDEO: VLC video player available")
    else:
        debug_log("VIDEO: VLC not installed or unavailable")
except ImportError:
    HAS_VIDEO = False
    debug_log("VIDEO: shared.video_player module not found")
except Exception as e:
    HAS_VIDEO = False
    debug_log(f"VIDEO: Failed to import video_player: {e}")

# MIDI backends
try:
    import mido  # macOS/Linux backend via python-rtmidi
    HAS_MIDI_MIDO = True
    debug_log("MIDI: mido available (rtmidi backend expected on macOS)")
except:
    HAS_MIDI_MIDO = False
    debug_log("MIDI: mido not available")

# Windows native MIDI support via ctypes
try:
    import ctypes
    import ctypes.wintypes
    HAS_WINDOWS_MIDI = True
    debug_log("MIDI: Windows native MIDI available")
except:
    HAS_WINDOWS_MIDI = False

HAS_MIDI = HAS_WINDOWS_MIDI or HAS_MIDI_MIDO


class TimelineEditorGUI:
    def __init__(self, root, initial_file=None):
        self.root = root
        self._initial_file = initial_file  # Store for loading after UI init
        self.root.title("Timeline - By Nanuvation")
        self.current_timeline_path = None  # Track loaded file path
        self._update_window_title()  # Set initial title
        # Set window icon from assets/icon.ico if available
        try:
            import os
            ico_path = os.path.join(os.path.dirname(os.path.dirname(__file__)), 'assets', 'icon.ico')
            if os.path.exists(ico_path):
                try:
                    # Windows .ico
                    self.root.iconbitmap(default=ico_path)
                except Exception:
                    # Fallback: PNG iconphoto if .ico fails
                    try:
                        import tkinter as tk
                        from PIL import Image, ImageTk
                        img = Image.open(ico_path)
                        photo = ImageTk.PhotoImage(img)
                        self.root.iconphoto(True, photo)
                    except Exception:
                        pass
        except Exception:
            pass
        # Optional splash banner with logo shown briefly on startup
        try:
            # Briefly hide the main window so only the splash is visible
            try:
                self.root.withdraw()
            except Exception:
                pass
            self._show_splash_banner()
        except Exception:
            pass
        # Ensure window is large enough to display SMPTE settings pane without overlap
        try:
            self.root.minsize(1200, 800)
        except Exception:
            pass
        self.root.geometry("1500x900")
        try:
            self.root.state("zoomed")  # Start maximized on Windows
        except Exception:
            pass
        
        self.timeline_data = None
        self.is_playing = False
        self.playhead_pos = 0.0
        self.zoom_level = 100
        # Canvas interaction state
        self.is_dragging = False
        self.dragging_playhead = False
        self._dragging_session_id = None
        self._session_drag_start_x = None
        self.selected_universe = 0
        self.dmx_values = {}
        self.dmx_monitor_running = True
        self.recording = False
        self.recorded_events = []
        # Reset hybrid ignore-on-capture state per recording
        try:
            self._ignore_full_sent = set()
        except Exception:
            self._ignore_full_sent = set()
        self.current_session_id = 0

        # Active lane index for new recordings (None means default base lane)
        self.active_lane_index = None
        # Track all created Art-Net lanes (even empty ones) so they persist when deselected
        self.created_artnet_lanes = set([0, 1])  # Start with lanes 0 and 1
        self.session_palette = [
            "#64b5f6", "#ba68c8", "#ffb74d", "#81c784",
            "#4dd0e1", "#f06292", "#aed581", "#ff8a65"
        ]
        try:
            import tkinter as tk
            # Default to showing channels at startup
            self.monitor_show_channels = tk.BooleanVar(value=True)
        except Exception:
            self.monitor_show_channels = True

        # Capture indicator state
        self._set_record_indicator(False)
        
        # DMX value cache for optimization
        self._last_dmx_values = {}
        
        # Undo/Redo stacks
        self.undo_stack = []
        self.redo_stack = []
        self.max_undo_levels = 50
        
        # Session names
        self.session_names = {}  # {session_id: "name"}
        # Lane names (for Art-Net lanes)
        self.lane_names = {}  # {lane_index: "custom name"}
        
        # Timeline markers
        self.markers = []  # [{"t": time, "label": "name"}]
        
        # Dialog state tracking for hotkey suppression
        self._dialog_open = False
        
        # MIDI markers
        self.midi_markers = []  # [{"t": time, "note": int, "velocity": int, "channel": int, "duration": float}]
        # OSC markers
        self.osc_markers = []  # [{"t": time, "name": str, "ip": str, "port": int, "address": str, "args": list}]
        # Timecode lanes: support SMPTE (audio/LTC) or MTC (MIDI Timecode) sources per lane
        # Each lane: {"t": time, "name": str, "duration": float, "source": "smpte"|"mtc", 
        #             "device": str, "frame_rate": float, "use_smpte_rate": bool, "is_master": bool}
        self.smpte_markers = []
        self.selected_smpte_marker = None
        self.timecode_master_lane = None  # Index of master lane that drives playhead
        # Per-lane timecode listeners (key=lane_index, value=thread/listener_data)
        self.timecode_lane_listeners = {}
        
        # Performance optimization: viewport culling and level-of-detail
        self._viewport_start_time = 0.0  # Start of visible time range
        self._viewport_end_time = 0.0    # End of visible time range
        self._lod_threshold_low = 50     # Zoom level below which to use simplified rendering
        self._lod_threshold_high = 200   # Zoom level above which to render full detail
        self._waveform_processing_thread = None
        self._waveform_processing_cancel = False
        # SMPTE input level monitoring
        try:
            import tkinter as tk
            self.smpte_level_var = tk.StringVar(value="Level: -- dB")
        except Exception:
            self.smpte_level_var = None
        # Selection/drag state for OSC
        self.selected_osc_marker = None
        self.drag_osc_index = None
        self._drag_osc_ref = None
        self._osc_drag_dt = 0.0
        self.selected_midi_marker = None
        # Marker clipboard for copy/paste
        self._marker_clipboard = None
        
        # Loop region
        self.loop_enabled = False
        self.loop_start = 0.0
        self.loop_end = 0.0
        
        # DMX channel filter
        self.dmx_filter_enabled = False
        self.dmx_filter_channels = list(range(512))  # All channels by default
        
        # DMX universe filter - load from config file if exists
        self.universe_filter_enabled = False
        self.universe_filter_list = [0]  # Capture universe 0 by default
        
        # Load DMX filter config
        try:
            import json
            config_file = "dmx_filter_config.json"
            if os.path.exists(config_file):
                with open(config_file, 'r') as f:
                    config = json.load(f)
                    self.universe_filter_enabled = config.get("universe_filter_enabled", False)
                    self.universe_filter_list = config.get("universe_filter_list", [0])
                    self.dmx_filter_enabled = config.get("dmx_filter_enabled", False)
                    self.dmx_filter_channels = config.get("dmx_filter_channels", list(range(512)))
                    # New recording option persistence
                    self.record_changes_only = bool(config.get("record_changes_only", False))
        except Exception as e:
            debug_log(f"Error loading config: {e}")

        # Default monitor universe follows the filter if enabled; otherwise use universe 1
        if self.universe_filter_enabled and self.universe_filter_list:
            self.selected_universe = int(self.universe_filter_list[0])
        else:
            self.selected_universe = 1
        
        # Settings
        self.settings_file = os.path.join(os.path.expanduser("~"), ".timeline_settings.json")
        self.settings = self._load_settings()
        try:
            last_path = self.settings.get("last_opened_timeline") if isinstance(self.settings, dict) else None
        except Exception:
            last_path = None
        # Prioritize command-line initial_file over last opened timeline
        if self._initial_file and os.path.exists(self._initial_file):
            self._pending_startup_timeline = self._initial_file
        else:
            self._pending_startup_timeline = last_path if last_path and os.path.exists(last_path) else None
        # Apply modern ttk theme early so controls render with updated style
        try:
            self.theme = str(self.settings.get("theme", "dark"))
        except Exception:
            self.theme = "dark"
        try:
            import sv_ttk
            # Prefer new API; fall back to legacy helpers
            try:
                sv_ttk.set_theme(self.theme)
            except Exception:
                if self.theme.lower() == "dark":
                    try:
                        sv_ttk.use_dark_theme()
                    except Exception:
                        pass
                else:
                    try:
                        sv_ttk.use_light_theme()
                    except Exception:
                        pass
        except Exception:
            pass
        # Initialize custom colors/styles for tk widgets that sv-ttk doesn't style
        try:
            self._init_theme_styles()
        except Exception:
            pass
        self.network_interface = self.settings.get("network_interface", "0.0.0.0")
        self.audio_device = self.settings.get("audio_device", None)
        self.midi_output_port = self.settings.get("midi_output_port", None)
        self.midi_port = None  # Will be opened when needed
        # OSC network + listener defaults
        try:
            self.osc_network_interface = self.settings.get("osc_network_interface", "0.0.0.0")
        except Exception:
            self.osc_network_interface = "0.0.0.0"
        try:
            self.osc_listener_enabled = bool(self.settings.get("osc_listener_enabled", False))
        except Exception:
            self.osc_listener_enabled = False
        try:
            self.osc_listener_port = int(self.settings.get("osc_listener_port", 8000))
        except Exception:
            self.osc_listener_port = 8000
        try:
            self.osc_listener_bind = self.settings.get("osc_listener_bind", self.osc_network_interface)
        except Exception:
            self.osc_listener_bind = self.osc_network_interface
        # OSC listener runtime state
        self._osc_server = None
        self._osc_server_thread = None
        self.osc_log_text = None
        self.osc_log_max_lines = int(self.settings.get("osc_log_max_lines", 1000))
        # Buffered OSC log (flush ~every 50ms)
        self._osc_log_buffer = []
        self._osc_log_flush_id = None
        # Debounced canvas redraw guard
        self._redraw_scheduled = False
        # Ignore-on-Capture for DMX (learn active channels)
        self.ignored_on_capture_enabled = False
        self.ignored_on_capture = {}
        self.ignored_baseline = {}
        # Session priority (advanced): enable flag and per-session priorities
        self.session_priority_enabled = False
        self.session_priorities = {}
        self.windows_midi_handle = None  # Windows MIDI device handle
        self.last_sent_midi = {}  # Track last sent MIDI markers to avoid duplicates
        # OSC playback helpers
        self.last_sent_osc = {}
        # TTS playback helpers
        self.last_sent_tts = {}
        self._osc_clients = {}
        self._osc_sockets = {}  # cache sockets bound to selected OSC interface per target
        # Recent OSC target IPs (for quick selection in dialogs)
        self.recent_osc_ips = []
        # Presets keyed by name for quick recall
        self.osc_presets = {}
        self.midi_presets = {}
        # TTS presets (list of dicts: {text, device})
        self.tts_presets = []
        # Palette: show imported presets alongside timeline shortcuts
        try:
            self.show_presets_in_palette = bool(self.settings.get("show_presets_in_palette", False))
        except Exception:
            self.show_presets_in_palette = False
        # TTS markers (text-to-speech)
        self.tts_markers = []  # [{"t": time, "text": str, "device": device_index_or_name, "cached_file": path}]
        # Palette display preference: show presets in palette tiles
        try:
            self.show_palette_presets = bool(self.settings.get("show_palette_presets", False))
        except Exception:
            self.show_palette_presets = False
        # Last-used MIDI test params (persisted)
        self.last_test_midi_note = self.settings.get("last_test_midi_note", 60)
        self.last_test_midi_channel = self.settings.get("last_test_midi_channel", 1)
        # MIDI Clock settings
        self.midi_clock_enabled = bool(self.settings.get("midi_clock_enabled", False))
        self.midi_clock_device = self.settings.get("midi_clock_device", None)
        self.midi_clock_bpm = float(self.settings.get("midi_clock_bpm", 120.0))
        self.midi_clock_send_transport = bool(self.settings.get("midi_clock_send_transport", True))
        self._midi_clock_thread = None
        self._midi_clock_running = False
        self._midi_clock_handle = None  # Separate handle for clock device
        # MIDI Timecode (MTC) settings
        try:
            self.mtc_enabled = bool(self.settings.get("mtc_enabled", False))
        except Exception:
            self.mtc_enabled = False
        try:
            self.mtc_device = self.settings.get("mtc_device", None)
        except Exception:
            self.mtc_device = None
        try:
            self.mtc_use_smpte_rate = bool(self.settings.get("mtc_use_smpte_rate", True))
        except Exception:
            self.mtc_use_smpte_rate = True
        try:
            self.mtc_frame_rate = float(self.settings.get("mtc_frame_rate", 30.0))
        except Exception:
            self.mtc_frame_rate = 30.0
        self._mtc_thread = None
        self._mtc_running = False
        self._mtc_handle = None
        self._mtc_use_shared_handle = False
        # MIDI Timecode (MTC) input settings
        try:
            self.timecode_source = str(self.settings.get("timecode_source", "smpte"))
        except Exception:
            self.timecode_source = "smpte"
        try:
            self.mtc_input_enabled = bool(self.settings.get("mtc_input_enabled", False))
        except Exception:
            self.mtc_input_enabled = False
        try:
            self.mtc_input_device = self.settings.get("mtc_input_device", "Auto")
        except Exception:
            self.mtc_input_device = "Auto"
        try:
            self.mtc_input_use_smpte_rate = bool(self.settings.get("mtc_input_use_smpte_rate", True))
        except Exception:
            self.mtc_input_use_smpte_rate = True
        try:
            self.mtc_input_frame_rate = float(self.settings.get("mtc_input_frame_rate", 30.0))
        except Exception:
            self.mtc_input_frame_rate = 30.0
        # MTC diagnostic display
        self.mtc_received_tc_var = None
        self._mtc_in_handle = None
        self._mtc_in_running = False
        self._mtc_in_cb = None
        self._mtc_qf = {i: None for i in range(8)}
        self._mtc_last_qf_time = 0.0
        # Video playback settings
        try:
            self.video_enabled = bool(self.settings.get("video_enabled", True))
        except Exception:
            self.video_enabled = True
        try:
            self.video_output_monitor = int(self.settings.get("video_output_monitor", 0))
        except Exception:
            self.video_output_monitor = 0
        try:
            self.video_fullscreen_on_play = bool(self.settings.get("video_fullscreen_on_play", False))
        except Exception:
            self.video_fullscreen_on_play = False
        try:
            self.video_show_preview = bool(self.settings.get("video_show_preview", True))
        except Exception:
            self.video_show_preview = True
        # Video player instance (created lazily)
        self._video_player = None
        self._video_preview_window = None
        self.video_file = None  # Path to loaded video
        self.media_type = 'audio'  # 'audio' or 'video'
        # Logging verbosity
        self.verbose_logging = bool(self.settings.get("verbose_logging", False))
        force_log(f"=== TimelineEditor Starting - Verbose Logging: {self.verbose_logging} ===")
        force_log(f"Debug file location: {_VERBOSE_FILE}")
        try:
            set_verbose_logging(self.verbose_logging)
            force_log(f"set_verbose_logging called with: {self.verbose_logging}")
            force_log(f"_VERBOSE_ENABLED is now: {_VERBOSE_ENABLED}")
        except Exception as e:
            force_log(f"Failed to set verbose logging: {e}")
        # Log app start when verbose is enabled (app log only)
        try:
            debug_log("APP START: Timeline GUI launching")
            if self.verbose_logging:
                try:
                    if HAS_WINDOWS_MIDI:
                        debug_log("MIDI BACKEND: winmm available")
                    if HAS_MIDI_MIDO:
                        debug_log("MIDI BACKEND: mido available")
                    if not (HAS_WINDOWS_MIDI or HAS_MIDI_MIDO):
                        debug_log("MIDI BACKEND: none available")
                except Exception:
                    pass
        except Exception:
            pass
        # Window geometry persistence
        self.window_width = int(self.settings.get("window_width", 1400))
        self.window_height = int(self.settings.get("window_height", 800))
        self.window_maximized = bool(self.settings.get("window_maximized", True))
        # Sash persistence: store both ratio and pixel
        try:
            self.monitor_sash_ratio = float(self.settings.get("monitor_sash_ratio", 0.7))
        except Exception:
            self.monitor_sash_ratio = 0.7
        try:
            self.monitor_sash_left_px = int(self.settings.get("monitor_sash_left_px", 0))
        except Exception:
            self.monitor_sash_left_px = 0
            # Drag/interaction state
        
        # Store availability flags as instance variables
            # Session dragging
        self.has_midi = HAS_MIDI
        self.has_audio = HAS_AUDIO
            # OSC marker dragging
        
        # Splash settings
            # MIDI marker dragging (initialize to avoid AttributeErrors during drag/release)
        self.splash_enabled = bool(self.settings.get("splash_enabled", True))
        self.splash_duration_ms = int(self.settings.get("splash_duration_ms", 10000))
        # SMPTE strict mode: only accept real decoded frames; no time-based fallback
        try:
            if 'smpte_strict' not in self.settings:
                self.settings['smpte_strict'] = True
                self._save_settings()
        except Exception:
            pass

        self._check_audio_dependencies()
        # Update build_info.json at startup so About shows recent build/run time
        try:
            here = os.path.dirname(__file__)
            bi_path = os.path.join(here, "build_info.json")
            import datetime
            # Write local time for clarity
            local_now = datetime.datetime.now().astimezone()
            info = {"build_time": local_now.isoformat()}
            with open(bi_path, "w", encoding="utf-8") as f:
                import json
                json.dump(info, f, indent=2)
        except Exception:
            pass
        self._setup_ui()
        # Bind keyboard shortcut for adding OSC marker ('o')
        try:
            def _on_o_key(e):
                if getattr(self, '_dialog_open', False):
                    return
                self._add_osc_marker()
            self.root.bind("<KeyPress-o>", _on_o_key)
            # Bind keyboard shortcut for adding SMPTE marker ('s') with variants
            self.root.bind("<KeyPress-s>", lambda e: self._add_smpte_marker())
            self.root.bind("<s>", lambda e: self._add_smpte_marker())
            self.root.bind("<KeyPress-S>", lambda e: self._add_smpte_marker())
            # Bind 't' to add Text-to-Speech marker
            def _on_t_key(e):
                if getattr(self, '_dialog_open', False):
                    return
                self._add_tts_marker()
            self.root.bind("<KeyPress-t>", _on_t_key)
            # Bind 'a' globally to toggle Art-Net recording (start/stop)
            # Use bind_all so it works regardless of focus, but check for dialogs
            def _on_a_key(e):
                if getattr(self, '_dialog_open', False):
                    return
                # Check if focus is in text entry
                try:
                    w = self.root.focus_get()
                    if w is not None:
                        cls = str(getattr(w, 'winfo_class', lambda: '')())
                        if cls in ("Entry", "TEntry", "Text", "Spinbox", "TSpinbox", "Combobox", "TCombobox"):
                            return
                except Exception:
                    pass
                self._toggle_recording()
            self.root.bind_all("<KeyPress-a>", _on_a_key)
        except Exception:
            pass
        # Restore window geometry before sash placement
        def _restore_window_geometry():
            try:
                if self.window_maximized:
                    try:
                        self.root.state("zoomed")
                    except Exception:
                        pass
                else:
                    # Restore size and, if available, position
                    try:
                        x = int(self.settings.get("window_x")) if "window_x" in self.settings else None
                        y = int(self.settings.get("window_y")) if "window_y" in self.settings else None
                    except Exception:
                        x = y = None
                    if x is not None and y is not None:
                        self.root.geometry(f"{self.window_width}x{self.window_height}+{x}+{y}")
                    else:
                        self.root.geometry(f"{self.window_width}x{self.window_height}")
            except Exception:
                pass
        self.root.after(100, _restore_window_geometry)
        try:
            if self._pending_startup_timeline:
                def _auto_open_last():
                    try:
                        if self._load_timeline_path(self._pending_startup_timeline, show_error=False, remember=False):
                            try:
                                self._show_status(f"Loaded {os.path.basename(self._pending_startup_timeline)}")
                            except Exception:
                                pass
                            # SMPTE listener startup handled in timeline load path
                            # Ensure view fits after initial layout settles
                            try:
                                self.waveform_cached = False
                            except Exception:
                                pass
                            try:
                                self.root.after(250, self._zoom_fit)
                            except Exception:
                                pass
                    except Exception:
                        pass
                self.root.after(750, _auto_open_last)
        except Exception:
            pass
        self._start_dmx_monitor()
        # Start OSC listener if enabled in settings
        try:
            if bool(getattr(self, 'osc_listener_enabled', False)):
                # Defer to main loop to avoid blocking init
                self.root.after(0, self._ensure_osc_listener_running)
        except Exception:
            pass
        # Generic drag tracking for zoom-box and motion threshold
        self.drag_start = None
        self.zoom_box_id = None
        # Minimal pixel movement before starting a drag selection
        self.drag_threshold_distance = 6.0

    def _show_splash_banner(self):
        """Show a simple splash banner with logo before the UI loads."""
        try:
            if not getattr(self, "splash_enabled", True):
                return
            # Ensure geometry info is up-to-date so centering works reliably
            try:
                self.root.update_idletasks()
            except Exception:
                pass
            splash = tk.Toplevel(self.root)
            # Withdraw first to avoid on-screen resize flicker while we compute geometry
            try:
                splash.withdraw()
            except Exception:
                pass
            splash.overrideredirect(True)
            splash.configure(bg="#ffffff")
            # Precompute target size (default or logo-based) before showing the window
            default_w, default_h = 460, 260
            target_w, target_h = default_w, default_h

            # Simple content frame (no border)
            frame = tk.Frame(splash, bg="#ffffff")
            # Try to load logo image next to the script (png recommended)
            logo_path_candidates = [
                os.path.join(os.path.dirname(__file__), "logo.png"),
                os.path.join(os.path.dirname(__file__), "assets", "logo.png"),
                os.path.join(os.path.dirname(os.path.dirname(__file__)), "logo.png"),
            ]
            logo_img = None
            for p in logo_path_candidates:
                if os.path.exists(p):
                    # Try Tk's native PhotoImage first (no PIL required)
                    try:
                        logo_img = tk.PhotoImage(file=p)
                        # Optionally subsample if extremely large
                        try:
                            if logo_img.width() > 640:
                                logo_img = logo_img.subsample(max(1, logo_img.width() // 320))
                        except Exception:
                            pass
                        break
                    except Exception:
                        # Fallback to PIL if available
                        try:
                            from PIL import Image, ImageTk
                            img = Image.open(p)
                            img = img.convert("RGBA")
                            max_w, max_h = 320, 120
                            img.thumbnail((max_w, max_h))
                            logo_img = ImageTk.PhotoImage(img)
                            break
                        except Exception:
                            logo_img = None
                            # continue checking other candidate paths

            if logo_img is not None:
                # If we have a logo, compute splash size to match logo dimensions with padding
                try:
                    logo_w = int(logo_img.width())
                    logo_h = int(logo_img.height())
                    # Persist timeline logo dimensions for consistent sizing elsewhere
                    try:
                        self._timeline_logo_dimensions = (logo_w, logo_h)
                    except Exception:
                        pass
                    pad_top = 32
                    pad_bottom = 12
                    # Provide more vertical room to ensure text never clips
                    text_block_h = 72
                    target_w = max(logo_w + 48, 320)  # side padding
                    target_h = max(logo_h + pad_top + pad_bottom + text_block_h, 200)
                except Exception:
                    target_w, target_h = default_w, default_h
                tk.Label(frame, image=logo_img, bg="#ffffff").pack(pady=(32, 8))
                # Keep reference to avoid GC
                splash.logo_img = logo_img
            else:
                tk.Label(frame, text="Timeline", fg="#000000", bg="#ffffff", font=("Segoe UI", 28, "bold")).pack(pady=(40, 10))

            tk.Label(frame, text="Art-Net DMX Recorder & Player", fg="#333333", bg="#ffffff", font=("Segoe UI", 11)).pack()
            tk.Label(frame, text="Loading…", fg="#555555", bg="#ffffff", font=("Segoe UI", 10)).pack(pady=(14, 0))

            # Pack content normally without custom border
            try:
                frame.pack(fill=tk.BOTH, expand=True)
            except Exception:
                pass

            # Set final geometry once and show the splash to avoid resize flicker
            try:
                # Ensure metrics are available
                splash.update_idletasks()
                sx = (splash.winfo_screenwidth() // 2) - (target_w // 2)
                sy = (splash.winfo_screenheight() // 2) - (target_h // 2)
                splash.geometry(f"{target_w}x{target_h}+{sx}+{sy}")
                splash.deiconify()
                # Now raise and keep on top to avoid stacking issues
                try:
                    splash.attributes("-topmost", True)
                    splash.lift()
                except Exception:
                    pass
                # Force an immediate draw so logo appears without delay
                try:
                    splash.update()
                except Exception:
                    pass
            except Exception:
                pass

            # Close splash after short delay and before building the rest of UI
            def _close_splash():
                try:
                    splash.destroy()
                    # Bring main window to foreground once splash closes
                    try:
                        self.root.deiconify()
                        self.root.lift()
                        self.root.focus_force()
                    except Exception:
                        pass
                except Exception:
                    pass
            # Show for configured duration
            try:
                dur = int(getattr(self, "splash_duration_ms", 4000))
            except Exception:
                dur = 4000
            self.root.after(max(300, dur), _close_splash)
            # Allow user to dismiss early by click or key
            try:
                splash.bind("<Button-1>", lambda e: _close_splash())
                splash.bind("<Key>", lambda e: _close_splash())
            except Exception:
                pass
        except Exception:
            pass
    def _set_record_indicator(self, active: bool):
        """Update capture indicator label color/text."""
        if not hasattr(self, "capture_indicator"):
            return
        if active:
            self.capture_indicator.config(text="CAPTURE ON", bg="#c62828", fg="white")
        else:
            self.capture_indicator.config(text="CAPTURE OFF", bg="#2b2b2b", fg="lightgray")

    # Transport UI highlighting helpers
    def _set_transport_lights(self, mode: str | None):
        """Highlight transport buttons by mode: 'play', 'pause', 'stop', or None."""
        try:
            dark = getattr(self, 'theme', 'dark') == 'dark'
            pal = {
                'normal_bg': '#424242' if dark else '#e0e0e0',
                'normal_fg': 'white' if dark else '#222222',
                'play_bg': '#2e7d32',
                'pause_bg': '#f9a825',
                'stop_bg': '#c62828',
                'rewind_bg': '#1565c0',
                'active_fg_dark': 'white',
                'active_fg_light': '#1b1b1b',
            }
            def set_btn(btn, bg, fg):
                try:
                    if btn:
                        btn.configure(bg=bg, fg=fg)
                except Exception:
                    pass
            # Reset all to normal
            set_btn(getattr(self, 'play_btn', None), pal['normal_bg'], pal['normal_fg'])
            set_btn(getattr(self, 'pause_btn', None), pal['normal_bg'], pal['normal_fg'])
            set_btn(getattr(self, 'stop_btn', None), pal['normal_bg'], pal['normal_fg'])
            set_btn(getattr(self, 'rewind_btn', None), pal['normal_bg'], pal['normal_fg'])
            # Light the active one
            if mode == 'play' and hasattr(self, 'play_btn') and self.play_btn:
                set_btn(self.play_btn, pal['play_bg'], pal['active_fg_dark'])
            elif mode == 'pause' and hasattr(self, 'pause_btn') and self.pause_btn:
                set_btn(self.pause_btn, pal['pause_bg'], pal['active_fg_light'])
            elif mode == 'stop' and hasattr(self, 'stop_btn') and self.stop_btn:
                set_btn(self.stop_btn, pal['stop_bg'], pal['active_fg_dark'])
        except Exception:
            pass

    def _flash_button(self, widget, active_style: str | None, duration_ms: int = 180):
        """Temporarily apply an active background to a tk.Button for visual feedback."""
        try:
            if not widget:
                return
            # Determine color palette
            dark = getattr(self, 'theme', 'dark') == 'dark'
            pal = {
                'normal_bg': '#424242' if dark else '#e0e0e0',
                'normal_fg': 'white' if dark else '#222222',
                'rewind_bg': '#1565c0',
            }
            try:
                orig_bg = widget.cget('bg')
                orig_fg = widget.cget('fg')
            except Exception:
                orig_bg = pal['normal_bg']; orig_fg = pal['normal_fg']
            try:
                widget.configure(bg=pal['rewind_bg'], fg='white')
            except Exception:
                return
            def _restore():
                try:
                    widget.configure(bg=orig_bg, fg=orig_fg)
                except Exception:
                    pass
            try:
                self.root.after(max(60, int(duration_ms)), _restore)
            except Exception:
                _restore()
        except Exception:
            pass

    def _update_window_title(self):
        """Update window title to show current file name and dirty status."""
        base_title = "Timeline - By Nanuvation"
        if self.current_timeline_path:
            try:
                filename = os.path.basename(self.current_timeline_path)
                dirty_mark = " *" if getattr(self, 'is_dirty', False) else ""
                self.root.title(f"{base_title} - {filename}{dirty_mark}")
            except Exception:
                self.root.title(base_title)
        else:
            self.root.title(base_title)
    
    def _show_status(self, message: str, timeout: float = 1.5):
        """Show a transient status message near the bottom of the window."""
        try:
            # Avoid logging tooltip/status messages to debug to reduce noise
            # Skip messages that look like tips or transient UI hints
            try:
                if not (message.startswith("Tip:") or message.startswith("TIP:") or message.startswith("Hint:") or message.startswith("HINT:")):
                    debug_log(f"STATUS: {message}")
            except Exception:
                pass
            if not hasattr(self, "_status_label"):
                self._status_label = tk.Label(self.root, text="", bg="#333", fg="white", font=("Arial", 9))
                self._status_label.place(relx=0.5, rely=0.98, anchor="s")
            self._status_label.config(text=message)
            # Hide after timeout
            def hide():
                try:
                    self._status_label.config(text="")
                except Exception:
                    pass
            self.root.after(int(timeout * 1000), hide)
        except Exception:
            pass

    # Enforce that timeline content and lanes do not exceed audio length
    def _prune_content_beyond_audio(self):
        try:
            # Require a loaded audio track with a valid duration
            if not getattr(self, 'audio_file', None):
                return
            dur = float(getattr(self, 'audio_duration', 0.0)) if getattr(self, 'audio_duration', None) is not None else 0.0
            if dur <= 0.0:
                return
            removed = {"events": 0, "midi": 0, "osc": 0, "tts": 0, "markers": 0}
            # Events
            try:
                if getattr(self, 'timeline_data', None):
                    kept = []
                    for e in self.timeline_data:
                        try:
                            if float(e.get('t', 0.0)) <= dur:
                                kept.append(e)
                            else:
                                removed["events"] += 1
                        except Exception:
                            kept.append(e)
                    self.timeline_data = kept
            except Exception:
                pass
            # MIDI markers
            try:
                if getattr(self, 'midi_markers', None) is not None:
                    kept = []
                    for m in self.midi_markers:
                        try:
                            if float(m.get('t', 0.0)) <= dur:
                                kept.append(m)
                            else:
                                removed["midi"] += 1
                        except Exception:
                            kept.append(m)
                    self.midi_markers = kept
            except Exception:
                pass
            # OSC markers
            try:
                if getattr(self, 'osc_markers', None) is not None:
                    kept = []
                    for m in self.osc_markers:
                        try:
                            if float(m.get('t', 0.0)) <= dur:
                                kept.append(m)
                            else:
                                removed["osc"] += 1
                        except Exception:
                            kept.append(m)
                    self.osc_markers = kept
            except Exception:
                pass
            # TTS markers
            try:
                if getattr(self, 'tts_markers', None) is not None:
                    kept = []
                    for m in self.tts_markers:
                        try:
                            if float(m.get('t', 0.0)) <= dur:
                                kept.append(m)
                            else:
                                removed["tts"] += 1
                        except Exception:
                            kept.append(m)
                    self.tts_markers = kept
            except Exception:
                pass
            # Generic markers
            try:
                if getattr(self, 'markers', None) is not None:
                    kept = []
                    for m in self.markers:
                        try:
                            if float(m.get('t', 0.0)) <= dur:
                                kept.append(m)
                            else:
                                removed["markers"] += 1
                        except Exception:
                            kept.append(m)
                    self.markers = kept
            except Exception:
                pass
            # Clamp loop points
            try:
                if getattr(self, 'loop_end', 0.0) > dur:
                    self.loop_end = dur
                if getattr(self, 'loop_start', 0.0) > dur:
                    self.loop_enabled = False
                    self.loop_start = 0.0
            except Exception:
                pass
            # Update UI and report
            try:
                total_removed = sum(removed.values())
                if total_removed:
                    self._show_status(f"Pruned {total_removed} items beyond audio length")
                    try:
                        debug_log(f"PRUNE: removed beyond audio dur={dur:.3f}s -> {removed}")
                    except Exception:
                        pass
            except Exception:
                pass
        except Exception:
            pass

    def _flash_midi_activity(self):
        """Flash a small MIDI activity indicator in the main UI."""
        try:
            # Ensure monitor activity widgets exist if monitor_frame is available
            try:
                if hasattr(self, "monitor_frame") and self.monitor_frame:
                    if not hasattr(self, "monitor_activity_frame") or self.monitor_activity_frame is None:
                        # Build minimal activity UI if missing
                        self.monitor_activity_frame = tk.Frame(self.monitor_frame, bg="#ffffff")
                        self.monitor_midi_col = tk.Frame(self.monitor_activity_frame, bg="#ffffff")
                        self.monitor_midi_light = tk.Label(self.monitor_midi_col, text="MIDI", width=6,
                                                           bg="#dddddd", fg="#222222", font=("Segoe UI", 9, "bold"),
                                                           relief="groove")
                        self.monitor_midi_last_label = tk.Label(self.monitor_midi_col, text="—", bg="#ffffff",
                                                                fg="#333333", font=("Segoe UI", 9))
                        self.monitor_midi_light.pack(fill="x", padx=8, pady=(0, 2))
                        self.monitor_midi_last_label.pack(fill="x", padx=8, pady=(0, 6))
                        self.monitor_osc_col = tk.Frame(self.monitor_activity_frame, bg="#ffffff")
                        self.monitor_osc_light = tk.Label(self.monitor_osc_col, text="OSC", width=6,
                                                          bg="#dddddd", fg="#222222", font=("Segoe UI", 9, "bold"),
                                                          relief="groove")
                        self.monitor_osc_last_label = tk.Label(self.monitor_osc_col, text="—", bg="#ffffff",
                                                               fg="#333333", font=("Segoe UI", 9))
                        self.monitor_osc_light.pack(fill="x", padx=8, pady=(0, 2))
                        self.monitor_osc_last_label.pack(fill="x", padx=8, pady=(0, 6))
                        self.monitor_midi_col.pack(side="left", fill="x", expand=True)
                        self.monitor_osc_col.pack(side="left", fill="x", expand=True)
                        self.monitor_activity_frame.pack(fill="x")
            except Exception:
                pass
            # Remove legacy top-right MIDI indicator if present; use monitor lights only
            try:
                if hasattr(self, "_midi_indicator") and self._midi_indicator:
                    self._midi_indicator.destroy()
                    self._midi_indicator = None
            except Exception:
                pass
            def do_flash():
                try:
                    if hasattr(self, "monitor_midi_light") and self.monitor_midi_light:
                        # Flash lighter purple to match MIDI marker fill
                        self.monitor_midi_light.config(bg="mediumpurple")
                    if hasattr(self, "_last_midi_note_text") and hasattr(self, "monitor_midi_last_label"):
                        self.monitor_midi_last_label.config(text=self._last_midi_note_text)
                except Exception:
                    pass
            def reset():
                try:
                    if hasattr(self, "monitor_midi_light") and self.monitor_midi_light:
                        self.monitor_midi_light.config(bg="#dddddd")
                except Exception:
                    pass
            # Ensure UI updates happen on the Tk main thread
            self.root.after(0, do_flash)
            self.root.after(200, reset)
        except Exception:
            pass

    def _apply_show_channels_state(self):
        """Show or hide the DMX channel grid and header based on monitor_show_channels."""
        try:
            show = bool(self.monitor_show_channels.get() if hasattr(self.monitor_show_channels, 'get') else self.monitor_show_channels)
            # If widgets are not built yet, nothing to toggle
            if not hasattr(self, 'monitor_channels_header') or not hasattr(self, '_monitor_canvas') or not hasattr(self, '_monitor_scrollbar'):
                return
            if show:
                try:
                    self.monitor_channels_header.configure(bg=getattr(self, "_c_panel_bg", "#ffffff"), fg=getattr(self, "_c_fg", "#000000"))
                    self.monitor_channels_header.pack(fill="x", padx=8, pady=(0, 6))
                except Exception:
                    pass
                # Show controls row (Universe, Speed, Target IP)
                try:
                    if hasattr(self, 'monitor_controls_frame') and self.monitor_controls_frame:
                        self.monitor_controls_frame.pack(fill="x", padx=8, pady=(0, 6))
                except Exception:
                    pass
                try:
                    try:
                        self._monitor_canvas.configure(bg=getattr(self, "_c_panel_bg", "#ffffff"))
                    except Exception:
                        pass
                    self._monitor_canvas.pack(side="left", fill="both", expand=True)
                    self._monitor_scrollbar.pack(side="right", fill="y")
                except Exception:
                    pass
            else:
                try:
                    self.monitor_channels_header.pack_forget()
                except Exception:
                    pass
                # Hide controls row
                try:
                    if hasattr(self, 'monitor_controls_frame') and self.monitor_controls_frame:
                        self.monitor_controls_frame.pack_forget()
                except Exception:
                    pass
                try:
                    self._monitor_canvas.pack_forget()
                    self._monitor_scrollbar.pack_forget()
                except Exception:
                    pass
        except Exception:
            pass

    def _flash_osc_activity(self, message_text: str):
        """Flash OSC activity in the monitor and record last message text."""
        try:
            # Ensure monitor activity widgets exist if monitor_frame is available
            try:
                if hasattr(self, "monitor_frame") and self.monitor_frame:
                    if not hasattr(self, "monitor_activity_frame") or self.monitor_activity_frame is None:
                        # Build minimal activity UI if missing
                        self.monitor_activity_frame = tk.Frame(self.monitor_frame, bg="#ffffff")
                        self.monitor_midi_col = tk.Frame(self.monitor_activity_frame, bg="#ffffff")
                        self.monitor_midi_light = tk.Label(self.monitor_midi_col, text="MIDI", width=6,
                                                           bg="#dddddd", fg="#222222", font=("Segoe UI", 9, "bold"),
                                                           relief="groove")
                        self.monitor_midi_last_label = tk.Label(self.monitor_midi_col, text="—", bg="#ffffff",
                                                                fg="#333333", font=("Segoe UI", 9))
                        self.monitor_midi_light.pack(fill="x", padx=8, pady=(0, 2))
                        self.monitor_midi_last_label.pack(fill="x", padx=8, pady=(0, 6))
                        self.monitor_osc_col = tk.Frame(self.monitor_activity_frame, bg="#ffffff")
                        self.monitor_osc_light = tk.Label(self.monitor_osc_col, text="OSC", width=6,
                                                          bg="#dddddd", fg="#222222", font=("Segoe UI", 9, "bold"),
                                                          relief="groove")
                        self.monitor_osc_last_label = tk.Label(self.monitor_osc_col, text="—", bg="#ffffff",
                                                               fg="#333333", font=("Segoe UI", 9))
                        self.monitor_osc_light.pack(fill="x", padx=8, pady=(0, 2))
                        self.monitor_osc_last_label.pack(fill="x", padx=8, pady=(0, 6))
                        self.monitor_midi_col.pack(side="left", fill="x", expand=True)
                        self.monitor_osc_col.pack(side="left", fill="x", expand=True)
                        self.monitor_activity_frame.pack(fill="x")
            except Exception:
                pass
            def do_flash():
                try:
                    # Update last-message label
                    self._last_osc_text = message_text
                    if hasattr(self, "monitor_osc_last_label") and self.monitor_osc_last_label:
                        self.monitor_osc_last_label.config(text=message_text)
                    # Flash light
                    if hasattr(self, "monitor_osc_light") and self.monitor_osc_light:
                        self.monitor_osc_light.config(bg="#80d8ff")  # light blue
                except Exception:
                    pass
            def reset():
                try:
                    if hasattr(self, "monitor_osc_light") and self.monitor_osc_light:
                        self.monitor_osc_light.config(bg="#dddddd")
                except Exception:
                    pass
            # Ensure UI updates happen on the Tk main thread
            self.root.after(0, do_flash)
            self.root.after(200, reset)
        except Exception:
            pass
    
    def _check_audio_dependencies(self):
        """Check if audio libraries are available."""
        try:
            import mutagen  # noqa: F401
            import soundfile  # noqa: F401
            self.has_audio = True
        except Exception:
            self.has_audio = False

    def _new_timeline(self):
        """Create a new empty timeline and reset relevant state."""
        # Core timeline structures
        self.timeline_data = []
        self.recorded_events = []
        self.session_bounds = {}
        self.selected_frame = None
        self.selected_session = None
        self.playhead_pos = 0.0
        # Looping
        self.loop_enabled = False
        self.loop_start = 0.0
        self.loop_end = 0.0
        # Audio state
        self.audio_file = None
        self.audio_data = None
        self.audio_duration = 0.0
        try:
            if getattr(self, "audio_label", None):
                self.audio_label.config(text="None", foreground="cyan")
        except Exception:
            pass
        # Video state - stop and release video player
        try:
            if hasattr(self, '_stop_video'):
                self._stop_video()
        except Exception:
            pass
        try:
            if self._video_player:
                self._video_player.release()
                self._video_player = None
        except Exception:
            pass
        self.video_file = None
        self.media_type = 'audio'
        self._video_preview_visible = False
        try:
            if self._video_preview_window:
                self._video_preview_window.withdraw()
        except Exception:
            pass
        # Undo/redo
        self.undo_stack = []
        self.redo_stack = []
        # Dirty state
        self.is_dirty = False
        # Clear current file path
        self.current_timeline_path = None
        self._update_window_title()
        # Markers
        self.markers = []
        self.midi_markers = []
        self.selected_midi_marker = None
        # OSC markers
        try:
            self.osc_markers = []
        except Exception:
            pass
        # TTS markers
        try:
            self.tts_markers = []
            self.selected_tts_marker = None
            # Clear any TTS playback state/queues/workers
            try:
                self._tts_queue = []
            except Exception:
                pass
            try:
                self._tts_pending = []
            except Exception:
                pass
            try:
                self._tts_streams = []
            except Exception:
                pass
            try:
                self._tts_worker_running = False
            except Exception:
                pass
        except Exception:
            pass
        # SMPTE markers
        try:
            self.smpte_markers = []
            self.selected_smpte_marker = None
            # Disable SMPTE transport until a new SMPTE item exists
            try:
                self.smpte_enabled = False
                if isinstance(getattr(self, 'settings', None), dict):
                    self.settings["smpte_enabled"] = False
                    self._save_settings()
            except Exception:
                pass
            # Stop any active SMPTE listener
            try:
                self._stop_smpte_listener()
            except Exception:
                pass
        except Exception:
            pass
        # Recorder / capture
        self.recording = False
        self.is_playing = False
        # Reset Art-Net capture session counters so next recording starts at 1
        try:
            self.capture_session = 0
            self.current_session_id = 0
            # Also clear any per-session priority or lane assignments
            self.session_priorities = {}
            self.session_lane_assignments = {}
            self.session_lane_index_assignments = {}
            self.session_names = {}
            self.session_bounds = {}
            self.session_frame_bounds = {}
            self.session_label_boxes = {}
            self.session_lane_bands = {}
            self.session_index_by_id = {}
            # Reset created lanes and capture state
            self.created_artnet_lanes = set([0, 1])
            self._capture_prev_frame = {}
            # Reset recorded events buffer
            self.recorded_events = []
        except Exception:
            pass
        try:
            if hasattr(self, "_stop_audio"):
                self._stop_audio()
        except Exception:
            pass
        try:
            if hasattr(self, "_stop_video"):
                self._stop_video()
        except Exception:
            pass
        # Refresh views
        try:
            if hasattr(self, "_update_canvas_view"):
                self._update_canvas_view()
        except Exception:
            pass
        # Also clear Palette shortcuts if visible
        try:
            # Hide presets in palette for a truly empty new timeline
            try:
                self.show_presets_in_palette = False
            except Exception:
                pass
            if getattr(self, 'monitor_mode', 'monitor') == 'palette' and hasattr(self, '_refresh_palette'):
                self._refresh_palette()
        except Exception:
            pass

    def _maybe_save_on_exit(self):
        """Prompt to save changes before exiting, if there are unsaved edits."""
        try:
            if getattr(self, 'is_dirty', False):
                resp = messagebox.askyesnocancel("Save Changes", "You have unsaved changes. Save before exiting?")
                if resp is None:
                    return False  # cancel close
                if resp:
                    try:
                        self._save_timeline()
                        # If still dirty, saving was canceled/failed; abort exit
                        if getattr(self, 'is_dirty', False):
                            return False
                    except Exception:
                        pass
            return True
        except Exception:
            return True
    
    def _save_undo_state(self):
        """Save current state to undo stack."""
        state = {
            "timeline_data": [evt.copy() for evt in self.timeline_data] if self.timeline_data else [],
            "session_names": self.session_names.copy(),
            "markers": [m.copy() for m in self.markers],
            "midi_markers": [m.copy() for m in self.midi_markers],
            "osc_markers": [m.copy() for m in getattr(self, "osc_markers", [])]
        }
        self.undo_stack.append(state)
        if len(self.undo_stack) > self.max_undo_levels:
            self.undo_stack.pop(0)
        # Clear redo stack when new action is taken
        self.redo_stack = []
        # Mark timeline as dirty on any change that records undo state
        try:
            self.is_dirty = True
            self._update_window_title()
        except Exception:
            pass
    
    def _undo(self):
        """Undo last action."""
        if not self.undo_stack:
            return
        
        # Save current state to redo stack
        current_state = {
            "timeline_data": [evt.copy() for evt in self.timeline_data] if self.timeline_data else [],
            "session_names": self.session_names.copy(),
            "markers": [m.copy() for m in self.markers],
            "midi_markers": [m.copy() for m in self.midi_markers],
            "osc_markers": [m.copy() for m in getattr(self, "osc_markers", [])]
        }
        self.redo_stack.append(current_state)
        
        # Restore previous state
        state = self.undo_stack.pop()
        self.timeline_data = state["timeline_data"]
        self.session_names = state["session_names"]
        self.markers = state["markers"]
        self.osc_markers = state.get("osc_markers", getattr(self, "osc_markers", []))
        self.waveform_cached = False
        self._update_canvas_view()
    
    def _redo(self):
        """Redo last undone action."""
        if not self.redo_stack:
            return
        
        # Save current state to undo stack
        current_state = {
            "timeline_data": [evt.copy() for evt in self.timeline_data] if self.timeline_data else [],
            "session_names": self.session_names.copy(),
            "markers": [m.copy() for m in self.markers],
            "midi_markers": [m.copy() for m in self.midi_markers],
            "osc_markers": [m.copy() for m in getattr(self, "osc_markers", [])]
        }
        self.undo_stack.append(current_state)
        
        # Restore redo state
        state = self.redo_stack.pop()
        self.timeline_data = state["timeline_data"]
        self.session_names = state["session_names"]
        self.markers = state["markers"]
        self.midi_markers = state.get("midi_markers", [])
        self.osc_markers = state.get("osc_markers", getattr(self, "osc_markers", []))
        self.waveform_cached = False
        self._update_canvas_view()

    def _playhead_nudge_amount(self):
        """Compute a sensible nudge step in seconds based on zoom."""
        try:
            # Aim for ~20px per nudge; convert to time by zoom_level (px/sec)
            px = 20
            zl = float(self.zoom_level) if self.zoom_level else 100.0
            step = max(0.01, px / zl)
            return step
        except Exception:
            return 0.1

    def _nudge_playhead(self, dt: float):
        """Move playhead by dt seconds, clamped to timeline/audio bounds."""
        try:
            new_t = float(self.playhead_pos) + float(dt)
        except Exception:
            new_t = self.playhead_pos
        # Clamp between 0 and max timeline length
        max_t = 0.0
        try:
            if self.timeline_data:
                # Use last event time if available
                max_t = max(max_t, max((evt.get("t", 0.0) for evt in self.timeline_data), default=0.0))
        except Exception:
            pass
        try:
            if self.midi_markers:
                max_t = max(max_t, max((m.get("t", 0.0) for m in self.midi_markers), default=0.0))
        except Exception:
            pass
        try:
            if self.osc_markers:
                max_t = max(max_t, max((m.get("t", 0.0) for m in self.osc_markers), default=0.0))
        except Exception:
            pass
        try:
            # Include SMPTE marker end times (t + duration)
            if getattr(self, "smpte_markers", None):
                max_t = max(max_t, max(((m.get("t", 0.0) + float(m.get("duration", 0.0))) for m in self.smpte_markers), default=0.0))
        except Exception:
            pass
        try:
            if self.audio_duration and self.audio_duration > 0:
                max_t = max(max_t, float(self.audio_duration))
        except Exception:
            pass
        # If there is no audio and no other content, but SMPTE exists, use its extent.
        try:
            has_audio = bool(self.audio_duration and self.audio_duration > 0)
        except Exception:
            has_audio = False
        if max_t <= 0:
            # When truly empty, keep unbounded to allow movement; otherwise clamp
            max_t = 1e6  # effectively unbounded
        # If no audio, but SMPTE provided a finite extent, honor that extent
        if not has_audio and getattr(self, "smpte_markers", None):
            smpte_max = 0.0
            try:
                smpte_max = max(((m.get("t", 0.0) + float(m.get("duration", 0.0))) for m in self.smpte_markers), default=0.0)
            except Exception:
                smpte_max = 0.0
            if smpte_max > 0.0:
                max_t = smpte_max
        self.playhead_pos = max(0.0, min(max_t, new_t))
        self.waveform_cached = False
        self._update_canvas_view()
    
    def _rename_session(self):
        """Rename a selected session."""
        if self.selected_session is None:
            messagebox.showwarning("Rename Session", "Please select a session first by clicking on it.")
            return
        
        s_id = self.selected_session
        current_name = self.session_names.get(s_id, f"Session {s_id}")
        
        # Set dialog flag to suppress hotkeys
        self._dialog_open = True
        
        def on_close():
            self._dialog_open = False
            dialog.destroy()
        
        dialog = tk.Toplevel(self.root)
        dialog.title(f"Rename Session {s_id}")
        dialog.geometry("400x150")
        try:
            dialog.configure(bg=getattr(self, "_c_panel_bg", "#ffffff"))
        except Exception:
            pass
        dialog.transient(self.root)
        dialog.grab_set()
        dialog.protocol("WM_DELETE_WINDOW", on_close)
        
        tk.Label(dialog, text=f"Enter new name for Session {s_id}:", bg=getattr(self, "_c_panel_bg", "#ffffff"), fg=getattr(self, "_c_fg", "#000000"), font=("Arial", 10)).pack(pady=10)
        
        name_var = tk.StringVar(value=current_name)
        name_entry = tk.Entry(dialog, textvariable=name_var, bg=getattr(self, "_c_panel_dark", "#e0e0e0"), fg=getattr(self, "_c_fg", "#000000"), width=40, font=("Arial", 10))
        name_entry.pack(pady=10)
        name_entry.select_range(0, tk.END)
        name_entry.focus()
        
        def save_name():
            new_name = name_var.get().strip()
            if new_name:
                # Save undo before mutating
                self._save_undo_state()
                # Keep a snapshot to validate only the intended entry changes
                prev_names = self.session_names.copy()
                self.session_names[s_id] = new_name
                try:
                    debug_log(f"RENAME: sid={s_id} old='{prev_names.get(s_id,"")}' new='{new_name}'")
                except Exception:
                    pass
                # Defensive: ensure no other session name changed inadvertently
                try:
                    for k, v in prev_names.items():
                        if k != s_id and self.session_names.get(k) != v:
                            self.session_names[k] = v
                            try:
                                debug_log(f"RENAME GUARD: restored sid={k} name='{v}'")
                            except Exception:
                                pass
                except Exception:
                    pass
                self.waveform_cached = False
                self._update_canvas_view()
                try:
                    if getattr(self, 'monitor_mode', 'monitor') == 'palette':
                        self._refresh_palette()
                except Exception:
                    pass
                on_close()
        
        button_frame = tk.Frame(dialog, bg=getattr(self, '_c_button_frame_bg', '#f0f0f0'))
        button_frame.pack(pady=10)
        tk.Button(button_frame, text="Save", command=save_name, bg=getattr(self, '_c_button_bg', '#e0e0e0'), fg=getattr(self, '_c_button_fg', '#000000'), width=10).pack(side=tk.LEFT, padx=5)
        tk.Button(button_frame, text="Cancel", command=on_close, bg=getattr(self, '_c_button_bg', '#e0e0e0'), fg=getattr(self, '_c_button_fg', '#000000'), width=10).pack(side=tk.LEFT, padx=5)
        
        name_entry.bind("<Return>", lambda e: save_name())
        name_entry.bind("<Escape>", lambda e: on_close())
    
    def _rename_lane(self, lane_index=None):
        """Rename an Art-Net lane."""
        # If no lane specified, use active lane
        if lane_index is None:
            lane_index = getattr(self, 'active_lane_index', 0)
        if lane_index is None:
            lane_index = 0
        
        # Initialize lane_names if not present
        if not hasattr(self, 'lane_names'):
            self.lane_names = {}
        
        current_name = self.lane_names.get(lane_index, f"Art-Net Lane {lane_index + 1}")
        
        # Set dialog flag to suppress hotkeys
        self._dialog_open = True
        
        def on_close():
            self._dialog_open = False
            dialog.destroy()
        
        dialog = tk.Toplevel(self.root)
        dialog.title(f"Rename Lane {lane_index + 1}")
        dialog.geometry("400x150")
        try:
            dialog.configure(bg=getattr(self, "_c_panel_bg", "#2b2b2b"))
        except Exception:
            pass
        dialog.transient(self.root)
        dialog.grab_set()
        dialog.protocol("WM_DELETE_WINDOW", on_close)
        
        tk.Label(dialog, text=f"Enter new name for Lane {lane_index + 1}:", 
                 bg=getattr(self, "_c_panel_bg", "#2b2b2b"), 
                 fg=getattr(self, "_c_fg", "white"), 
                 font=("Arial", 10)).pack(pady=10)
        
        name_var = tk.StringVar(value=current_name)
        name_entry = tk.Entry(dialog, textvariable=name_var, 
                              bg=getattr(self, "_c_panel_dark", "#1e1e1e"), 
                              fg=getattr(self, "_c_fg", "white"), 
                              insertbackground="white",
                              width=40, font=("Arial", 10))
        name_entry.pack(pady=10)
        name_entry.select_range(0, tk.END)
        name_entry.focus()
        
        def save_name():
            new_name = name_var.get().strip()
            if new_name:
                # Save undo before mutating
                self._save_undo_state()
                self.lane_names[lane_index] = new_name
                try:
                    debug_log(f"RENAME LANE: idx={lane_index} new='{new_name}'")
                except Exception:
                    pass
                self.waveform_cached = False
                self._update_canvas_view()
                on_close()
            else:
                # Empty name - remove custom name (revert to default)
                if lane_index in self.lane_names:
                    del self.lane_names[lane_index]
                self.waveform_cached = False
                self._update_canvas_view()
                on_close()
        
        button_frame = tk.Frame(dialog, bg=getattr(self, '_c_button_frame_bg', '#f0f0f0'))
        button_frame.pack(pady=10)
        tk.Button(button_frame, text="Save", command=save_name, bg=getattr(self, '_c_button_bg', '#e0e0e0'), fg=getattr(self, '_c_button_fg', '#000000'), width=10).pack(side=tk.LEFT, padx=5)
        tk.Button(button_frame, text="Cancel", command=on_close, bg=getattr(self, '_c_button_bg', '#e0e0e0'), fg=getattr(self, '_c_button_fg', '#000000'), width=10).pack(side=tk.LEFT, padx=5)
        
        name_entry.bind("<Return>", lambda e: save_name())
        name_entry.bind("<Escape>", lambda e: on_close())

    def _add_marker(self):
        """Add a marker at current playhead position."""
        # Require audio or SMPTE to exist before adding markers
        if not self.audio_file and not getattr(self, 'smpte_markers', []):
            messagebox.showwarning(
                "Markers Disabled",
                "Please add an audio file or create a SMPTE item before adding timeline markers."
            )
            return
        
        # Set dialog flag to suppress hotkeys
        self._dialog_open = True
        
        def on_close():
            self._dialog_open = False
            dialog.destroy()
        
        dialog = tk.Toplevel(self.root)
        dialog.title("Add Marker")
        dialog.geometry("400x150")
        try:
            dialog.configure(bg=getattr(self, "_c_panel_bg", "#ffffff"))
        except Exception:
            pass
        dialog.transient(self.root)
        dialog.grab_set()
        dialog.protocol("WM_DELETE_WINDOW", on_close)
        
        label_var = tk.StringVar(value="Marker")
        label_entry = tk.Entry(dialog, textvariable=label_var, bg=getattr(self, "_c_panel_dark", "#e0e0e0"), fg=getattr(self, "_c_fg", "#000000"), width=40, font=("Arial", 10))
        label_entry.select_range(0, tk.END)
        label_entry.focus()
        
        def save_marker():
            label = label_var.get().strip()
            if label:
                self._save_undo_state()
                self.markers.append({"t": self.playhead_pos, "label": label})
                self.markers.sort(key=lambda m: m["t"])
                self.waveform_cached = False
                self._update_canvas_view()
                try:
                    if getattr(self, 'monitor_mode', 'monitor') == 'palette':
                        self._refresh_palette()
                except Exception:
                    pass
                on_close()
        
        button_frame = tk.Frame(dialog, bg=getattr(self, "_c_panel_bg", "#ffffff"))
        button_frame.pack(pady=10)
        tk.Button(button_frame, text="Add", command=save_marker, bg=getattr(self, "_c_panel_dark", "#e0e0e0"), fg=getattr(self, "_c_fg", "#000000"), width=10).pack(side=tk.LEFT, padx=5)
        tk.Button(button_frame, text="Cancel", command=on_close, bg=getattr(self, "_c_panel_dark", "#e0e0e0"), fg=getattr(self, "_c_fg", "#000000"), width=10).pack(side=tk.LEFT, padx=5)
        
        label_entry.bind("<Return>", lambda e: save_marker())
        label_entry.bind("<Escape>", lambda e: on_close())
    
    def _delete_marker(self):
        """Delete marker closest to playhead."""
        if not self.markers:
            messagebox.showwarning("Delete Marker", "No markers to delete")
            return
        
        # Find closest marker to playhead
        closest_marker = min(self.markers, key=lambda m: abs(m["t"] - self.playhead_pos))
        
        if abs(closest_marker["t"] - self.playhead_pos) > 5.0:
            messagebox.showwarning("Delete Marker", "No marker found near playhead position")
            return
        
        self._save_undo_state()
        self.markers.remove(closest_marker)
        self.waveform_cached = False
        self._update_canvas_view()
        dialog.title("Add Marker")
        dialog.geometry("400x150")
        dialog.configure(bg="gray20")
        dialog.transient(self.root)
        dialog.grab_set()
        
        label_var = tk.StringVar(value="Marker")
        label_entry = tk.Entry(dialog, textvariable=label_var, bg="gray40", fg="white", width=40, font=("Arial", 10))
        label_entry.select_range(0, tk.END)
        label_entry.focus()
        
        def save_marker():
            label = label_var.get().strip()
            if label:
                self._save_undo_state()
                self.markers.append({"t": self.playhead_pos, "label": label})
                self.markers.sort(key=lambda m: m["t"])
                self.waveform_cached = False
                self._update_canvas_view()
                dialog.destroy()
        
        button_frame = tk.Frame(dialog, bg="gray20")
        button_frame.pack(pady=10)
        tk.Button(button_frame, text="Add", command=save_marker, bg="gray40", fg="white", width=10).pack(side=tk.LEFT, padx=5)
        tk.Button(button_frame, text="Cancel", command=dialog.destroy, bg="gray40", fg="white", width=10).pack(side=tk.LEFT, padx=5)
        
        label_entry.bind("<Return>", lambda e: save_marker())
        label_entry.bind("<Escape>", lambda e: dialog.destroy())
    
    def _delete_marker(self):
        """Delete marker closest to playhead."""
        if not self.markers:
            messagebox.showwarning("Delete Marker", "No markers to delete")
            return
        
        # Find closest marker to playhead
        closest_marker = min(self.markers, key=lambda m: abs(m["t"] - self.playhead_pos))
        
        if abs(closest_marker["t"] - self.playhead_pos) > 5.0:
            messagebox.showwarning("Delete Marker", "No marker found near playhead position")
            return
        
        self._save_undo_state()
        self.markers.remove(closest_marker)
        self.waveform_cached = False
        self._update_canvas_view()
    
    def _set_loop_in(self):
        """Set loop in point at current playhead position."""
        self.loop_start = self.playhead_pos
        if self.loop_end <= self.loop_start:
            self.loop_end = self.loop_start + 5.0  # Default 5 second region
        self.loop_enabled = True
        self.waveform_cached = False
        self._update_canvas_view()
    
    def _set_loop_out(self):
        """Set loop out point at current playhead position."""
        self.loop_end = self.playhead_pos
        if self.loop_end <= self.loop_start:
            self.loop_start = max(0, self.loop_end - 5.0)  # Default 5 second region
        self.loop_enabled = True
        self.waveform_cached = False
        self._update_canvas_view()
    
    def _toggle_loop(self):
        """Toggle loop playback on/off."""
        self.loop_enabled = not self.loop_enabled
        self.waveform_cached = False
        self._update_canvas_view()
    
    def _clear_loop(self):
        """Clear loop region."""
        self.loop_enabled = False
        self.loop_start = 0.0
        self.loop_end = 0.0
        self.waveform_cached = False
        self._update_canvas_view()
    
    def _add_midi_marker(self):
        """Add a MIDI marker at current playhead position."""
        # Require audio or SMPTE context before allowing MIDI markers
        if not self.audio_file and not getattr(self, 'smpte_markers', []):
            messagebox.showwarning(
                "MIDI Marker Disabled",
                "Please add an audio file or create a SMPTE item before adding MIDI markers."
            )
            return
        
        # Set dialog flag BEFORE creating dialog
        self._dialog_open = True
        
        dialog = tk.Toplevel(self.root)
        dialog.title("Add MIDI Marker")
        dialog.geometry("500x300")
        try:
            dialog.configure(bg=getattr(self, "_c_panel_bg", "#ffffff"))
        except Exception:
            pass
        dialog.transient(self.root)
        dialog.grab_set()
        
        # Set dialog flag to suppress hotkeys
        self._dialog_open = True
        
        def on_close():
            self._dialog_open = False
            dialog.destroy()
        
        dialog.protocol("WM_DELETE_WINDOW", on_close)
        
        tk.Label(dialog, text=f"Add MIDI marker at {self._format_time(self.playhead_pos)}:", 
            bg=getattr(self, "_c_panel_bg", "#ffffff"), fg=getattr(self, "_c_fg", "#000000"), font=("Arial", 10, "bold")).pack(pady=10)
        
        # Create form frame
        form_frame = tk.Frame(dialog, bg=getattr(self, "_c_panel_bg", "#ffffff"))
        form_frame.pack(pady=10, padx=20, fill=tk.BOTH)
        
        # Note
        # Name (preset selection)
        tk.Label(form_frame, text="Name:", bg=getattr(self, "_c_panel_bg", "#ffffff"), fg=getattr(self, "_c_fg", "#000000")).grid(row=0, column=0, sticky="w", pady=5)
        name_var = tk.StringVar(value="MIDI")
        try:
            from tkinter import ttk as _ttk
            name_combo = _ttk.Combobox(form_frame, textvariable=name_var, values=sorted(list(getattr(self, 'midi_presets', {}).keys())), width=22)
            name_combo.grid(row=0, column=1, pady=5, padx=10)
            try:
                name_combo.focus_set()
                name_combo.selection_range(0, tk.END)
            except Exception:
                pass
            try:
                name_combo.focus_set()
                name_combo.selection_range(0, tk.END)
            except Exception:
                pass
            def _on_name_change(*_):
                nm = name_var.get()
                preset = getattr(self, 'midi_presets', {}).get(nm)
                if isinstance(preset, dict):
                    try:
                        note_var.set(int(preset.get('note', 60)))
                        velocity_var.set(int(preset.get('velocity', 100)))
                        channel_var.set(int(preset.get('channel', 1)))
                        duration_var.set(float(preset.get('duration', 0.1)))
                        label_var.set(str(preset.get('label', '')))
                    except Exception:
                        pass
            name_var.trace_add('write', _on_name_change)
        except Exception:
            name_entry = tk.Entry(form_frame, textvariable=name_var, bg=getattr(self, "_c_panel_dark", "#e0e0e0"), fg=getattr(self, "_c_fg", "#000000"), width=25)
            name_entry.grid(row=0, column=1, pady=5, padx=10)
            try:
                name_entry.focus_set()
                name_entry.selection_range(0, tk.END)
            except Exception:
                pass

        tk.Label(form_frame, text="MIDI Note (0-127):", bg=getattr(self, "_c_panel_bg", "#ffffff"), fg=getattr(self, "_c_fg", "#000000")).grid(row=1, column=0, sticky="w", pady=5)
        note_var = tk.IntVar(value=60)  # Middle C
        note_spin = tk.Spinbox(form_frame, from_=0, to=127, textvariable=note_var, bg=getattr(self, "_c_panel_dark", "#e0e0e0"), fg=getattr(self, "_c_fg", "#000000"), width=15)
        note_spin.grid(row=1, column=1, pady=5, padx=10)
        
        # Velocity
        tk.Label(form_frame, text="Velocity (0-127):", bg=getattr(self, "_c_panel_bg", "#ffffff"), fg=getattr(self, "_c_fg", "#000000")).grid(row=2, column=0, sticky="w", pady=5)
        velocity_var = tk.IntVar(value=100)
        velocity_spin = tk.Spinbox(form_frame, from_=0, to=127, textvariable=velocity_var, bg=getattr(self, "_c_panel_dark", "#e0e0e0"), fg=getattr(self, "_c_fg", "#000000"), width=15)
        velocity_spin.grid(row=2, column=1, pady=5, padx=10)
        
        # Channel
        tk.Label(form_frame, text="MIDI Channel (1-16):", bg=getattr(self, "_c_panel_bg", "#ffffff"), fg=getattr(self, "_c_fg", "#000000")).grid(row=3, column=0, sticky="w", pady=5)
        channel_var = tk.IntVar(value=1)
        channel_spin = tk.Spinbox(form_frame, from_=1, to=16, textvariable=channel_var, bg=getattr(self, "_c_panel_dark", "#e0e0e0"), fg=getattr(self, "_c_fg", "#000000"), width=15)
        channel_spin.grid(row=3, column=1, pady=5, padx=10)
        
        # Duration
        tk.Label(form_frame, text="Duration (seconds):", bg=getattr(self, "_c_panel_bg", "#ffffff"), fg=getattr(self, "_c_fg", "#000000")).grid(row=4, column=0, sticky="w", pady=5)
        duration_var = tk.DoubleVar(value=0.1)
        duration_spin = tk.Spinbox(form_frame, from_=0.01, to=10.0, increment=0.1, textvariable=duration_var, 
                       bg=getattr(self, "_c_panel_dark", "#e0e0e0"), fg=getattr(self, "_c_fg", "#000000"), width=15)
        duration_spin.grid(row=4, column=1, pady=5, padx=10)
        
        # Label (optional)
        tk.Label(form_frame, text="Label (optional):", bg=getattr(self, "_c_panel_bg", "#ffffff"), fg=getattr(self, "_c_fg", "#000000")).grid(row=5, column=0, sticky="w", pady=5)
        label_var = tk.StringVar(value="")
        label_entry = tk.Entry(form_frame, textvariable=label_var, bg=getattr(self, "_c_panel_dark", "#e0e0e0"), fg=getattr(self, "_c_fg", "#000000"), width=25)
        label_entry.grid(row=5, column=1, pady=5, padx=10)
        
        # Learn MIDI button: detect incoming MIDI and set fields
        def learn_midi():
            try:
                if not HAS_WINDOWS_MIDI:
                    messagebox.showinfo("MIDI Learn", "Windows MIDI not available on this system.")
                    return
                # Enumerate Windows MIDI input devices using winmm
                winmm = ctypes.windll.winmm
                num_devs = winmm.midiInGetNumDevs()
                devices = []
                class MIDIINCAPS(ctypes.Structure):
                    _fields_ = [
                        ("wMid", ctypes.wintypes.WORD),
                        ("wPid", ctypes.wintypes.WORD),
                        ("vDriverVersion", ctypes.wintypes.DWORD),
                        ("szPname", ctypes.c_wchar * 32),
                        ("dwSupport", ctypes.wintypes.DWORD),
                    ]
                for i in range(num_devs):
                    caps = MIDIINCAPS()
                    res = winmm.midiInGetDevCapsW(i, ctypes.byref(caps), ctypes.sizeof(caps))
                    if res == 0:
                        devices.append(f"[{i}] {caps.szPname}")
                if not devices:
                    messagebox.showinfo("MIDI Learn", "No Windows MIDI input devices found.")
                    return

                # Selection dialog
                sel = tk.Toplevel(dialog)
                sel.title("Select Windows MIDI Input")
                sel.geometry("420x260")
                try:
                    sel.configure(bg=getattr(self, "_c_panel_bg", "#ffffff"))
                except Exception:
                    pass
                tk.Label(sel, text="Select an input device to learn from:", bg=getattr(self, "_c_panel_bg", "#ffffff"), fg=getattr(self, "_c_fg", "#000000")).pack(pady=8)
                in_var = tk.StringVar(value=devices[0])
                list_frame = tk.Frame(sel, bg=getattr(self, "_c_panel_bg", "#ffffff"))
                list_frame.pack(fill=tk.BOTH, expand=True)
                for nm in devices:
                    ttk.Radiobutton(list_frame, text=nm, variable=in_var, value=nm).pack(anchor="w", pady=2)

                def start_learn_winmm():
                    try:
                        dev_label = in_var.get()
                        dev_id = int(dev_label.split("]")[0].strip("["))
                        sel.destroy()

                        # Define callback type with 64-bit safe pointer sizes:
                        # void CALLBACK(HMIDIIN, UINT, DWORD_PTR, DWORD_PTR, DWORD_PTR)
                        DWORD_PTR = ctypes.c_size_t
                        CALLBACK = ctypes.WINFUNCTYPE(None, ctypes.wintypes.HANDLE, ctypes.wintypes.UINT, DWORD_PTR, DWORD_PTR, DWORD_PTR)

                        learned = {"done": False}

                        def midi_in_callback(hMidiIn, wMsg, dwInstance, dwParam1, dwParam2):
                            MIM_DATA = 0x3C3
                            try:
                                debug_log(f"LEARN: callback wMsg=0x{wMsg:X} dwParam1=0x{dwParam1:X} dwParam2=0x{dwParam2:X}")
                            except Exception:
                                pass
                            if wMsg == MIM_DATA and not learned["done"]:
                                msg = dwParam1
                                status = msg & 0xFF
                                note = (msg >> 8) & 0xFF
                                velocity = (msg >> 16) & 0xFF
                                status_type = status & 0xF0
                                channel = (status & 0x0F) + 1
                                debug_log(f"LEARN: parsed status=0x{status:02X} type=0x{status_type:02X} note={note} vel={velocity} ch={channel}")
                                # Append to live log in UI
                                def add_log():
                                    try:
                                        log_list.insert(tk.END, f"status=0x{status:02X} type=0x{status_type:02X} note={note} vel={velocity} ch={channel}")
                                        log_list.see(tk.END)
                                    except Exception:
                                        pass
                                self.root.after(0, add_log)
                                if status_type == 0x90 and velocity > 0:
                                    # Update UI on main thread
                                    def apply_values():
                                        note_var.set(int(note))
                                        velocity_var.set(int(velocity))
                                        channel_var.set(int(channel))
                                        self._show_status(f"Learned note {note} ch {channel}")
                                    self.root.after(0, apply_values)
                                    learned["done"] = True
                                else:
                                    # If first message is not note_on, still surface it to user
                                    def show_info():
                                        self._show_status(f"Received MIDI status=0x{status:02X} note={note} vel={velocity}")
                                    self.root.after(0, show_info)

                        cb = CALLBACK(midi_in_callback)
                        # Keep reference to prevent GC while device is open
                        self._midi_in_cb = cb

                        # Show non-blocking listening status dialog with cancel
                        listen = tk.Toplevel(dialog)
                        listen.title("Listening for MIDI…")
                        listen.geometry("320x180")
                        try:
                            listen.configure(bg=getattr(self, "_c_panel_bg", "#ffffff"))
                        except Exception:
                            pass
                        tk.Label(listen, text="Play a note on your MIDI device",
                                 bg=getattr(self, "_c_panel_bg", "#ffffff"), fg=getattr(self, "_c_fg", "#000000")).pack(pady=10)
                        # Live log of captured messages
                        log_frame = tk.Frame(listen, bg=getattr(self, "_c_panel_bg", "#ffffff"))
                        log_frame.pack(fill=tk.BOTH, expand=True, padx=8)
                        log_list = tk.Listbox(log_frame, height=4, bg=getattr(self, "_c_panel_dark", "#e0e0e0"), fg=getattr(self, "_c_fg", "#000000"))
                        log_list.pack(fill=tk.BOTH, expand=True)
                        cancel_flag = {"stop": False}
                        def cancel_listen():
                            cancel_flag["stop"] = True
                            listen.destroy()
                        ttk.Button(listen, text="Cancel", command=cancel_listen).pack(pady=6)

                        hIn = ctypes.c_void_p()
                        res_open = winmm.midiInOpen(ctypes.byref(hIn), dev_id, cb, 0, 0x00030000)
                        if res_open != 0:
                            listen.destroy()
                            messagebox.showerror("MIDI Learn Failed", f"Failed to open device {dev_id}, code={res_open}")
                            return
                        debug_log(f"LEARN: opened device id={dev_id}, code={res_open}, handle={hIn}")
                        rc_start = winmm.midiInStart(hIn)
                        debug_log(f"LEARN: midiInStart rc={rc_start}")
                        # Store handle to keep it alive during learn
                        self._midi_in_handle = hIn

                        def worker():
                            try:
                                deadline = time.time() + 10.0
                                while time.time() < deadline and not learned["done"] and not cancel_flag["stop"]:
                                    time.sleep(0.02)
                            finally:
                                try:
                                    rc_stop = winmm.midiInStop(hIn)
                                    rc_reset = winmm.midiInReset(hIn)
                                    rc_close = winmm.midiInClose(hIn)
                                    debug_log(f"LEARN: midiInStop rc={rc_stop}, reset rc={rc_reset}, close rc={rc_close}")
                                except Exception:
                                    pass
                                # Clear stored references
                                try:
                                    self._midi_in_handle = None
                                    self._midi_in_cb = None
                                except Exception:
                                    pass
                                # Close the listening dialog if still open
                                try:
                                    self.root.after(0, listen.destroy)
                                except Exception:
                                    pass
                                if not learned["done"] and not cancel_flag["stop"]:
                                    self.root.after(0, lambda: messagebox.showinfo("MIDI Learn", "No note detected within 10 seconds."))

                        threading.Thread(target=worker, daemon=True).start()
                    except Exception as e:
                        messagebox.showerror("MIDI Learn Failed", str(e))

                ttk.Button(sel, text="Start Learn", command=start_learn_winmm).pack(pady=10)
                ttk.Button(sel, text="Cancel", command=sel.destroy).pack()
            except Exception as e:
                messagebox.showerror("MIDI Learn Error", str(e))

        def save_midi_marker():
            try:
                note = note_var.get()
                velocity = velocity_var.get()
                channel = channel_var.get()
                duration = duration_var.get()
                label = label_var.get().strip()
                # Save/update preset
                try:
                    nm = name_var.get().strip() or "MIDI"
                    if not hasattr(self, 'midi_presets'):
                        self.midi_presets = {}
                    self.midi_presets[nm] = {"note": int(note), "velocity": int(velocity), "channel": int(channel), "duration": float(duration), "label": label}
                except Exception:
                    pass
                
                self._save_undo_state()
                midi_marker = {
                    "t": self.playhead_pos,
                    "name": name_var.get().strip() or "MIDI",
                    "note": note,
                    "velocity": velocity,
                    "channel": channel,
                    "duration": duration,
                    "label": label
                }
                self.midi_markers.append(midi_marker)
                self.midi_markers.sort(key=lambda m: m["t"])
                self.waveform_cached = False
                self._update_canvas_view()
                try:
                    if getattr(self, 'monitor_mode', 'monitor') == 'palette':
                        self._refresh_palette()
                except Exception:
                    pass
                on_close()
            except Exception as e:
                messagebox.showerror("Error", f"Invalid MIDI parameters: {e}")
        
        button_frame = tk.Frame(dialog, bg=getattr(self, "_c_panel_bg", "#ffffff"))
        button_frame.pack(pady=10)
        def test_current_midi():
            try:
                if not self.midi_output_port:
                    messagebox.showwarning("MIDI", "Select a MIDI output device in Settings first")
                    return
                n = int(note_var.get())
                v = int(velocity_var.get())
                ch = int(channel_var.get())
                dur = float(duration_var.get())
                # Save/update preset on test
                try:
                    nm = name_var.get().strip() or "MIDI"
                    if not hasattr(self, 'midi_presets'):
                        self.midi_presets = {}
                    self.midi_presets[nm] = {"note": int(n), "velocity": int(v), "channel": int(ch), "duration": float(dur), "label": label_var.get().strip()}
                except Exception:
                    pass
                # Route through standard sender (uses Windows backend here)
                self._send_midi_note(n, v, ch, max(0.01, dur))
                try:
                    self._show_status(f"Tested MIDI note {n} ch {ch}")
                except Exception:
                    pass
            except Exception as e:
                messagebox.showerror("MIDI Test Failed", str(e))

        tk.Button(button_frame, text="Add", command=save_midi_marker, bg=getattr(self, "_c_panel_dark", "#e0e0e0"), fg=getattr(self, "_c_fg", "#000000"), width=10, takefocus=0).pack(side=tk.LEFT, padx=5)
        tk.Button(button_frame, text="Test MIDI", command=test_current_midi, bg=getattr(self, "_c_panel_dark", "#e0e0e0"), fg=getattr(self, "_c_fg", "#000000"), width=10, takefocus=0).pack(side=tk.LEFT, padx=5)
        tk.Button(button_frame, text="Learn MIDI", command=learn_midi, bg=getattr(self, "_c_panel_dark", "#e0e0e0"), fg=getattr(self, "_c_fg", "#000000"), width=12, takefocus=0).pack(side=tk.LEFT, padx=5)
        tk.Button(button_frame, text="Cancel", command=on_close, bg=getattr(self, "_c_panel_dark", "#e0e0e0"), fg=getattr(self, "_c_fg", "#000000"), width=10, takefocus=0).pack(side=tk.LEFT, padx=5)
        try:
            dialog.bind("<Return>", lambda e: save_midi_marker())
            dialog.bind("<Escape>", lambda e: on_close())
        except Exception:
            pass

    def _add_smpte_marker(self):
        """Add a timecode lane (SMPTE or MTC) at the current playhead time."""
        try:
            # Disallow timecode when an audio track is present
            try:
                if self.audio_file or (getattr(self, 'audio_duration', 0.0) and self.audio_duration > 0):
                    messagebox.showwarning(
                        "Timecode Not Allowed",
                        "Timecode and Audio are mutually exclusive.\n\n"
                        "Remove the audio track to use Timecode as transport, or keep audio and do not add a Timecode lane."
                    )
                    return
            except Exception:
                pass
            
            # Show lane configuration dialog
            dialog = tk.Toplevel(self.root)
            dialog.title("Add Timecode Lane")
            dialog.geometry("450x550")
            dialog.transient(self.root)
            dialog.grab_set()
            
            # Lane name
            tk.Label(dialog, text="Lane Name:").pack(pady=(10,2))
            name_var = tk.StringVar(value="Timecode")
            tk.Entry(dialog, textvariable=name_var, width=30).pack()
            
            # Start time
            tk.Label(dialog, text="Start Time (seconds):").pack(pady=(10,2))
            default_t = 0.0 if (not self.audio_file and not self.timeline_data) else float(self.playhead_pos)
            time_var = tk.DoubleVar(value=default_t)
            tk.Entry(dialog, textvariable=time_var, width=30).pack()
            
            # Duration
            tk.Label(dialog, text="Duration (seconds):").pack(pady=(10,2))
            duration_var = tk.DoubleVar(value=30.0)
            tk.Entry(dialog, textvariable=duration_var, width=30).pack()
            
            # Source selection
            tk.Label(dialog, text="Timecode Source:").pack(pady=(10,2))
            source_var = tk.StringVar(value="smpte")
            source_frame = tk.Frame(dialog)
            source_frame.pack()
            tk.Radiobutton(source_frame, text="SMPTE (Audio/LTC)", variable=source_var, value="smpte").pack(side=tk.LEFT, padx=10)
            tk.Radiobutton(source_frame, text="MTC (MIDI Timecode)", variable=source_var, value="mtc").pack(side=tk.LEFT, padx=10)
            
            # Device selection (dynamic based on source) - this is the INPUT device
            device_label = tk.Label(dialog, text="Input Device:")
            device_label.pack(pady=(10,2))
            device_var = tk.StringVar(value="Auto")
            device_dropdown = ttk.Combobox(dialog, textvariable=device_var, state="readonly", width=40)
            device_dropdown.pack()
            
            # Frame rate
            tk.Label(dialog, text="Frame Rate:").pack(pady=(10,2))
            frame_rate_var = tk.StringVar(value="30")
            frame_rate_frame = tk.Frame(dialog)
            frame_rate_frame.pack()
            for rate in ["24", "25", "30", "29.97"]:
                tk.Radiobutton(frame_rate_frame, text=rate, variable=frame_rate_var, value=rate).pack(side=tk.LEFT, padx=5)
            
            # Use SMPTE rate checkbox
            use_smpte_rate_var = tk.BooleanVar(value=False)
            tk.Checkbutton(dialog, text="Use SMPTE audio rate if available", variable=use_smpte_rate_var).pack(pady=5)
            
            # Master lane checkbox
            is_master_var = tk.BooleanVar(value=(len(self.smpte_markers) == 0))  # First lane is master by default
            tk.Checkbutton(dialog, text="Master lane (drives playhead position)", variable=is_master_var).pack(pady=5)
            
            # Function to update device list based on source
            def update_device_list():
                source = source_var.get()
                if source == "smpte":
                    # SMPTE audio devices
                    try:
                        import sounddevice as sd
                        devices = sd.query_devices()
                        input_devices = ["Auto"] + [f"{i}: {d['name']}" for i, d in enumerate(devices) if d['max_input_channels'] > 0]
                        device_dropdown['values'] = input_devices
                        device_var.set(self.settings.get("smpte_input_device", "Auto"))
                    except:
                        device_dropdown['values'] = ["Auto"]
                        device_var.set("Auto")
                elif source == "mtc":
                    # MTC MIDI INPUT devices (use [N] format for consistency)
                    devices = ["Auto"]
                    if HAS_WINDOWS_MIDI:
                        try:
                            # Use the existing helper that returns INPUT devices in [N] format
                            mtc_in_devices = self._get_windows_midi_input_devices()
                            devices.extend(mtc_in_devices)
                        except:
                            pass
                    # Try mido as fallback
                    if len(devices) == 1 and HAS_MIDI_MIDO:
                        try:
                            import mido
                            devices.extend([f"[{i}] {name}" for i, name in enumerate(mido.get_input_names())])
                        except:
                            pass
                    device_dropdown['values'] = devices
                    # Load device from preferences (MTC input device)
                    saved_device = self.settings.get("mtc_input_device", "Auto")
                    if saved_device in devices:
                        device_var.set(saved_device)
                    else:
                        device_var.set("Auto")
            
            # Bind source change to update devices
            source_var.trace_add('write', lambda *args: update_device_list())
            update_device_list()  # Initial population
            
            # Save button
            def save_lane():
                try:
                    # Create lane dict with extended structure
                    m = {
                        "t": float(time_var.get()),
                        "name": str(name_var.get()),
                        "duration": float(duration_var.get()),
                        "source": str(source_var.get()),
                        "device": str(device_var.get()),
                        "frame_rate": float(frame_rate_var.get()),
                        "use_smpte_rate": bool(use_smpte_rate_var.get()),
                        "is_master": bool(is_master_var.get())
                    }
                    
                    self._save_undo_state()
                    
                    # If this is master, clear other master flags
                    if m["is_master"]:
                        for lane in self.smpte_markers:
                            lane["is_master"] = False
                        self.timecode_master_lane = len(self.smpte_markers)
                    
                    self.smpte_markers.append(m)
                    self.smpte_markers.sort(key=lambda x: x.get("t", 0.0))
                    
                    # Enable SMPTE/timecode in settings
                    try:
                        self.smpte_enabled = True
                        self.settings["smpte_enabled"] = True
                        self._save_settings()
                    except Exception:
                        pass
                    
                    # Start the appropriate listener for this lane
                    try:
                        self._start_timecode_lane_listener(len(self.smpte_markers) - 1)
                    except Exception as e:
                        print(f"Failed to start lane listener: {e}")
                    
                    self.waveform_cached = False
                    self._update_canvas_view()
                    
                    # Auto-scroll to bring new marker into view
                    try:
                        marker_x = m.get("t", 0.0) * (self.zoom_level if self.zoom_level else 1.0)
                        canvas_width = self.canvas.winfo_width()
                        lane_end = m.get("t", 0.0) + float(m.get("duration", 0.0))
                        if getattr(self, 'audio_file', None) and float(getattr(self, 'audio_duration', 0.0)) > 0.0:
                            max_time_total = float(self.audio_duration)
                            pad = 0
                        else:
                            max_time_total = max(
                                self.audio_duration if self.audio_data else 0,
                                max((evt.get("t", 0) for evt in self.timeline_data), default=0) if self.timeline_data else 0,
                                lane_end
                            )
                            pad = 100
                        total_width = int(max_time_total * (self.zoom_level if self.zoom_level else 1.0)) + pad
                        if m.get("t", 0.0) <= 0.0:
                            self.canvas.xview_moveto(0)
                        elif total_width > canvas_width:
                            target_scroll = max(0, min(1.0, (marker_x - canvas_width / 3) / (total_width - canvas_width)))
                            self.canvas.xview_moveto(target_scroll)
                    except Exception:
                        pass
                    
                    dialog.destroy()
                except Exception as e:
                    messagebox.showerror("Error", f"Failed to add lane: {e}")
            
            tk.Button(dialog, text="Save", command=save_lane, width=15).pack(pady=10)
            tk.Button(dialog, text="Cancel", command=dialog.destroy, width=15).pack(pady=5)
            
        except Exception as e:
            try:
                messagebox.showerror("Timecode", f"Failed to add lane: {e}")
            except Exception:
                pass

    def _edit_smpte_marker(self, idx):
        """Edit a timecode lane by index (from click)."""
        if not (0 <= idx < len(self.smpte_markers)):
            return
        sm = self.smpte_markers[idx]
        
        # Set dialog flag to suppress hotkeys
        self._dialog_open = True
        
        def on_close():
            self._dialog_open = False
            dialog.destroy()
        
        dialog = tk.Toplevel(self.root)
        dialog.title("Edit Timecode Lane")
        dialog.geometry("450x600")
        dialog.transient(self.root)
        dialog.grab_set()
        dialog.protocol("WM_DELETE_WINDOW", on_close)
        
        tk.Label(dialog, text=f"Edit Lane at {self._format_time(sm.get('t',0.0))}").pack(pady=10)
        
        # Lane name
        tk.Label(dialog, text="Lane Name:").pack(pady=(10,2))
        name_var = tk.StringVar(value=str(sm.get("name", "Timecode")))
        tk.Entry(dialog, textvariable=name_var, width=30).pack()
        
        # Duration
        tk.Label(dialog, text="Duration (seconds):").pack(pady=(10,2))
        dur_var = tk.DoubleVar(value=float(sm.get("duration", 30.0)))
        tk.Entry(dialog, textvariable=dur_var, width=30).pack()
        
        # Source selection
        tk.Label(dialog, text="Timecode Source:").pack(pady=(10,2))
        source_var = tk.StringVar(value=sm.get("source", "smpte"))
        source_frame = tk.Frame(dialog)
        source_frame.pack()
        tk.Radiobutton(source_frame, text="SMPTE (Audio/LTC)", variable=source_var, value="smpte").pack(side=tk.LEFT, padx=10)
        tk.Radiobutton(source_frame, text="MTC (MIDI Timecode)", variable=source_var, value="mtc").pack(side=tk.LEFT, padx=10)
        
        # Device selection (dynamic based on source) - this is the INPUT device
        device_label = tk.Label(dialog, text="Input Device:")
        device_label.pack(pady=(10,2))
        device_var = tk.StringVar(value=sm.get("device", "Auto"))
        device_dropdown = ttk.Combobox(dialog, textvariable=device_var, state="readonly", width=40)
        device_dropdown.pack()
        
        # Frame rate
        tk.Label(dialog, text="Frame Rate:").pack(pady=(10,2))
        frame_rate_var = tk.StringVar(value=str(sm.get("frame_rate", 30)))
        frame_rate_frame = tk.Frame(dialog)
        frame_rate_frame.pack()
        for rate in ["24", "25", "30", "29.97"]:
            tk.Radiobutton(frame_rate_frame, text=rate, variable=frame_rate_var, value=rate).pack(side=tk.LEFT, padx=5)
        
        # Use SMPTE rate checkbox
        use_smpte_rate_var = tk.BooleanVar(value=sm.get("use_smpte_rate", False))
        tk.Checkbutton(dialog, text="Use SMPTE audio rate if available", variable=use_smpte_rate_var).pack(pady=5)
        
        # Master lane checkbox
        is_master_var = tk.BooleanVar(value=sm.get("is_master", False))
        tk.Checkbutton(dialog, text="Master lane (drives playhead position)", variable=is_master_var).pack(pady=5)
        
        # Function to update device list based on source
        def update_device_list():
            source = source_var.get()
            if source == "smpte":
                # SMPTE audio devices
                try:
                    import sounddevice as sd
                    devices = sd.query_devices()
                    input_devices = ["Auto"] + [f"{i}: {d['name']}" for i, d in enumerate(devices) if d['max_input_channels'] > 0]
                    device_dropdown['values'] = input_devices
                except:
                    device_dropdown['values'] = ["Auto"]
            elif source == "mtc":
                # MTC MIDI INPUT devices (use [N] format for consistency)
                devices = ["Auto"]
                if HAS_WINDOWS_MIDI:
                    try:
                        # Use the existing helper that returns INPUT devices in [N] format
                        mtc_in_devices = self._get_windows_midi_input_devices()
                        devices.extend(mtc_in_devices)
                    except:
                        pass
                # Try mido as fallback
                if len(devices) == 1 and HAS_MIDI_MIDO:
                    try:
                        import mido
                        devices.extend([f"[{i}] {name}" for i, name in enumerate(mido.get_input_names())])
                    except:
                        pass
                device_dropdown['values'] = devices
        
        # Bind source change to update devices
        source_var.trace_add('write', lambda *args: update_device_list())
        update_device_list()  # Initial population
        
        # Save button
        def save_changes():
            try:
                self._save_undo_state()
                
                # Stop existing listener for this lane
                try:
                    self._stop_timecode_lane_listener(idx)
                except:
                    pass
                
                # Update lane dict
                sm["name"] = name_var.get().strip() or "Timecode"
                sm["duration"] = float(dur_var.get())
                new_source = str(source_var.get())
                sm["source"] = new_source
                sm["device"] = str(device_var.get())
                sm["frame_rate"] = float(frame_rate_var.get())
                sm["use_smpte_rate"] = bool(use_smpte_rate_var.get())
                sm["is_master"] = bool(is_master_var.get())
                
                # Update global preferences to match lane source
                try:
                    self.timecode_source = new_source
                    self.settings["timecode_source"] = new_source
                    if new_source == "smpte":
                        self.smpte_enabled = True
                        self.mtc_input_enabled = False
                        self.settings["smpte_enabled"] = True
                        self.settings["mtc_input_enabled"] = False
                        debug_log("Lane changed to SMPTE - enabled SMPTE, disabled MTC in preferences")
                    elif new_source == "mtc":
                        self.mtc_input_enabled = True
                        self.smpte_enabled = False
                        self.settings["mtc_input_enabled"] = True
                        self.settings["smpte_enabled"] = False
                        # Stop global SMPTE listener when switching to MTC
                        try:
                            self._stop_smpte_listener()
                        except Exception:
                            pass
                        debug_log("Lane changed to MTC - enabled MTC, disabled SMPTE in preferences")
                    self._save_settings()
                except Exception as e:
                    debug_log(f"Failed to update preferences from lane: {e}")
                
                # If this is master, clear other master flags
                if sm["is_master"]:
                    for i, lane in enumerate(self.smpte_markers):
                        if i != idx:
                            lane["is_master"] = False
                    self.timecode_master_lane = idx
                elif self.timecode_master_lane == idx:
                    self.timecode_master_lane = None
                
                # Start new listener for this lane
                try:
                    self._start_timecode_lane_listener(idx)
                except Exception as e:
                    print(f"Failed to restart lane listener: {e}")
                
                # Update overall max time to reflect timecode acting like audio
                try:
                    if not self.audio_data:
                        end_times = []
                        try:
                            end_times = [m.get('t',0.0) + float(m.get('duration',0.0)) for m in self.smpte_markers]
                        except Exception:
                            end_times = []
                        total_time = max(end_times) if end_times else 0.0
                        if self.playhead_pos > total_time:
                            self.playhead_pos = total_time
                except Exception:
                    pass
                
                self.waveform_cached = False
                self._update_canvas_view()
                
                try:
                    self._zoom_fit()
                except Exception:
                    pass
                
                on_close()
            except Exception as e:
                messagebox.showerror("Error", f"Invalid values: {e}")
        
        tk.Button(dialog, text="Save", command=save_changes, width=15).pack(pady=10)
        tk.Button(dialog, text="Cancel", command=on_close, width=15).pack(pady=5)

    def _delete_smpte_marker(self, idx):
        try:
            if 0 <= idx < len(self.smpte_markers):
                self._save_undo_state()
                
                # Stop listener for this lane
                try:
                    self._stop_timecode_lane_listener(idx)
                except:
                    pass
                
                # Remove the lane
                self.smpte_markers.pop(idx)
                self.selected_smpte_marker = None
                
                # Update master lane index if necessary
                if self.timecode_master_lane == idx:
                    self.timecode_master_lane = None
                elif self.timecode_master_lane is not None and self.timecode_master_lane > idx:
                    self.timecode_master_lane -= 1
                
                self.waveform_cached = False
                self._update_canvas_view()
                
                # If no timecode lanes remain, disable timecode
                try:
                    if not self.smpte_markers:
                        self.smpte_enabled = False
                        if isinstance(getattr(self, 'settings', None), dict):
                            self.settings["smpte_enabled"] = False
                            self._save_settings()
                        # Stop any remaining listeners
                        try:
                            self._stop_all_timecode_lane_listeners()
                        except Exception:
                            pass
                except Exception:
                    pass
        except Exception:
            pass
    
    def _edit_midi_marker(self, marker_idx=None):
        """Edit a MIDI marker by index or fallback to the closest marker near the playhead."""
        if not self.midi_markers:
            messagebox.showwarning("Edit MIDI Marker", "No MIDI markers to edit")
            return

        target_index = None
        # Prefer explicit index (from canvas selection)
        if marker_idx is not None and 0 <= marker_idx < len(self.midi_markers):
            target_index = int(marker_idx)
        else:
            # Fall back to playhead proximity (legacy path)
            closest_marker = min(self.midi_markers, key=lambda m: abs(m.get("t", 0.0) - self.playhead_pos))
            if abs(closest_marker.get("t", 0.0) - self.playhead_pos) > 5.0:
                messagebox.showwarning("Edit MIDI Marker", "No MIDI marker found near playhead position")
                return
            target_index = self.midi_markers.index(closest_marker)

        # Guard against race conditions if markers mutated while dialog open
        if target_index is None or not (0 <= target_index < len(self.midi_markers)):
            messagebox.showwarning("Edit MIDI Marker", "Unable to locate MIDI marker for editing")
            return

        try:
            self.selected_midi_marker = target_index
        except Exception:
            pass

        marker = self.midi_markers[target_index]

        # Set dialog flag to suppress hotkeys
        self._dialog_open = True
        
        def on_close():
            self._dialog_open = False
            dialog.destroy()

        # Create edit dialog
        dialog = tk.Toplevel(self.root)
        dialog.title("Edit MIDI Marker")
        dialog.geometry("500x300")
        dialog.configure(bg="gray20")
        dialog.transient(self.root)
        dialog.grab_set()
        dialog.protocol("WM_DELETE_WINDOW", on_close)
        
        tk.Label(dialog, text=f"Edit MIDI marker at {self._format_time(marker['t'])}:", 
                bg="gray20", fg="white", font=("Arial", 10, "bold")).pack(pady=10)
        
        # Create form frame
        form_frame = tk.Frame(dialog, bg="gray20")
        form_frame.pack(pady=10, padx=20, fill=tk.BOTH)
        
        # Name (preset selection)
        tk.Label(form_frame, text="Name:", bg="gray20", fg="white").grid(row=0, column=0, sticky="w", pady=5)
        name_var = tk.StringVar(value=str(marker.get("name", "MIDI")))
        try:
            from tkinter import ttk as _ttk
            name_combo = _ttk.Combobox(form_frame, textvariable=name_var, values=sorted(list(getattr(self, 'midi_presets', {}).keys())), width=22)
            name_combo.grid(row=0, column=1, pady=5, padx=10)
            def _on_name_change(*_):
                nm = name_var.get()
                preset = getattr(self, 'midi_presets', {}).get(nm)
                if isinstance(preset, dict):
                    try:
                        note_var.set(int(preset.get('note', note_var.get())))
                        velocity_var.set(int(preset.get('velocity', velocity_var.get())))
                        channel_var.set(int(preset.get('channel', channel_var.get())))
                        duration_var.set(float(preset.get('duration', duration_var.get())))
                        label_var.set(str(preset.get('label', '')))
                    except Exception:
                        pass
            name_var.trace_add('write', _on_name_change)
        except Exception:
            name_entry = tk.Entry(form_frame, textvariable=name_var, bg="gray40", fg="white", width=25)
            name_entry.grid(row=0, column=1, pady=5, padx=10)
            try:
                name_entry.focus_set()
                name_entry.selection_range(0, tk.END)
            except Exception:
                pass

        # Note
        tk.Label(form_frame, text="MIDI Note (0-127):", bg="gray20", fg="white").grid(row=1, column=0, sticky="w", pady=5)
        note_var = tk.IntVar(value=marker.get("note", 60))
        note_spin = tk.Spinbox(form_frame, from_=0, to=127, textvariable=note_var, bg="gray40", fg="white", width=15)
        note_spin.grid(row=1, column=1, pady=5, padx=10)
        
        # Velocity
        tk.Label(form_frame, text="Velocity (0-127):", bg="gray20", fg="white").grid(row=2, column=0, sticky="w", pady=5)
        velocity_var = tk.IntVar(value=marker.get("velocity", 100))
        velocity_spin = tk.Spinbox(form_frame, from_=0, to=127, textvariable=velocity_var, bg="gray40", fg="white", width=15)
        velocity_spin.grid(row=2, column=1, pady=5, padx=10)
        
        # Channel
        tk.Label(form_frame, text="MIDI Channel (1-16):", bg="gray20", fg="white").grid(row=3, column=0, sticky="w", pady=5)
        channel_var = tk.IntVar(value=marker.get("channel", 1))
        channel_spin = tk.Spinbox(form_frame, from_=1, to=16, textvariable=channel_var, bg="gray40", fg="white", width=15)
        channel_spin.grid(row=3, column=1, pady=5, padx=10)
        
        # Duration
        tk.Label(form_frame, text="Duration (seconds):", bg="gray20", fg="white").grid(row=4, column=0, sticky="w", pady=5)
        duration_var = tk.DoubleVar(value=marker.get("duration", 0.1))
        duration_spin = tk.Spinbox(form_frame, from_=0.01, to=10.0, increment=0.1, textvariable=duration_var, 
                                   bg="gray40", fg="white", width=15)
        duration_spin.grid(row=4, column=1, pady=5, padx=10)
        
        # Label
        tk.Label(form_frame, text="Label (optional):", bg="gray20", fg="white").grid(row=5, column=0, sticky="w", pady=5)
        label_var = tk.StringVar(value=marker.get("label", ""))
        label_entry = tk.Entry(form_frame, textvariable=label_var, bg="gray40", fg="white", width=25)
        label_entry.grid(row=5, column=1, pady=5, padx=10)
        
        # Learn MIDI button: detect incoming MIDI and set fields (same as Add dialog)
        def learn_midi():
            try:
                if not HAS_WINDOWS_MIDI:
                    messagebox.showinfo("MIDI Learn", "Windows MIDI not available on this system.")
                    return
                # Enumerate Windows MIDI input devices using winmm
                winmm = ctypes.windll.winmm
                num_devs = winmm.midiInGetNumDevs()
                devices = []
                class MIDIINCAPS(ctypes.Structure):
                    _fields_ = [
                        ("wMid", ctypes.wintypes.WORD),
                        ("wPid", ctypes.wintypes.WORD),
                        ("vDriverVersion", ctypes.wintypes.DWORD),
                        ("szPname", ctypes.c_wchar * 32),
                        ("dwSupport", ctypes.wintypes.DWORD),
                    ]
                for i in range(num_devs):
                    caps = MIDIINCAPS()
                    res = winmm.midiInGetDevCapsW(i, ctypes.byref(caps), ctypes.sizeof(caps))
                    if res == 0:
                        devices.append(f"[{i}] {caps.szPname}")
                if not devices:
                    messagebox.showinfo("MIDI Learn", "No Windows MIDI input devices found.")
                    return

                # Selection dialog
                sel = tk.Toplevel(dialog)
                sel.title("Select Windows MIDI Input")
                sel.geometry("420x260")
                sel.configure(bg="gray20")
                tk.Label(sel, text="Select an input device to learn from:", bg="gray20", fg="white").pack(pady=8)
                in_var = tk.StringVar(value=devices[0])
                list_frame = tk.Frame(sel, bg="gray20")
                list_frame.pack(fill=tk.BOTH, expand=True)
                for nm in devices:
                    ttk.Radiobutton(list_frame, text=nm, variable=in_var, value=nm).pack(anchor="w", pady=2)

                def start_learn_winmm():
                    try:
                        dev_label = in_var.get()
                        dev_id = int(dev_label.split("]")[0].strip("["))
                        sel.destroy()

                        # Define callback type with 64-bit safe pointer sizes
                        DWORD_PTR = ctypes.c_size_t
                        CALLBACK = ctypes.WINFUNCTYPE(None, ctypes.wintypes.HANDLE, ctypes.wintypes.UINT, DWORD_PTR, DWORD_PTR, DWORD_PTR)

                        learned = {"done": False}

                        def midi_in_callback(hMidiIn, wMsg, dwInstance, dwParam1, dwParam2):
                            MIM_DATA = 0x3C3
                            try:
                                debug_log(f"LEARN: callback wMsg=0x{wMsg:X} dwParam1=0x{dwParam1:X} dwParam2=0x{dwParam2:X}")
                            except Exception:
                                pass
                            if wMsg == MIM_DATA and not learned["done"]:
                                msg = dwParam1
                                status = msg & 0xFF
                                note = (msg >> 8) & 0xFF
                                velocity = (msg >> 16) & 0xFF
                                status_type = status & 0xF0
                                channel = (status & 0x0F) + 1
                                def add_log():
                                    try:
                                        log_list.insert(tk.END, f"status=0x{status:02X} type=0x{status_type:02X} note={note} vel={velocity} ch={channel}")
                                        log_list.see(tk.END)
                                    except Exception:
                                        pass
                                self.root.after(0, add_log)
                                if status_type == 0x90 and velocity > 0:
                                    def apply_values():
                                        note_var.set(int(note))
                                        velocity_var.set(int(velocity))
                                        channel_var.set(int(channel))
                                        self._show_status(f"Learned note {note} ch {channel}")
                                    self.root.after(0, apply_values)
                                    learned["done"] = True
                                else:
                                    def show_info():
                                        self._show_status(f"Received MIDI status=0x{status:02X} note={note} vel={velocity}")
                                    self.root.after(0, show_info)

                        cb = CALLBACK(midi_in_callback)
                        self._midi_in_cb = cb

                        listen = tk.Toplevel(dialog)
                        listen.title("Listening for MIDI…")
                        listen.geometry("320x180")
                        listen.configure(bg="gray20")
                        tk.Label(listen, text="Play a note on your MIDI device",
                                 bg="gray20", fg="white").pack(pady=10)
                        log_frame = tk.Frame(listen, bg="gray20")
                        log_frame.pack(fill=tk.BOTH, expand=True, padx=8)
                        log_list = tk.Listbox(log_frame, height=4)
                        log_list.pack(fill=tk.BOTH, expand=True)
                        cancel_flag = {"stop": False}
                        def cancel_listen():
                            cancel_flag["stop"] = True
                            listen.destroy()
                        ttk.Button(listen, text="Cancel", command=cancel_listen).pack(pady=6)

                        hIn = ctypes.c_void_p()
                        res_open = winmm.midiInOpen(ctypes.byref(hIn), dev_id, cb, 0, 0x00030000)
                        if res_open != 0:
                            listen.destroy()
                            messagebox.showerror("MIDI Learn Failed", f"Failed to open device {dev_id}, code={res_open}")
                            return
                        rc_start = winmm.midiInStart(hIn)
                        # Store handle to keep it alive during learn
                        self._midi_in_handle = hIn

                        def worker():
                            try:
                                deadline = time.time() + 10.0
                                while time.time() < deadline and not learned["done"] and not cancel_flag["stop"]:
                                    time.sleep(0.02)
                            finally:
                                try:
                                    winmm.midiInStop(hIn)
                                    winmm.midiInReset(hIn)
                                    winmm.midiInClose(hIn)
                                except Exception:
                                    pass
                                try:
                                    self._midi_in_handle = None
                                    self._midi_in_cb = None
                                except Exception:
                                    pass
                                try:
                                    self.root.after(0, listen.destroy)
                                except Exception:
                                    pass
                                if not learned["done"] and not cancel_flag["stop"]:
                                    self.root.after(0, lambda: messagebox.showinfo("MIDI Learn", "No note detected within 10 seconds."))

                        threading.Thread(target=worker, daemon=True).start()
                    except Exception as e:
                        messagebox.showerror("MIDI Learn Failed", str(e))

                ttk.Button(sel, text="Start Learn", command=start_learn_winmm).pack(pady=10)
                ttk.Button(sel, text="Cancel", command=sel.destroy).pack()
            except Exception as e:
                messagebox.showerror("MIDI Learn Error", str(e))

        def save_changes():
            try:
                self._save_undo_state()
                marker["name"] = name_var.get().strip() or "MIDI"
                marker["note"] = note_var.get()
                marker["velocity"] = velocity_var.get()
                marker["channel"] = channel_var.get()
                marker["duration"] = duration_var.get()
                marker["label"] = label_var.get().strip()
                # Save/update preset
                try:
                    nm = name_var.get().strip() or "MIDI"
                    if not hasattr(self, 'midi_presets'):
                        self.midi_presets = {}
                    self.midi_presets[nm] = {"note": int(marker["note"]), "velocity": int(marker["velocity"]), "channel": int(marker["channel"]), "duration": float(marker["duration"]), "label": marker["label"]}
                except Exception:
                    pass
                self.waveform_cached = False
                self._update_canvas_view()
                on_close()
            except Exception as e:
                messagebox.showerror("Error", f"Invalid MIDI parameters: {e}")
        
        button_frame = tk.Frame(dialog, bg="gray20")
        button_frame.pack(pady=10)
        def test_current_midi():
            try:
                if not self.midi_output_port:
                    messagebox.showwarning("MIDI", "Select a MIDI output device in Settings first")
                    return
                n = int(note_var.get())
                v = int(velocity_var.get())
                ch = int(channel_var.get())
                dur = float(duration_var.get())
                self._send_midi_note(n, v, ch, max(0.01, dur))
                try:
                    self._show_status(f"Tested MIDI note {n} ch {ch}")
                except Exception:
                    pass
            except Exception as e:
                messagebox.showerror("MIDI Test Failed", str(e))

        tk.Button(button_frame, text="Save", command=save_changes, bg="gray40", fg="white", width=10, takefocus=0).pack(side=tk.LEFT, padx=5)
        tk.Button(button_frame, text="Test MIDI", command=test_current_midi, bg="gray40", fg="white", width=10, takefocus=0).pack(side=tk.LEFT, padx=5)
        tk.Button(button_frame, text="Learn MIDI", command=learn_midi, bg="gray40", fg="white", width=12, takefocus=0).pack(side=tk.LEFT, padx=5)
        tk.Button(button_frame, text="Cancel", command=on_close, bg="gray40", fg="white", width=10, takefocus=0).pack(side=tk.LEFT, padx=5)
        try:
            dialog.bind("<Return>", lambda e: save_changes())
            dialog.bind("<Escape>", lambda e: on_close())
        except Exception:
            pass
            dialog.bind("<Return>", lambda e: save_changes())
        except Exception:
            pass

    def _add_osc_marker(self):
        """Add an OSC marker at the current playhead time."""
        # Require audio or SMPTE context before allowing OSC markers
        if not self.audio_file and not getattr(self, 'smpte_markers', []):
            messagebox.showwarning(
                "OSC Marker Disabled",
                "Please add an audio file or create a SMPTE item before adding OSC markers."
            )
            return
        
        # Set dialog flag BEFORE creating dialog
        self._dialog_open = True
        
        dialog = tk.Toplevel(self.root)
        dialog.title("Add OSC Marker")
        dialog.geometry("520x320")
        dialog.configure(bg="gray20")
        dialog.transient(self.root)
        dialog.grab_set()
        
        def on_close():
            self._dialog_open = False
            dialog.destroy()
        
        dialog.protocol("WM_DELETE_WINDOW", on_close)

        tk.Label(dialog, text=f"OSC marker at {self._format_time(self.playhead_pos)}:",
                 bg="gray20", fg="white", font=("Arial", 10, "bold")).pack(pady=10)

        form = tk.Frame(dialog, bg="gray20")
        form.pack(pady=10, padx=20, fill=tk.BOTH)

        # Name (dropdown of existing OSC marker names)
        tk.Label(form, text="Name:", bg="gray20", fg="white").grid(row=0, column=0, sticky="w", pady=5)
        name_var = tk.StringVar(value="OSC")
        try:
            from tkinter import ttk as _ttk
            existing_names = []
            try:
                existing_names = sorted({str(m.get("name", "OSC")) for m in getattr(self, 'osc_markers', []) if isinstance(m, dict)})
            except Exception:
                existing_names = []
            name_combo = _ttk.Combobox(form, textvariable=name_var, values=existing_names, width=28)
            name_combo.grid(row=0, column=1, pady=5, padx=10, sticky="w")
            try:
                name_combo.focus_set()
                name_combo.selection_range(0, tk.END)
            except Exception:
                pass
            try:
                name_combo.focus_set()
                name_combo.selection_range(0, tk.END)
            except Exception:
                pass
            def _populate_from_name(event=None):
                sel = name_var.get().strip()
                if not sel:
                    return
                # Prefer preset with same name if exists
                preset = None
                try:
                    presets = getattr(self, 'osc_presets', {})
                    if isinstance(presets, dict):
                        preset = presets.get(sel)
                except Exception:
                    preset = None
                data = None
                if not preset:
                    # fallback to last marker with this name
                    try:
                        matches = [m for m in getattr(self, 'osc_markers', []) if isinstance(m, dict) and str(m.get('name','')) == sel]
                        if matches:
                            data = matches[-1]
                    except Exception:
                        data = None
                # Apply values
                try:
                    src = preset or data
                    if src:
                        ip_var.set(str(src.get('ip', ip_var.get())))
                        try:
                            port_var.set(int(src.get('port', port_var.get())))
                        except Exception:
                            pass
                        addr_var.set(str(src.get('address', addr_var.get())))
                        # args to text
                        try:
                            a = src.get('args', [])
                            args_var.set(", ".join(str(x) for x in a))
                        except Exception:
                            pass
                except Exception:
                    pass
                try:
                    name_combo.bind('<<ComboboxSelected>>', _populate_from_name)
                except Exception:
                    pass
        except Exception:
            name_entry = tk.Entry(form, textvariable=name_var, bg="gray40", fg="white", width=30)
            name_entry.grid(row=0, column=1, pady=5, padx=10)
            try:
                name_entry.focus_set()
                name_entry.selection_range(0, tk.END)
            except Exception:
                pass


        # IP (dropdown with recent targets)
        tk.Label(form, text="IP:", bg="gray20", fg="white").grid(row=1, column=0, sticky="w", pady=5)
        ip_var = tk.StringVar(value="127.0.0.1")
        try:
            from tkinter import ttk as _ttk
            ip_combo = _ttk.Combobox(form, textvariable=ip_var, values=getattr(self, 'recent_osc_ips', []), width=28)
            ip_combo.grid(row=1, column=1, pady=5, padx=10, sticky="w")
        except Exception:
            tk.Entry(form, textvariable=ip_var, bg="gray40", fg="white", width=30).grid(row=1, column=1, pady=5, padx=10)

        # Port
        tk.Label(form, text="Port:", bg="gray20", fg="white").grid(row=2, column=0, sticky="w", pady=5)
        port_var = tk.IntVar(value=8000)
        tk.Spinbox(form, from_=1, to=65535, textvariable=port_var, bg="gray40", fg="white", width=10).grid(row=2, column=1, sticky="w", pady=5, padx=10)

        # Address
        tk.Label(form, text="OSC Address:", bg="gray20", fg="white").grid(row=3, column=0, sticky="w", pady=5)
        addr_var = tk.StringVar(value="/")
        tk.Entry(form, textvariable=addr_var, bg="gray40", fg="white", width=30).grid(row=3, column=1, pady=5, padx=10)

        # Args
        tk.Label(form, text="Args (CSV):", bg="gray20", fg="white").grid(row=4, column=0, sticky="w", pady=5)
        args_var = tk.StringVar(value="")
        tk.Entry(form, textvariable=args_var, bg="gray40", fg="white", width=30).grid(row=4, column=1, pady=5, padx=10)

        def parse_args(text):
            vals = []
            for item in [s.strip() for s in text.split(',') if s.strip()]:
                # Optional type prefixes: i:, f:, s:, b:
                if ':' in item and item[:2] in ('i:', 'f:', 's:', 'b:'):
                    typ, val = item[:1], item[2:]
                    if item.startswith('i:'):
                        try:
                            vals.append(int(val))
                            continue
                        except Exception:
                            vals.append(val)
                            continue
                    if item.startswith('f:'):
                        try:
                            vals.append(float(val))
                            continue
                        except Exception:
                            vals.append(val)
                            continue
                    if item.startswith('s:'):
                        vals.append(val)
                        continue
                    if item.startswith('b:'):
                        try:
                            vals.append(val.encode('utf-8'))
                            continue
                        except Exception:
                            vals.append(val)
                            continue
                # Autodetect: int → float → string
                try:
                    vals.append(int(item)); continue
                except Exception:
                    pass
                try:
                    vals.append(float(item)); continue
                except Exception:
                    pass
                vals.append(item)
            return vals

        def save_osc_marker():
            try:
                name = name_var.get().strip() or "OSC"
                ip = ip_var.get().strip()
                port = int(port_var.get())
                address = addr_var.get().strip()
                if not address.startswith('/'):
                    messagebox.showerror("OSC", "Address must start with '/'")
                    return
                args = parse_args(args_var.get())
                self._save_undo_state()
                self.osc_markers.append({
                    "t": self.playhead_pos,
                    "name": name,
                    "ip": ip,
                    "port": port,
                    "address": address,
                    "args": args
                })
                # Remember IP for future quick selection
                try:
                    if not hasattr(self, 'recent_osc_ips'):
                        self.recent_osc_ips = []
                    if ip and str(ip) not in self.recent_osc_ips:
                        self.recent_osc_ips.append(str(ip))
                        # optional cap to last 20
                        if len(self.recent_osc_ips) > 20:
                            self.recent_osc_ips = self.recent_osc_ips[-20:]
                except Exception:
                    pass
                self.osc_markers.sort(key=lambda m: m["t"])
                self.waveform_cached = False
                self._update_canvas_view()
                try:
                    if getattr(self, 'monitor_mode', 'monitor') == 'palette':
                        self._refresh_palette()
                except Exception:
                    pass
                on_close()
            except Exception as e:
                messagebox.showerror("OSC", f"Invalid parameters: {e}")

        btns = tk.Frame(dialog, bg="gray20")
        btns.pack(pady=10)
        def send_current_osc():
            try:
                ip = ip_var.get().strip()
                port = int(port_var.get())
                address = addr_var.get().strip()
                if not address.startswith('/'):
                    messagebox.showerror("OSC", "Address must start with '/'")
                    return
                args = parse_args(args_var.get())
                self._send_osc(ip, port, address, args)
                # Remember IP on quick send as well
                try:
                    if not hasattr(self, 'recent_osc_ips'):
                        self.recent_osc_ips = []
                    if ip and str(ip) not in self.recent_osc_ips:
                        self.recent_osc_ips.append(str(ip))
                        if len(self.recent_osc_ips) > 20:
                            self.recent_osc_ips = self.recent_osc_ips[-20:]
                except Exception:
                    pass
                try:
                    if not hasattr(dialog, "_osc_send_status"):
                        dialog._osc_send_status = tk.Label(btns, text="Sent ✓", bg="gray20", fg="#66bb6a", font=("Segoe UI", 9, "bold"))
                        dialog._osc_send_status.pack(side=tk.LEFT, padx=8)
                    else:
                        dialog._osc_send_status.configure(text="Sent ✓")
                    # Auto-hide after 2 seconds
                    dialog.after(2000, lambda: dialog._osc_send_status.configure(text=""))
                except Exception:
                    pass
            except Exception as e:
                messagebox.showerror("OSC", f"Send failed: {e}")
        tk.Button(btns, text="Send", command=send_current_osc, bg="gray40", fg="white", width=10, takefocus=0).pack(side=tk.LEFT, padx=5)
        tk.Button(btns, text="Add", command=save_osc_marker, bg="gray40", fg="white", width=10, takefocus=0).pack(side=tk.LEFT, padx=5)
        tk.Button(btns, text="Cancel", command=on_close, bg="gray40", fg="white", width=10, takefocus=0).pack(side=tk.LEFT, padx=5)
        try:
            dialog.bind("<Return>", lambda e: save_osc_marker())
            dialog.bind("<Escape>", lambda e: on_close())
        except Exception:
            pass

    def _edit_osc_marker(self, idx=None):
        """Edit OSC marker closest to playhead or by index."""
        if not self.osc_markers:
            messagebox.showwarning("Edit OSC Marker", "No OSC markers to edit")
            return
        if idx is None:
            # Find closest OSC marker to playhead
            closest = min(self.osc_markers, key=lambda m: abs(float(m.get("t", 0.0)) - self.playhead_pos))
        else:
            if not (0 <= idx < len(self.osc_markers)):
                return
            closest = self.osc_markers[idx]

        # Set dialog flag to suppress hotkeys
        self._dialog_open = True
        
        def on_close():
            self._dialog_open = False
            dialog.destroy()

        dialog = tk.Toplevel(self.root)
        dialog.title("Edit OSC Marker")
        dialog.geometry("520x320")
        dialog.configure(bg="gray20")
        dialog.transient(self.root)
        dialog.grab_set()
        dialog.protocol("WM_DELETE_WINDOW", on_close)

        tk.Label(dialog, text=f"Edit OSC marker at {self._format_time(float(closest.get('t', 0.0)))}:",
                 bg="gray20", fg="white", font=("Arial", 10, "bold")).pack(pady=10)

        form = tk.Frame(dialog, bg="gray20")
        form.pack(pady=10, padx=20, fill=tk.BOTH)

        # Name (dropdown of existing OSC marker names)
        tk.Label(form, text="Name:", bg="gray20", fg="white").grid(row=0, column=0, sticky="w", pady=5)
        name_var = tk.StringVar(value=str(closest.get("name", "OSC")))
        try:
            from tkinter import ttk as _ttk
            existing_names = []
            try:
                existing_names = sorted({str(m.get("name", "OSC")) for m in getattr(self, 'osc_markers', []) if isinstance(m, dict)})
            except Exception:
                existing_names = []
            name_combo = _ttk.Combobox(form, textvariable=name_var, values=existing_names, width=28)
            name_combo.grid(row=0, column=1, pady=5, padx=10, sticky="w")
            def _populate_from_name(event=None):
                sel = name_var.get().strip()
                if not sel:
                    return
                # Prefer preset with same name if exists
                preset = None
                try:
                    presets = getattr(self, 'osc_presets', {})
                    if isinstance(presets, dict):
                        preset = presets.get(sel)
                except Exception:
                    preset = None
                data = None
                if not preset:
                    # fallback to last marker with this name
                    try:
                        matches = [m for m in getattr(self, 'osc_markers', []) if isinstance(m, dict) and str(m.get('name','')) == sel]
                        if matches:
                            data = matches[-1]
                    except Exception:
                        data = None
                # Apply values
                try:
                    src = preset or data
                    if src:
                        ip_var.set(str(src.get('ip', ip_var.get())))
                        try:
                            port_var.set(int(src.get('port', port_var.get())))
                        except Exception:
                            pass
                        addr_var.set(str(src.get('address', addr_var.get())))
                        # args to text
                        try:
                            a = src.get('args', [])
                            if not isinstance(a, list):
                                a = [a]
                            args_var.set(", ".join(str(x) for x in a))
                        except Exception:
                            pass
                except Exception:
                    pass
            try:
                name_combo.bind('<<ComboboxSelected>>', _populate_from_name)
            except Exception:
                pass
        except Exception:
            name_entry = tk.Entry(form, textvariable=name_var, bg="gray40", fg="white", width=30)
            name_entry.grid(row=0, column=1, pady=5, padx=10)
            try:
                name_entry.focus_set()
                name_entry.selection_range(0, tk.END)
            except Exception:
                pass

        # IP (dropdown with recent targets)
        tk.Label(form, text="IP:", bg="gray20", fg="white").grid(row=1, column=0, sticky="w", pady=5)
        ip_var = tk.StringVar(value=str(closest.get("ip", "127.0.0.1")))
        try:
            from tkinter import ttk as _ttk
            ip_combo = _ttk.Combobox(form, textvariable=ip_var, values=getattr(self, 'recent_osc_ips', []), width=28)
            ip_combo.grid(row=1, column=1, pady=5, padx=10, sticky="w")
        except Exception:
            tk.Entry(form, textvariable=ip_var, bg="gray40", fg="white", width=30).grid(row=1, column=1, pady=5, padx=10)

        # Port
        tk.Label(form, text="Port:", bg="gray20", fg="white").grid(row=2, column=0, sticky="w", pady=5)
        port_var = tk.IntVar(value=int(closest.get("port", 8000)))
        tk.Spinbox(form, from_=1, to=65535, textvariable=port_var, bg="gray40", fg="white", width=10).grid(row=2, column=1, sticky="w", pady=5, padx=10)

        # Address
        tk.Label(form, text="OSC Address:", bg="gray20", fg="white").grid(row=3, column=0, sticky="w", pady=5)
        addr_var = tk.StringVar(value=str(closest.get("address", "/")))
        tk.Entry(form, textvariable=addr_var, bg="gray40", fg="white", width=30).grid(row=3, column=1, pady=5, padx=10)

        # Args
        tk.Label(form, text="Args (CSV):", bg="gray20", fg="white").grid(row=4, column=0, sticky="w", pady=5)
        def _args_to_text(args):
            try:
                return ", ".join(str(a) for a in (args if isinstance(args, list) else [args]))
            except Exception:
                return ""
        args_var = tk.StringVar(value=_args_to_text(closest.get("args", [])))
        tk.Entry(form, textvariable=args_var, bg="gray40", fg="white", width=30).grid(row=4, column=1, pady=5, padx=10)

        def parse_args(text):
            vals = []
            for item in [s.strip() for s in text.split(',') if s.strip()]:
                # Optional type prefixes: i:, f:, s:, b:
                if ':' in item and item[:2] in ('i:', 'f:', 's:', 'b:'):
                    if item.startswith('i:'):
                        val = item[2:]
                        try:
                            vals.append(int(val)); continue
                        except Exception:
                            vals.append(val); continue
                    if item.startswith('f:'):
                        val = item[2:]
                        try:
                            vals.append(float(val)); continue
                        except Exception:
                            vals.append(val); continue
                    if item.startswith('s:'):
                        vals.append(item[2:]); continue
                    if item.startswith('b:'):
                        val = item[2:]
                        try:
                            vals.append(val.encode('utf-8')); continue
                        except Exception:
                            vals.append(val); continue
                # Autodetect: int → float → string
                try:
                    vals.append(int(item)); continue
                except Exception:
                    pass
                try:
                    vals.append(float(item)); continue
                except Exception:
                    pass
                vals.append(item)
            return vals

        def save_changes():
            try:
                closest["name"] = name_var.get().strip() or "OSC"
                closest["ip"] = ip_var.get().strip()
                closest["port"] = int(port_var.get())
                address = addr_var.get().strip()
                if not address.startswith('/'):
                    messagebox.showerror("OSC", "Address must start with '/'")
                    return
                closest["address"] = address
                closest["args"] = parse_args(args_var.get())
                # Remember IP for future quick selection
                try:
                    ip = closest["ip"]
                    if not hasattr(self, 'recent_osc_ips'):
                        self.recent_osc_ips = []
                    if ip and str(ip) not in self.recent_osc_ips:
                        self.recent_osc_ips.append(str(ip))
                        if len(self.recent_osc_ips) > 20:
                            self.recent_osc_ips = self.recent_osc_ips[-20:]
                except Exception:
                    pass
                self.waveform_cached = False
                self._update_canvas_view()
                on_close()
            except Exception as e:
                messagebox.showerror("OSC", f"Invalid parameters: {e}")

        btns = tk.Frame(dialog, bg="gray20")
        btns.pack(pady=10)
        def send_current_osc():
            try:
                ip = ip_var.get().strip()
                port = int(port_var.get())
                address = addr_var.get().strip()
                if not address.startswith('/'):
                    messagebox.showerror("OSC", "Address must start with '/'")
                    return
                args = parse_args(args_var.get())
                self._send_osc(ip, port, address, args)
                # Remember IP on quick send
                try:
                    if not hasattr(self, 'recent_osc_ips'):
                        self.recent_osc_ips = []
                    if ip and str(ip) not in self.recent_osc_ips:
                        self.recent_osc_ips.append(str(ip))
                        if len(self.recent_osc_ips) > 20:
                            self.recent_osc_ips = self.recent_osc_ips[-20:]
                except Exception:
                    pass
                try:
                    if not hasattr(dialog, "_osc_send_status"):
                        dialog._osc_send_status = tk.Label(btns, text="Sent ✓", bg="gray20", fg="#66bb6a", font=("Segoe UI", 9, "bold"))
                        dialog._osc_send_status.pack(side=tk.LEFT, padx=8)
                    else:
                        dialog._osc_send_status.configure(text="Sent ✓")
                    dialog.after(2000, lambda: dialog._osc_send_status.configure(text=""))
                except Exception:
                    pass
            except Exception as e:
                messagebox.showerror("OSC", f"Send failed: {e}")
        tk.Button(btns, text="Send", command=send_current_osc, bg="gray40", fg="white", width=10, takefocus=0).pack(side=tk.LEFT, padx=5)
        tk.Button(btns, text="Save", command=save_changes, bg="gray40", fg="white", width=10, takefocus=0).pack(side=tk.LEFT, padx=5)
        tk.Button(btns, text="Cancel", command=on_close, bg="gray40", fg="white", width=10, takefocus=0).pack(side=tk.LEFT, padx=5)
        try:
            dialog.bind("<Return>", lambda e: save_changes())
            dialog.bind("<Escape>", lambda e: on_close())
        except Exception:
            pass
        except Exception:
            pass
    
    def _delete_midi_marker(self):
        """Delete MIDI marker closest to playhead."""
        if not self.midi_markers:
            messagebox.showwarning("Delete MIDI Marker", "No MIDI markers to delete")
            return
        
        # Find closest MIDI marker to playhead
        closest_marker = min(self.midi_markers, key=lambda m: abs(m["t"] - self.playhead_pos))
        
        if abs(closest_marker["t"] - self.playhead_pos) > 5.0:
            messagebox.showwarning("Delete MIDI Marker", "No MIDI marker found near playhead position")
            return
        
        self._save_undo_state()
        self.midi_markers.remove(closest_marker)
        self.selected_midi_marker = None
        self.waveform_cached = False
        self._update_canvas_view()
    
    def _delete_all_midi_markers(self):
        """Delete all MIDI markers."""
        if not self.midi_markers:
            messagebox.showwarning("Delete All MIDI Markers", "No MIDI markers to delete")
            return
        
        result = messagebox.askyesno("Delete All MIDI Markers", 
                                     f"Delete all {len(self.midi_markers)} MIDI markers?")
        if result:
            self._save_undo_state()
            self.midi_markers = []
            self.selected_midi_marker = None
            self.waveform_cached = False
            self._update_canvas_view()

    # --- TTS (Text-to-Speech) markers support ---
    def _add_tts_marker(self):
        """Add a TTS (text-to-speech) marker at the current playhead time."""
        # Set dialog flag BEFORE creating dialog
        self._dialog_open = True
        
        # Allow TTS markers regardless of audio/SMPTE; they can drive cues independently
        dialog = tk.Toplevel(self.root)
        dialog.title("Add TTS Marker")
        dialog.geometry("520x220")
        dialog.configure(bg="gray20")
        dialog.transient(self.root)
        dialog.grab_set()
        
        def on_close():
            self._dialog_open = False
            dialog.destroy()
        
        dialog.protocol("WM_DELETE_WINDOW", on_close)

        tk.Label(dialog, text=f"TTS marker at {self._format_time(self.playhead_pos)}:",
                 bg="gray20", fg="white", font=("Arial", 10, "bold")).pack(pady=10)

        form = tk.Frame(dialog, bg="gray20")
        form.pack(pady=10, padx=20, fill=tk.BOTH)

        tk.Label(form, text="Text:", bg="gray20", fg="white").grid(row=0, column=0, sticky="nw")
        text_var = tk.StringVar(value="Hello")
        text_entry = tk.Entry(form, textvariable=text_var, bg="gray40", fg="white", width=46)
        text_entry.grid(row=0, column=1, pady=5, padx=10, sticky="w")
        try:
            text_entry.focus_set()
            text_entry.selection_range(0, tk.END)
        except Exception:
            pass

        # Device selector (optional)
        tk.Label(form, text="Output Device (optional):", bg="gray20", fg="white").grid(row=1, column=0, sticky="w", pady=5)
        # Default to last chosen TTS device if available, else current audio device
        last_dev = getattr(self, 'last_tts_device', None)
        if last_dev is None and isinstance(getattr(self, 'settings', None), dict):
            last_dev = self.settings.get('last_tts_device')
        default_dev = last_dev if last_dev is not None else (str(self.audio_device) if getattr(self, 'audio_device', None) is not None else "")
        device_var = tk.StringVar(value=str(default_dev))
        try:
            from tkinter import ttk as _ttk
            devs = []
            try:
                import sounddevice as sd
                devs = [f"[{i}] {d['name']}" for i, d in enumerate(sd.query_devices())]
            except Exception:
                devs = []
            device_combo = _ttk.Combobox(form, textvariable=device_var, values=devs, width=34)
            device_combo.grid(row=1, column=1, pady=5, padx=10, sticky="w")
        except Exception:
            device_entry = tk.Entry(form, textvariable=device_var, bg="gray40", fg="white", width=34)
            device_entry.grid(row=1, column=1, pady=5, padx=10, sticky="w")

        button_frame = tk.Frame(dialog, bg="gray20")
        button_frame.pack(pady=10)

        def _apply_device_to_all():
            try:
                chosen_dev = device_var.get().strip()
                for mk in self.tts_markers:
                    mk['device'] = chosen_dev
                # Remember and persist
                try:
                    self.last_tts_device = chosen_dev
                    if isinstance(getattr(self, 'settings', None), dict):
                        self.settings['last_tts_device'] = chosen_dev
                        self._save_settings()
                except Exception:
                    pass
                try:
                    debug_log(f"TTS APPLY-ALL: device set to {chosen_dev} for {len(self.tts_markers)} markers")
                except Exception:
                    pass
                self.waveform_cached = False
                self._update_canvas_view()
            except Exception:
                pass

        def save_tts():
            t = text_var.get().strip()
            if not t:
                messagebox.showwarning("TTS", "Please enter text for the marker")
                return
            try:
                self._save_undo_state()
            except Exception:
                pass
            chosen_dev = device_var.get().strip()
            # Pre-synthesize immediately to avoid lag on first play
            cached_file = None
            clip_duration = 0.0
            try:
                import pyttsx3, soundfile as sf
                cache_dir = os.path.join(os.path.dirname(__file__), '..', 'audio_cache')
                os.makedirs(cache_dir, exist_ok=True)
                fname = f"tts_{int(time.time()*1000)}.wav"
                path = os.path.join(cache_dir, fname)
                engine = pyttsx3.init()
                engine.save_to_file(t, path)
                engine.runAndWait()
                cached_file = path
                try:
                    info = sf.info(path)
                    clip_duration = float(getattr(info, 'duration', 0.0))
                except Exception:
                    # Fallback read length
                    try:
                        data, sr = sf.read(path)
                        clip_duration = float(len(data)) / float(sr if sr else 1.0)
                    except Exception:
                        clip_duration = 0.0
            except Exception:
                pass
            self.tts_markers.append({"t": self.playhead_pos, "text": t, "device": chosen_dev, "cached_file": cached_file, "duration": clip_duration})
            self.tts_markers.sort(key=lambda m: m["t"])
            self.waveform_cached = False
            self._update_canvas_view()
            # If palette view is active, refresh shortcuts to include the new TTS item
            try:
                if getattr(self, 'monitor_mode', 'monitor') == 'palette':
                    self._refresh_palette()
            except Exception:
                pass
            # Remember last selected TTS device for future markers and settings
            try:
                self.last_tts_device = chosen_dev
                if isinstance(getattr(self, 'settings', None), dict):
                    self.settings['last_tts_device'] = chosen_dev
                    self._save_settings()
            except Exception:
                pass
            on_close()
        def _test_tts():
            try:
                temp_marker = {"t": float(self.playhead_pos), "text": text_var.get().strip(), "device": device_var.get().strip(), "cached_file": None}
                self._play_tts(temp_marker)
            except Exception:
                pass
        tk.Button(button_frame, text="Test TTS", command=_test_tts, bg="gray40", fg="white", width=10).pack(side=tk.LEFT, padx=5)
        tk.Button(button_frame, text="Add", command=save_tts, bg="gray40", fg="white", width=10).pack(side=tk.LEFT, padx=5)
        tk.Button(button_frame, text="Apply to All TTS Markers", command=_apply_device_to_all, bg="gray40", fg="white", width=22).pack(side=tk.LEFT, padx=5)
        tk.Button(button_frame, text="Cancel", command=on_close, bg="gray40", fg="white", width=10).pack(side=tk.LEFT, padx=5)
        try:
            dialog.bind("<Return>", lambda e: save_tts())
            dialog.bind("<Escape>", lambda e: on_close())
        except Exception:
            pass

    def _edit_tts_marker(self, idx):
        if not (0 <= idx < len(self.tts_markers)):
            return
        m = self.tts_markers[idx]
        
        # Set dialog flag to suppress hotkeys BEFORE creating dialog
        self._dialog_open = True
        
        dialog = tk.Toplevel(self.root)
        dialog.title("Edit TTS Marker")
        dialog.geometry("520x220")
        dialog.configure(bg="gray20")
        dialog.transient(self.root)
        dialog.grab_set()
        
        def on_close():
            self._dialog_open = False
            dialog.destroy()
        
        dialog.protocol("WM_DELETE_WINDOW", on_close)

        tk.Label(dialog, text=f"Edit TTS marker at {self._format_time(m.get('t',0.0))}:",
                 bg="gray20", fg="white", font=("Arial", 10, "bold")).pack(pady=10)

        form = tk.Frame(dialog, bg="gray20")
        form.pack(pady=10, padx=20, fill=tk.BOTH)

        tk.Label(form, text="Text:", bg="gray20", fg="white").grid(row=0, column=0, sticky="nw")
        text_var = tk.StringVar(value=str(m.get('text','')))
        text_entry = tk.Entry(form, textvariable=text_var, bg="gray40", fg="white", width=46)
        text_entry.grid(row=0, column=1, pady=5, padx=10, sticky="w")
        try:
            text_entry.focus_set()
            text_entry.selection_range(0, tk.END)
        except Exception:
            pass

        tk.Label(form, text="Output Device (optional):", bg="gray20", fg="white").grid(row=1, column=0, sticky="w", pady=5)
        device_var = tk.StringVar(value=str(m.get('device','')))
        try:
            from tkinter import ttk as _ttk
            devs = []
            try:
                import sounddevice as sd
                devs = [f"[{i}] {d['name']}" for i, d in enumerate(sd.query_devices())]
            except Exception:
                devs = []
            device_combo = _ttk.Combobox(form, textvariable=device_var, values=devs, width=34)
            device_combo.grid(row=1, column=1, pady=5, padx=10, sticky="w")
        except Exception:
            device_entry = tk.Entry(form, textvariable=device_var, bg="gray40", fg="white", width=34)
            device_entry.grid(row=1, column=1, pady=5, padx=10, sticky="w")

        def save_edit():
            try:
                self._save_undo_state()
            except Exception:
                pass
            m['text'] = text_var.get().strip()
            m['device'] = device_var.get().strip()
            # Invalidate any cached_file so updated text is synthesized next time
            try:
                if 'cached_file' in m and m.get('cached_file'):
                    m['cached_file'] = None
                    debug_log("TTS EDIT: invalidated cached audio due to text change")
            except Exception:
                pass
            self.waveform_cached = False
            self._update_canvas_view()
            try:
                if getattr(self, 'monitor_mode', 'monitor') == 'palette':
                    self._refresh_palette()
            except Exception:
                pass
            on_close()

        button_frame = tk.Frame(dialog, bg="gray20")
        button_frame.pack(pady=10)
        def _apply_device_to_all_edit():
            try:
                chosen_dev = device_var.get().strip()
                for mk in self.tts_markers:
                    mk['device'] = chosen_dev
                # Persist choice
                try:
                    self.last_tts_device = chosen_dev
                    if isinstance(getattr(self, 'settings', None), dict):
                        self.settings['last_tts_device'] = chosen_dev
                        self._save_settings()
                except Exception:
                    pass
                try:
                    debug_log(f"TTS APPLY-ALL: device set to {chosen_dev} for {len(self.tts_markers)} markers")
                except Exception:
                    pass
                self.waveform_cached = False
                self._update_canvas_view()
            except Exception:
                pass
        def _test_tts_edit():
            try:
                temp_marker = {"t": float(m.get('t', 0.0)), "text": text_var.get().strip(), "device": device_var.get().strip(), "cached_file": None}
                self._play_tts(temp_marker)
            except Exception:
                pass
        tk.Button(button_frame, text="Test TTS", command=_test_tts_edit, bg="gray40", fg="white", width=10).pack(side=tk.LEFT, padx=5)
        tk.Button(button_frame, text="Save", command=save_edit, bg="gray40", fg="white", width=10).pack(side=tk.LEFT, padx=5)
        tk.Button(button_frame, text="Apply to All TTS Markers", command=_apply_device_to_all_edit, bg="gray40", fg="white", width=22).pack(side=tk.LEFT, padx=5)
        tk.Button(button_frame, text="Cancel", command=on_close, bg="gray40", fg="white", width=10).pack(side=tk.LEFT, padx=5)
        try:
            dialog.bind("<Return>", lambda e: save_edit())
            dialog.bind("<Escape>", lambda e: on_close())
        except Exception:
            pass

    def _delete_tts_marker(self, idx):
        if not (0 <= idx < len(self.tts_markers)):
            return
        try:
            self._save_undo_state()
        except Exception:
            pass
        self.tts_markers.pop(idx)
        self.waveform_cached = False
        self._update_canvas_view()

    def _play_tts(self, marker):
        """Play or synthesize TTS for a marker. If cached_file exists, play it. Otherwise synthesize to a temp file and play."""
        try:
            import soundfile as sf
            import sounddevice as sd
        except Exception:
            debug_log("TTS playback skipped: audio libs not available")
            return
        device = marker.get('device') or self.audio_device
        try:
            dev_repr = device if device is not None else "(default)"
            debug_log(f"TTS HIT: now={time.perf_counter():.3f} marker_t={marker.get('t',0.0):.3f} device={dev_repr} cached={'yes' if marker.get('cached_file') else 'no'}")
        except Exception:
            pass
        # If device string like "[12] Name", extract index
        dev_idx = None
        try:
            if isinstance(device, str) and device.startswith('['):
                end = device.find(']')
                dev_idx = int(device[1:end])
            elif isinstance(device, int):
                dev_idx = int(device)
        except Exception:
            dev_idx = None

        wav = marker.get('cached_file')
        if not wav:
            # Synthesize using pyttsx3 to a temp file asynchronously to avoid blocking playback
            try:
                import threading
                def _do_synth():
                    try:
                        import pyttsx3
                        cache_dir = os.path.join(os.path.dirname(__file__), '..', 'audio_cache')
                        os.makedirs(cache_dir, exist_ok=True)
                        fname = f"tts_{int(time.time()*1000)}.wav"
                        path = os.path.join(cache_dir, fname)
                        engine = pyttsx3.init()
                        engine.save_to_file(marker.get('text', ''), path)
                        engine.runAndWait()
                        marker['cached_file'] = path
                        # Optionally pad synthesis with leading silence to avoid first-word clipping
                        try:
                            pad_ms = float(self.settings.get('tts_pad_synthesis_ms', 0.0))
                        except Exception:
                            pad_ms = 0.0
                        try:
                            if pad_ms and pad_ms > 0.0:
                                data, sr = sf.read(path, always_2d=True)
                                import numpy as _np
                                frames = int(sr * (pad_ms / 1000.0))
                                if frames > 0:
                                    channels = data.shape[1]
                                    zeros = _np.zeros((frames, channels), dtype=data.dtype)
                                    padded = _np.vstack([zeros, data])
                                    sf.write(path, padded, sr)
                                    try:
                                        debug_log(f"TTS SYNTH PAD: prepended {pad_ms:.0f}ms silence to synthesized file")
                                    except Exception:
                                        pass
                        except Exception:
                            pass
                        # Store clip duration for timeline rendering
                        try:
                            info = sf.info(path)
                            marker['duration'] = float(getattr(info, 'duration', 0.0))
                        except Exception:
                            try:
                                data, sr = sf.read(path)
                                marker['duration'] = float(len(data)) / float(sr if sr else 1.0)
                            except Exception:
                                marker['duration'] = marker.get('duration', 0.0)
                        # Play now that cache exists
                        try:
                            self.root.after(0, lambda: self._play_tts(marker))
                        except Exception:
                            self._play_tts(marker)
                    except Exception as e:
                        try:
                            debug_log(f"TTS synthesis failed (async): {e}")
                        except Exception:
                            pass
                threading.Thread(target=_do_synth, daemon=True).start()
            except Exception as e:
                debug_log(f"TTS synthesis dispatch failed: {e}")
            return

        try:
            data, sr = sf.read(wav, always_2d=True)
            import numpy as _np
            # Convert to float32 for OutputStream stability
            try:
                if data.dtype != _np.float32:
                    data = data.astype(_np.float32, copy=False)
            except Exception:
                pass
            # Ensure 2D shape for channels
            try:
                if data.ndim == 1:
                    data = data.reshape(-1, 1)
            except Exception:
                pass
            # Add a small pre-roll of silence to avoid clipping the first word
            try:
                # If not set, default to a slightly longer preroll to ensure device wake-up
                if 'tts_preroll_sec' not in self.settings:
                    self.settings['tts_preroll_sec'] = 0.20
                    try:
                        self._save_settings()
                    except Exception:
                        pass
                preroll_sec = float(self.settings.get('tts_preroll_sec', 0.20))
                if preroll_sec > 0:
                    frames = max(0, int(sr * preroll_sec))
                    if frames > 0:
                        channels = data.shape[1] if len(data.shape) > 1 else 1
                        pad = _np.zeros((frames, channels), dtype=_np.float32)
                        data = _np.vstack([pad, data])
                        try:
                            debug_log(f"TTS: applied preroll {preroll_sec:.3f}s ({frames} frames)")
                        except Exception:
                            pass
            except Exception:
                pass
            # Apply a brief fade-in to ensure first phoneme clarity
            try:
                fade_ms = float(self.settings.get('tts_fadein_ms', 20.0))
            except Exception:
                fade_ms = 20.0
            try:
                if fade_ms and fade_ms > 0.0:
                    fade_frames = int(sr * (fade_ms / 1000.0))
                    if fade_frames > 0:
                        channels = data.shape[1]
                        ramp = _np.linspace(0.0, 1.0, num=fade_frames, dtype=_np.float32)
                        n = min(fade_frames, data.shape[0])
                        data[:n] *= ramp[:n].reshape(-1, 1)
                        try:
                            debug_log(f"TTS: applied fade-in {fade_ms:.0f}ms ({fade_frames} frames)")
                        except Exception:
                            pass
            except Exception:
                pass
            # Lightweight path: enqueue and play sequentially in a single worker thread
            channels = data.shape[1] if len(data.shape) > 1 else 1
            stream_dev = dev_idx if dev_idx is not None else getattr(self, 'audio_device', None)
            try:
                if not hasattr(self, '_tts_queue'):
                    self._tts_queue = []
                if not hasattr(self, '_tts_worker_running'):
                    self._tts_worker_running = False
                self._tts_queue.append((data, sr, channels, stream_dev))
                try:
                    debug_log(f"TTS QUEUE: enqueued item count={len(self._tts_queue)}")
                except Exception:
                    pass
                self._ensure_tts_worker()
            except Exception as e:
                debug_log(f"TTS enqueue error: {e}")
        except Exception as e:
            debug_log(f"TTS playback error: {e}")

    def _drain_tts_queue(self):
        """Attempt to start pending TTS streams while respecting the cap."""
        try:
            if not hasattr(self, '_tts_streams'):
                self._tts_streams = []
            if not hasattr(self, '_tts_pending'):
                self._tts_pending = []
            # Clean finished
            try:
                self._tts_streams = [s for s in self._tts_streams if getattr(s, 'active', True) and not getattr(s, '_done', False)]
            except Exception:
                pass
            max_tts_streams = 2
            available = max(0, max_tts_streams - len(self._tts_streams))
            if available <= 0:
                # Try again later if still full
                try:
                    self.root.after(100, self._drain_tts_queue)
                except Exception:
                    pass
                return
            # Start up to 'available' pending items
            import sounddevice as sd
            import numpy as _np
            started = 0
            while self._tts_pending and started < available:
                try:
                    data, sr, channels, stream_dev = self._tts_pending.pop(0)
                    idx = 0
                    total = data.shape[0]
                    def _callback(outdata, frames, time, status):
                        nonlocal idx
                        try:
                            end = min(idx + frames, total)
                            chunk = data[idx:end]
                            if end - idx < frames:
                                pad = _np.zeros((frames - (end - idx), channels), dtype=_np.float32)
                                out = _np.vstack([chunk, pad])
                            else:
                                out = chunk
                            outdata[:,:] = out
                            idx = end
                        except Exception:
                            try:
                                outdata[:,:] = _np.zeros((frames, channels), dtype=_np.float32)
                            except Exception:
                                pass
                    def _finished():
                        try:
                            st._done = True
                            st.stop(); st.close()
                        except Exception:
                            pass
                    # Use a modest blocksize to reduce start latency and smooth playback
                    st = sd.OutputStream(samplerate=sr, channels=channels, device=stream_dev,
                                         dtype='float32', callback=_callback, finished_callback=_finished,
                                         blocksize=int(self.settings.get('tts_blocksize', 256)),
                                         latency=self.settings.get('tts_latency', 'low'))
                    st.start()
                    # Small start delay to let device fill initial buffers
                    try:
                        delay_sec = float(self.settings.get('tts_start_delay_sec', 0.10))
                        if delay_sec > 0:
                            import time as _t
                            _t.sleep(delay_sec)
                            try:
                                debug_log(f"TTS: applied start delay {delay_sec:.3f}s")
                            except Exception:
                                pass
                    except Exception:
                        pass
                    self._tts_streams.append(st)
                    started += 1
                    try:
                        debug_log(f"TTS QUEUE: started from queue device={stream_dev}, remaining={len(self._tts_pending)} active={len(self._tts_streams)}")
                    except Exception:
                        pass
                except Exception:
                    pass
            # If queue remains, schedule another drain
            if self._tts_pending:
                try:
                    self.root.after(100, self._drain_tts_queue)
                except Exception:
                    pass
        except Exception:
            pass

    def _ensure_tts_worker(self):
        """Start a lightweight TTS worker to play items sequentially, avoiding multiple concurrent streams."""
        try:
            if getattr(self, '_tts_worker_running', False):
                return
            import threading, sounddevice as sd, numpy as _np
            self._tts_worker_running = True
            def _worker():
                try:
                    while self._tts_queue:
                        try:
                            data, sr, channels, stream_dev = self._tts_queue.pop(0)
                            # Use OutputStream locally to avoid global lists and callbacks
                            idx = 0
                            total = data.shape[0]
                            def _cb(outdata, frames, time, status):
                                nonlocal idx
                                try:
                                    end = min(idx + frames, total)
                                    chunk = data[idx:end]
                                    if end - idx < frames:
                                        pad = _np.zeros((frames - (end - idx), channels), dtype=_np.float32)
                                        out = _np.vstack([chunk, pad])
                                    else:
                                        out = chunk
                                    outdata[:,:] = out
                                    idx = end
                                except Exception:
                                    try:
                                        outdata[:,:] = _np.zeros((frames, channels), dtype=_np.float32)
                                    except Exception:
                                        pass
                            try:
                                st = sd.OutputStream(samplerate=sr, channels=channels, device=stream_dev,
                                                     dtype='float32', callback=_cb,
                                                     blocksize=int(self.settings.get('tts_blocksize', 256)),
                                                     latency=self.settings.get('tts_latency', 'low'))
                                st.start()
                                # Small start delay to allow buffer priming
                                try:
                                    delay_sec = float(self.settings.get('tts_start_delay_sec', 0.10))
                                    if delay_sec > 0:
                                        import time as _t
                                        _t.sleep(delay_sec)
                                        try:
                                            debug_log(f"TTS: applied start delay {delay_sec:.3f}s")
                                        except Exception:
                                            pass
                                except Exception:
                                    pass
                                # Busy-wait lightly until done, yielding to UI
                                while idx < total:
                                    try:
                                        self.root.after(0, lambda: None)
                                    except Exception:
                                        pass
                                    import time as _t
                                    _t.sleep(0.01)
                                try:
                                    st.stop(); st.close()
                                except Exception:
                                    pass
                            except Exception:
                                # Avoid sd.play fallback which can interrupt main audio
                                pass
                        except Exception:
                            pass
                finally:
                    self._tts_worker_running = False
        
            threading.Thread(target=_worker, daemon=True).start()
        except Exception:
            self._tts_worker_running = False
    
    def _open_dmx_filter(self):
        """Open DMX channel filter dialog."""
        # Set dialog flag to suppress hotkeys
        self._dialog_open = True
        
        dialog = tk.Toplevel(self.root)
        dialog.title("DMX Channel Filter")
        # Provide a comfortable default and allow resizing
        dialog.geometry("900x700")
        dialog.minsize(800, 600)
        try:
            dialog.resizable(True, True)
        except Exception:
            pass
        dialog.configure(bg="gray20")
        dialog.transient(self.root)
        dialog.grab_set()
        
        # Create scrollable container
        container = ttk.Frame(dialog)
        container.pack(fill=tk.BOTH, expand=True)
        
        canvas = tk.Canvas(container, bg="gray20")
        scrollbar_y = ttk.Scrollbar(container, orient="vertical", command=canvas.yview)
        scrollbar_x = ttk.Scrollbar(container, orient="horizontal", command=canvas.xview)
        
        # Main frame inside canvas
        main_frame = ttk.Frame(canvas, padding=10)
        
        main_frame.bind(
            "<Configure>",
            lambda e: canvas.configure(scrollregion=canvas.bbox("all"))
        )
        
        canvas_frame = canvas.create_window((0, 0), window=main_frame, anchor="nw")
        canvas.configure(yscrollcommand=scrollbar_y.set, xscrollcommand=scrollbar_x.set)
        
        # Bind canvas resize to expand main_frame width
        def on_canvas_configure(event):
            canvas.itemconfig(canvas_frame, width=event.width)
        canvas.bind("<Configure>", on_canvas_configure)
        
        # Enable mouse wheel scrolling in dialog
        def _on_dialog_mousewheel(event):
            try:
                # Check if mouse is over the dialog (any part of it)
                widget = event.widget
                while widget:
                    if widget == dialog:
                        # Mouse is in dialog, scroll the canvas
                        delta = -1 if event.delta > 0 else 1
                        canvas.yview_scroll(delta, 'units')
                        return 'break'
                    try:
                        widget = widget.master
                    except:
                        break
            except Exception:
                pass
            return None
        
        # Bind to dialog and all its children
        dialog.bind_all("<MouseWheel>", _on_dialog_mousewheel)
        
        # Linux mouse wheel support
        def _on_dialog_button4(event):
            try:
                widget = event.widget
                while widget:
                    if widget == dialog:
                        canvas.yview_scroll(-1, 'units')
                        return 'break'
                    try:
                        widget = widget.master
                    except:
                        break
            except Exception:
                pass
            return None
        
        def _on_dialog_button5(event):
            try:
                widget = event.widget
                while widget:
                    if widget == dialog:
                        canvas.yview_scroll(1, 'units')
                        return 'break'
                    try:
                        widget = widget.master
                    except:
                        break
            except Exception:
                pass
            return None
        
        dialog.bind_all("<Button-4>", _on_dialog_button4)
        dialog.bind_all("<Button-5>", _on_dialog_button5)
        
        # Clean up bindings when dialog closes
        def cleanup_and_close():
            self._dialog_open = False
            try:
                dialog.unbind_all("<MouseWheel>")
                dialog.unbind_all("<Button-4>")
                dialog.unbind_all("<Button-5>")
            except Exception:
                pass
            dialog.destroy()
        
        canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        scrollbar_y.pack(side=tk.RIGHT, fill=tk.Y)
        scrollbar_x.pack(side=tk.BOTTOM, fill=tk.X)
        
        # Universe selection frame
        universe_frame = ttk.LabelFrame(main_frame, text="Capture Universes", padding=10)
        universe_frame.pack(fill=tk.BOTH, expand=True, pady=5)
        
        universe_filter_var = tk.BooleanVar(value=self.universe_filter_enabled)
        ttk.Checkbutton(universe_frame, text="Enable Universe Filter", variable=universe_filter_var).pack(anchor="w", pady=(0, 5))
        
        # Universe checkboxes in a scrollable canvas
        # Increase height to avoid clipping; still scrollable
        univ_canvas = tk.Canvas(universe_frame, bg="gray30", height=180)
        univ_scrollbar = ttk.Scrollbar(universe_frame, orient="vertical", command=univ_canvas.yview)
        universe_list_frame = ttk.Frame(univ_canvas)
        
        universe_list_frame.bind(
            "<Configure>",
            lambda e: univ_canvas.configure(scrollregion=univ_canvas.bbox("all"))
        )
        
        univ_canvas.create_window((0, 0), window=universe_list_frame, anchor="nw")
        univ_canvas.configure(yscrollcommand=univ_scrollbar.set)
        
        univ_canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        univ_scrollbar.pack(side=tk.RIGHT, fill=tk.Y)
        
        universe_vars = {}
        
        # Create checkbox for each universe in a 4-column grid
        for u in range(32):
            var = tk.BooleanVar(value=u in self.universe_filter_list)
            cb = ttk.Checkbutton(universe_list_frame, text=f"U{u}", variable=var)
            cb.grid(row=u // 4, column=u % 4, sticky="w", padx=5, pady=2)
            universe_vars[u] = var
        
        # Enable filter checkbox
        filter_var = tk.BooleanVar(value=self.dmx_filter_enabled)
        ttk.Separator(main_frame, orient="horizontal").pack(fill=tk.X, pady=10)
        enable_check = ttk.Checkbutton(main_frame, text="Enable Channel Filter", variable=filter_var)
        enable_check.pack(anchor="w", pady=(0, 10))
        
        # Quick presets frame
        preset_frame = ttk.LabelFrame(main_frame, text="Quick Presets", padding=10)
        preset_frame.pack(fill=tk.X, pady=5)
        
        def apply_preset(channels):
            self.dmx_filter_channels = list(channels)
            filter_var.set(True)
        
        ttk.Button(preset_frame, text="All Channels (0-511)", 
                   command=lambda: apply_preset(range(512))).pack(side=tk.LEFT, padx=5)
        ttk.Button(preset_frame, text="First 32", 
                   command=lambda: apply_preset(range(32))).pack(side=tk.LEFT, padx=5)
        ttk.Button(preset_frame, text="First 64", 
                   command=lambda: apply_preset(range(64))).pack(side=tk.LEFT, padx=5)
        ttk.Button(preset_frame, text="First 128", 
                   command=lambda: apply_preset(range(128))).pack(side=tk.LEFT, padx=5)
        
        # Channel range frame
        range_frame = ttk.LabelFrame(main_frame, text="Select Range", padding=10)
        range_frame.pack(fill=tk.X, pady=5)
        
        ttk.Label(range_frame, text="From Channel:").pack(side=tk.LEFT, padx=5)
        # Prefill range from current filter if contiguous; otherwise default
        try:
            if self.dmx_filter_channels:
                chs_sorted = sorted(set(int(c) for c in self.dmx_filter_channels if 0 <= int(c) < 512))
                contiguous = (len(chs_sorted) == (chs_sorted[-1] - chs_sorted[0] + 1)) if chs_sorted else False
                initial_from = chs_sorted[0] if contiguous else 0
                initial_to = chs_sorted[-1] if contiguous else 511
            else:
                initial_from = 0
                initial_to = 511
        except Exception:
            initial_from = 0
            initial_to = 511
        from_var = tk.IntVar(value=initial_from)
        from_spin = ttk.Spinbox(range_frame, from_=0, to=511, textvariable=from_var, width=5)
        from_spin.pack(side=tk.LEFT, padx=5)
        
        ttk.Label(range_frame, text="To Channel:").pack(side=tk.LEFT, padx=5)
        to_var = tk.IntVar(value=initial_to)
        to_spin = ttk.Spinbox(range_frame, from_=0, to=511, textvariable=to_var, width=5)
        to_spin.pack(side=tk.LEFT, padx=5)
        
        def apply_range():
            start = max(0, min(511, from_var.get()))
            end = max(start, min(511, to_var.get()))
            self.dmx_filter_channels = list(range(start, end + 1))
            filter_var.set(True)
        
        ttk.Button(range_frame, text="Apply Range", command=apply_range).pack(side=tk.LEFT, padx=5)
        
        # Active Channels list removed to simplify the dialog
        
        # Button frame
        button_frame = ttk.Frame(main_frame)
        button_frame.pack(fill=tk.X, pady=10)
        
        def save_filter():
            # Read values from UI
            universe_enabled = universe_filter_var.get()
            universe_list = [u for u in range(32) if universe_vars[u].get()]
            channel_enabled = filter_var.get()
            
            # Validate
            if universe_enabled and not universe_list:
                messagebox.showwarning("DMX Filter", "Please select at least one universe")
                return
            
            if channel_enabled and not self.dmx_filter_channels:
                messagebox.showwarning("DMX Filter", "Please select at least one channel")
                return
            
            # NOW save everything to self
            self.universe_filter_enabled = universe_enabled
            self.universe_filter_list = universe_list
            self.dmx_filter_enabled = channel_enabled

            # Sync monitored universe and UI to the new filter state
            if self.universe_filter_enabled and self.universe_filter_list:
                self.selected_universe = int(self.universe_filter_list[0])
            else:
                self.selected_universe = 1
            self.universe_var.set(str(self.selected_universe))
            
            # Also save to a config file for persistence
            try:
                import json
                config_file = "dmx_filter_config.json"
                config = {
                    "universe_filter_enabled": self.universe_filter_enabled,
                    "universe_filter_list": self.universe_filter_list,
                    "dmx_filter_enabled": self.dmx_filter_enabled,
                    "dmx_filter_channels": sorted(set(int(c) for c in self.dmx_filter_channels if 0 <= int(c) < 512)),
                    "record_changes_only": bool(getattr(self, 'record_changes_only', False))
                }
                with open(config_file, 'w') as f:
                    json.dump(config, f)
            except Exception as e:
                debug_log(f"Error saving config: {e}")
            
            # Update the monitor
            self._update_dmx_monitor_layout()
            # Ensure monitor loop reflects new filter immediately
            try:
                self._restart_dmx_monitor()
            except Exception:
                pass
            # Refresh ignore status in toolbar
            try:
                self._refresh_ignore_status()
            except Exception:
                pass
            cleanup_and_close()

        ttk.Label(button_frame, text="Closing this dialog saves changes. Use Cancel to discard.").pack(side=tk.LEFT, padx=5)
        ttk.Button(button_frame, text="Close (Saves)", command=save_filter).pack(side=tk.RIGHT, padx=5)
        ttk.Button(button_frame, text="Cancel", command=cleanup_and_close).pack(side=tk.RIGHT, padx=5)

        # Closing the window via the title bar also saves
        dialog.protocol("WM_DELETE_WINDOW", save_filter)

        # --- Ignore-on-Capture Section ---
        ignore_frame = ttk.LabelFrame(main_frame, text="Ignore Active Channels on Capture", padding=10)
        ignore_frame.pack(fill=tk.BOTH, expand=True, pady=10)

        ignore_enabled_var = tk.BooleanVar(value=self.ignored_on_capture_enabled)
        ttk.Checkbutton(ignore_frame, text="Enable Ignore-on-Capture", variable=ignore_enabled_var).pack(anchor="w", pady=(0,6))

        # Table to display learned channels per universe with current values
        table = ttk.Treeview(ignore_frame, columns=("universe", "channel", "value"), show="headings", height=12)
        table.heading("universe", text="Universe")
        table.heading("channel", text="Channel")
        table.heading("value", text="Current Value (baseline)")
        table.column("universe", width=90, anchor="center")
        table.column("channel", width=120, anchor="center")
        table.column("value", width=180, anchor="center")
        # Add scrollbar for the table
        table_scroll = ttk.Scrollbar(ignore_frame, orient="vertical", command=table.yview)
        table.configure(yscrollcommand=table_scroll.set)
        table.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        table_scroll.pack(side=tk.RIGHT, fill=tk.Y)

        def refresh_table():
            try:
                for row in table.get_children():
                    table.delete(row)
                for u, chans in sorted(self.ignored_on_capture.items()):
                    if not chans:
                        continue
                    baseline = self.ignored_baseline.get(u, {})
                    for ch in sorted(chans):
                        val = int(baseline.get(ch, 0))
                        table.insert("", tk.END, values=(f"U{u}", ch, val))
            except Exception:
                pass

        def learn_active():
            try:
                # Determine universes to examine
                if self.universe_filter_enabled and self.universe_filter_list:
                    universes = list(self.universe_filter_list)
                else:
                    universes = sorted(self.dmx_values.keys())
                if not universes:
                    messagebox.showinfo("Learn", "No universes with data to learn from.")
                    return
                learned_any = False
                for u in universes:
                    values = self.dmx_values.get(u, {})
                    if not values:
                        continue
                    # Initialize structures
                    if u not in self.ignored_on_capture:
                        self.ignored_on_capture[u] = set()
                    if u not in self.ignored_baseline:
                        self.ignored_baseline[u] = {}
                    # Learn channels currently with activity (>0)
                    for ch, val in values.items():
                        if val > 0:
                            self.ignored_on_capture[u].add(ch)
                            self.ignored_baseline[u][ch] = int(val)
                            learned_any = True
                refresh_table()
                if learned_any:
                    self._show_status("Learned active channels to ignore on capture")
                    try:
                        self._refresh_ignore_status()
                    except Exception:
                        pass
                else:
                    messagebox.showinfo("Learn", "No active channels detected.")
            except Exception as e:
                messagebox.showerror("Learn Failed", str(e))

        def clear_learned():
            try:
                self.ignored_on_capture.clear()
                self.ignored_baseline.clear()
                refresh_table()
                self._show_status("Cleared learned ignore list")
                try:
                    self._refresh_ignore_status()
                except Exception:
                    pass
            except Exception as e:
                messagebox.showerror("Clear Failed", str(e))

        ctrl_row = ttk.Frame(ignore_frame)
        ctrl_row.pack(fill=tk.X, pady=6)
        ttk.Button(ctrl_row, text="Learn Active", command=learn_active).pack(side=tk.LEFT)
        ttk.Button(ctrl_row, text="Clear Learned", command=clear_learned).pack(side=tk.LEFT, padx=6)

        refresh_table()

        # Ensure changes to checkbox affect app state immediately
        def on_toggle_ignore(*_):
            try:
                self.ignored_on_capture_enabled = bool(ignore_enabled_var.get())
                try:
                    self._refresh_ignore_status()
                except Exception:
                    pass
            except Exception:
                pass
        ignore_enabled_var.trace_add("write", lambda *args: on_toggle_ignore())

        # --- Record Changes Only Option ---
        changes_frame = ttk.LabelFrame(main_frame, text="Recording Options", padding=10)
        try:
            changes_frame.pack(fill=tk.X, expand=False, pady=10, before=button_frame)
        except Exception:
            changes_frame.pack(fill=tk.X, expand=False, pady=10)
        record_changes_only_var = tk.BooleanVar(value=bool(getattr(self, 'record_changes_only', False)))
        ttk.Checkbutton(changes_frame, text="Record changing Art-Net values only", variable=record_changes_only_var).pack(anchor="w")

        # Extend save_filter to persist this option
        orig_save_filter = save_filter
        def save_filter_with_changes():
            try:
                self.record_changes_only = bool(record_changes_only_var.get())
            except Exception:
                pass
            orig_save_filter()
        # Rebind buttons and close protocol to new saver
        for child in button_frame.winfo_children():
            try:
                if isinstance(child, ttk.Button) and child.cget('text').startswith('Close'):
                    child.configure(command=save_filter_with_changes)
            except Exception:
                pass
        dialog.protocol("WM_DELETE_WINDOW", save_filter_with_changes)
    
    def _on_monitor_frame_resize(self, event):
        """Rebuild monitor layout when frame is resized to show more/fewer channels."""
        # Only rebuild when monitor view is active
        try:
            if getattr(self, 'monitor_mode', 'monitor') != 'monitor':
                return
        except Exception:
            pass
        # Use event.height directly for more reliable sizing
        current_height = event.height if event.height > 0 else self.monitor_frame.winfo_height()
        
        if not hasattr(self, "_last_monitor_height"):
            self._last_monitor_height = current_height
            return  # First resize, just record the height
        
        # Rebuild if height changed by more than 30px (lower threshold for more responsiveness)
        if abs(current_height - self._last_monitor_height) > 30:
            self._last_monitor_height = current_height
            self._update_dmx_monitor_layout()
    
    def _update_dmx_monitor_layout(self):
        """Update DMX monitor grid based on filter settings and available space."""
        # Destroy old labels only
        for ch in range(512):
            if ch in self.dmx_labels:
                self.dmx_labels[ch]["frame"].destroy()
        self.dmx_labels = {}
        
        # Reuse existing canvas if available, otherwise create it
        if not hasattr(self, "_monitor_canvas"):
            # Header area above live data: logo spot
            try:
                # Always (re)build the monitor header and load a fresh, large logo
                # so resizing isn't constrained by any previously downsampled image
                if hasattr(self, "_monitor_header"):
                    try:
                        for w in self._monitor_header.winfo_children():
                            w.destroy()
                    except Exception:
                        pass
                else:
                    # Create a header area behind the logo (theme-aware)
                    self._monitor_header = tk.Frame(self.monitor_frame, bg=getattr(self, "_c_panel_bg", "#ffffff"))
                    self._monitor_header.pack(fill="x", pady=(4, 6))

                self._monitor_logo_img = None
                try:
                    candidates = [
                        # Prefer timeline.png within the timeline package
                        os.path.join(os.path.dirname(__file__), "timeline.png"),
                        # Legacy fallbacks
                        os.path.join(os.path.dirname(__file__), "logo.png"),
                        os.path.join(os.path.dirname(__file__), "assets", "logo.png"),
                        os.path.join(os.path.dirname(os.path.dirname(__file__)), "logo.png"),
                    ]
                    for p in candidates:
                        if os.path.exists(p):
                            try:
                                from PIL import Image, ImageTk
                                im = Image.open(p).convert("RGBA")
                                # Resize to match timeline logo width if known; preserve aspect ratio
                                try:
                                    tdim = getattr(self, '_timeline_logo_dimensions', None)
                                    target_w = int(tdim[0]) if (tdim and tdim[0] and int(tdim[0]) > 0) else 900
                                except Exception:
                                    target_w = 900
                                target_h = 280
                                src_w, src_h = im.size
                                # Compute best-fit within (target_w x target_h) while preserving aspect
                                scale_w = target_w / float(src_w)
                                scale_h = target_h / float(src_h)
                                scale = min(scale_w, scale_h)
                                new_w = max(1, int(src_w * scale))
                                new_h = max(1, int(src_h * scale))
                                im = im.resize((new_w, new_h), resample=Image.LANCZOS)
                                self._monitor_logo_img = ImageTk.PhotoImage(im)
                                break
                            except Exception:
                                try:
                                    img = tk.PhotoImage(file=p)
                                    self._monitor_logo_img = img
                                    break
                                except Exception:
                                    self._monitor_logo_img = None
                except Exception:
                    self._monitor_logo_img = None

                if self._monitor_logo_img is not None:
                    lbl = tk.Label(self._monitor_header, image=self._monitor_logo_img, cursor="hand2", bg=getattr(self, "_c_panel_bg", "#ffffff"))
                    lbl.pack(side="left", padx=8, pady=6)
                    def _open_site(event=None):
                        try:
                            import webbrowser
                            webbrowser.open("https://www.nanuvation.com")
                        except Exception:
                            pass
                    try:
                        lbl.bind("<Button-1>", _open_site)
                    except Exception:
                        pass
            except Exception:
                pass

            # Prominent timecode label under logo, above live channel monitor
            try:
                # Stable container to prevent horizontal drift when toggling edit mode
                if not hasattr(self, "monitor_timecode_container"):
                    self.monitor_timecode_container = ttk.Frame(self.monitor_frame, padding=0, style="Panel.TFrame")
                    self.monitor_timecode_container.pack(fill="x", padx=8, pady=(0, 8))
                if not hasattr(self, "monitor_timecode_label"):
                    tc_bg = getattr(self, "_c_panel_bg", "#ffffff")
                    tc_fg = getattr(self, "_c_fg", "#000000")
                    self.monitor_timecode_label = tk.Label(self.monitor_timecode_container, text=self._format_time(self.playhead_pos),
                                                          bg=tc_bg, fg=tc_fg, font=("Segoe UI", 18, "bold"),
                                                          anchor="center", justify="center")
                    # Enable inline edit on double-click
                    try:
                        self.monitor_timecode_label.bind("<Double-Button-1>", self._begin_timecode_edit)
                    except Exception:
                        pass
                # Place/refresh the label in layout inside the stable container
                # Use center anchor to avoid text width changes pushing layout horizontally
                self.monitor_timecode_label.pack(fill="x")
                # Build activity indicators and last-message labels just below timecode
                if not hasattr(self, "monitor_activity_frame"):
                    self.monitor_activity_frame = tk.Frame(self.monitor_frame, bg=getattr(self, "_c_panel_bg", "#ffffff"))
                    # Left: MIDI indicator and last message
                    self.monitor_midi_col = tk.Frame(self.monitor_activity_frame, bg=getattr(self, "_c_panel_bg", "#ffffff"))
                    self.monitor_midi_light = tk.Label(self.monitor_midi_col, text="MIDI", width=6,
                                                       bg="#dddddd", fg="#222222", font=("Segoe UI", 9, "bold"),
                                                       relief="groove")
                    self.monitor_midi_last_label = tk.Label(self.monitor_midi_col, text="—", bg=getattr(self, "_c_panel_bg", "#ffffff"),
                                                            fg=getattr(self, "_c_muted", "#333333"), font=("Segoe UI", 9))
                    self.monitor_midi_light.pack(fill="x", padx=8, pady=(0, 2))
                    self.monitor_midi_last_label.pack(fill="x", padx=8, pady=(0, 6))
                    # Right: OSC indicator and last message
                    self.monitor_osc_col = tk.Frame(self.monitor_activity_frame, bg=getattr(self, "_c_panel_bg", "#ffffff"))
                    self.monitor_osc_light = tk.Label(self.monitor_osc_col, text="OSC", width=6,
                                                      bg="#dddddd", fg="#222222", font=("Segoe UI", 9, "bold"),
                                                      relief="groove")
                    self.monitor_osc_last_label = tk.Label(self.monitor_osc_col, text="—", bg=getattr(self, "_c_panel_bg", "#ffffff"),
                                                           fg=getattr(self, "_c_muted", "#333333"), font=("Segoe UI", 9))
                    self.monitor_osc_light.pack(fill="x", padx=8, pady=(0, 2))
                    self.monitor_osc_last_label.pack(fill="x", padx=8, pady=(0, 6))
                    # Layout the two columns side-by-side
                    self.monitor_midi_col.pack(side="left", fill="x", expand=True)
                    self.monitor_osc_col.pack(side="left", fill="x", expand=True)
                    self.monitor_activity_frame.pack(fill="x")
                    
                # Add Art-Net packet rate indicator (always create/update)
                if not hasattr(self, "monitor_artnet_rate_frame"):
                    self.monitor_artnet_rate_frame = tk.Frame(self.monitor_frame, bg=getattr(self, "_c_panel_bg", "#ffffff"))
                    self.monitor_artnet_rate_label = tk.Label(
                        self.monitor_artnet_rate_frame, 
                        text="Art-Net: 0 pkt/s | Recv: 0", 
                        bg=getattr(self, "_c_panel_bg", "#ffffff"),
                        fg="#00aa00", 
                        font=("Segoe UI", 9, "bold")
                    )
                    self.monitor_artnet_rate_label.pack(fill="x", padx=8, pady=(2, 4))
                    self.monitor_artnet_rate_frame.pack(fill="x")
                    # Start rate update loop
                    self._artnet_rate_last_count = 0
                    self._artnet_rate_last_time = time.time()
                    self._update_artnet_rate_display()
            except Exception:
                pass

            # Header above the live channel monitor
            try:
                if not hasattr(self, "monitor_channels_header"):
                    self.monitor_channels_header = tk.Label(
                        self.monitor_frame,
                        text="Real-time Artnet Channel Monitoring:",
                        bg=getattr(self, "_c_panel_bg", "#ffffff"),
                        fg=getattr(self, "_c_fg", "#000000"),
                        font=("Segoe UI", 10, "bold")
                    )
                self.monitor_channels_header.pack(fill="x", padx=8, pady=(0, 6))
            except Exception:
                pass

            # Controls row under the header: Universe, Speed, Target IP
            try:
                if not hasattr(self, "monitor_controls_frame"):
                    self.monitor_controls_frame = ttk.Frame(self.monitor_frame, padding=6, style="Panel.TFrame")
                    # Universe
                    ttk.Label(self.monitor_controls_frame, text="Universe:").pack(side=tk.LEFT, padx=(4, 2))
                    ttk.Spinbox(self.monitor_controls_frame, from_=0, to=15, textvariable=self.universe_var, width=4,
                                command=self._update_universe).pack(side=tk.LEFT, padx=2)
                    # Speed
                    ttk.Label(self.monitor_controls_frame, text="Speed:").pack(side=tk.LEFT, padx=(12, 2))
                    ttk.Spinbox(self.monitor_controls_frame, from_=0.1, to=4.0, textvariable=self.speed_var, width=5).pack(side=tk.LEFT, padx=2)
                    # Target IP
                    ttk.Label(self.monitor_controls_frame, text="Target IP:").pack(side=tk.LEFT, padx=(12, 2))
                    ttk.Entry(self.monitor_controls_frame, textvariable=self.target_var, width=16).pack(side=tk.LEFT, padx=2)
                    # Initialize show/hide channels state; menu will control it
                    if not hasattr(self, "monitor_show_channels"):
                        # Default to showing channels when monitor is visible
                        self.monitor_show_channels = tk.BooleanVar(value=True)
                self.monitor_controls_frame.pack(fill="x", padx=8, pady=(0, 6))
            except Exception:
                pass

            canvas = tk.Canvas(self.monitor_frame, bg=getattr(self, "_c_panel_bg", "#ffffff"), highlightthickness=0, bd=0)
            scrollbar = ttk.Scrollbar(self.monitor_frame, orient="vertical", command=canvas.yview)
            self.monitor_scroll_frame = ttk.Frame(canvas, padding=5, style="Panel.TFrame")
            
            self.monitor_scroll_frame.bind(
                "<Configure>",
                lambda e: canvas.configure(scrollregion=canvas.bbox("all"))
            )
            
            self._monitor_inner_window = canvas.create_window((0, 0), window=self.monitor_scroll_frame, anchor="nw")
            canvas.configure(yscrollcommand=scrollbar.set)
            
            canvas.pack(side="left", fill="both", expand=True)
            scrollbar.pack(side="right", fill="y")
            
            self._monitor_canvas = canvas
            self._monitor_scrollbar = scrollbar
        else:
            canvas = self._monitor_canvas
            # Ensure header and activity sections are packed when returning from Palette view
            try:
                if hasattr(self, "_monitor_header") and self._monitor_header:
                    self._monitor_header.pack(fill="x", pady=(4, 6))
            except Exception:
                pass
            try:
                if hasattr(self, "monitor_timecode_container") and self.monitor_timecode_container:
                    self.monitor_timecode_container.pack(fill="x", padx=8, pady=(0, 8))
            except Exception:
                pass
            try:
                if hasattr(self, "monitor_activity_frame") and self.monitor_activity_frame:
                    self.monitor_activity_frame.pack(fill="x")
            except Exception:
                pass
            try:
                if hasattr(self, "monitor_channels_header") and self.monitor_channels_header:
                    self.monitor_channels_header.pack(fill="x", padx=8, pady=(0, 6))
            except Exception:
                pass
            try:
                if hasattr(self, "monitor_controls_frame") and self.monitor_controls_frame:
                    self.monitor_controls_frame.pack(fill="x", padx=8, pady=(0, 6))
            except Exception:
                pass
            # Clear old widgets from the frame
            for widget in self.monitor_scroll_frame.winfo_children():
                widget.destroy()
        
        # Reset canvas scroll position
        canvas.xview_moveto(0)
        # Apply initial show/hide state to reflect View menu setting
        try:
            self._apply_show_channels_state()
        except Exception:
            pass
        
        # Get channels to display: if filter is enabled, show filtered channels; otherwise show all 512 with scrolling
        if self.dmx_filter_enabled and self.dmx_filter_channels:
            channels_to_show = self.dmx_filter_channels
        else:
            channels_to_show = range(512)
        
        # Create labels for each channel in a responsive grid
        # Derive columns from available width to avoid wasted space
        # Use a strict fixed column count to avoid auto-scaling issues
        cols = 10

        # Configure columns for even stretching
        
        for c in range(cols):
            self.monitor_scroll_frame.grid_columnconfigure(c, weight=1)

        # Build grid items
        # Determine dynamic bar width to better use horizontal space
        bar_w = 40
        try:
            # Try to get the available width from the monitor area
            avail_width = 0
            try:
                avail_width = int(self.monitor_scroll_frame.winfo_width())
            except Exception:
                avail_width = 0
            if not avail_width or avail_width < 50:
                try:
                    avail_width = int(canvas.winfo_width())
                except Exception:
                    avail_width = 0
            if avail_width and cols:
                # subtract padding/margins to get usable width per column
                per_col = max(50, int((avail_width - 16) / cols) - 12)
                bar_w = max(40, min(120, per_col - 12))
        except Exception:
            pass

        for idx, ch in enumerate(channels_to_show):
            row = idx // cols
            col = idx % cols
            
            frame = ttk.Frame(self.monitor_scroll_frame)
            frame.grid(row=row, column=col, padx=2, pady=2, sticky="nsew")
            
            # Channel label
            ttk.Label(frame, text=f"Ch{ch}", font=("mono", 8)).pack()
            
            # Value and bar
            value_label = ttk.Label(frame, text="000", foreground="gray50", font=("mono", 9, "bold"))
            value_label.pack()
            
            bar = tk.Canvas(frame, bg="gray30", width=bar_w, height=8, highlightthickness=0)
            bar.pack(pady=2)
            
            self.dmx_labels[ch] = {"value": value_label, "bar": bar, "frame": frame}

        # Enable mouse wheel scrolling on the monitor canvas
        def _on_mousewheel(event):
            try:
                # Only scroll monitor if it exists and monitor mode is active
                if not hasattr(self, '_monitor_canvas') or not self._monitor_canvas.winfo_exists():
                    return
                # Check if channels/monitor mode is active (not palette)
                if str(getattr(self, 'monitor_mode', 'monitor')) != 'monitor':
                    return
                # Check if mouse is over the monitor canvas or its children
                widget = event.widget
                while widget:
                    if widget == self._monitor_canvas or widget == getattr(self, 'monitor_scroll_frame', None):
                        delta = -1 if event.delta > 0 else 1
                        self._monitor_canvas.yview_scroll(delta, "units")
                        return 'break'
                    try:
                        widget = widget.master
                    except:
                        break
            except Exception:
                pass
        try:
            self._monitor_canvas.bind_all("<MouseWheel>", _on_mousewheel)
        except Exception:
            pass
    
    def _get_windows_midi_devices(self):
        """Get list of Windows MIDI output devices using native API."""
        if not HAS_WINDOWS_MIDI:
            return []
        
        try:
            winmm = ctypes.windll.winmm
            num_devs = winmm.midiOutGetNumDevs()
            devices = []
            
            for i in range(num_devs):
                # MIDIOUTCAPS structure
                class MIDIOUTCAPS(ctypes.Structure):
                    _fields_ = [
                        ("wMid", ctypes.wintypes.WORD),
                        ("wPid", ctypes.wintypes.WORD),
                        ("vDriverVersion", ctypes.wintypes.DWORD),
                        ("szPname", ctypes.c_wchar * 32),
                        ("wTechnology", ctypes.wintypes.WORD),
                        ("wVoices", ctypes.wintypes.WORD),
                        ("wNotes", ctypes.wintypes.WORD),
                        ("wChannelMask", ctypes.wintypes.WORD),
                        ("dwSupport", ctypes.wintypes.DWORD),
                    ]
                
                caps = MIDIOUTCAPS()
                result = winmm.midiOutGetDevCapsW(i, ctypes.byref(caps), ctypes.sizeof(caps))
                if result == 0:  # MMSYSERR_NOERROR
                    devices.append(f"[{i}] {caps.szPname}")
            
            return devices
        except Exception as e:
            try:
                debug_log(f"Error getting MIDI output devices: {e}")
            except:
                pass
            return []

    def _get_windows_midi_input_devices(self):
        """Get list of Windows MIDI input devices using native API."""
        if not HAS_WINDOWS_MIDI:
            return []
        
        try:
            winmm = ctypes.windll.winmm
            num_devs = winmm.midiInGetNumDevs()
            devices = []
            
            for i in range(num_devs):
                # MIDIINCAPS structure
                class MIDIINCAPS(ctypes.Structure):
                    _fields_ = [
                        ("wMid", ctypes.wintypes.WORD),
                        ("wPid", ctypes.wintypes.WORD),
                        ("vDriverVersion", ctypes.wintypes.DWORD),
                        ("szPname", ctypes.c_wchar * 32),
                        ("dwSupport", ctypes.wintypes.DWORD),
                    ]
                
                caps = MIDIINCAPS()
                result = winmm.midiInGetDevCapsW(i, ctypes.byref(caps), ctypes.sizeof(caps))
                if result == 0:  # MMSYSERR_NOERROR
                    devices.append(f"[{i}] {caps.szPname}")
            
            return devices
        except Exception as e:
            try:
                debug_log(f"Error getting MIDI input devices: {e}")
            except:
                pass
            return []

    def _get_mido_midi_devices(self):
        """Get list of MIDI devices using mido (fallback)."""
        try:
            import mido
            return [f"[{i}] {name}" for i, name in enumerate(mido.get_output_names())]
        except Exception as e:
            try:
                debug_log(f"Error getting mido MIDI devices: {e}")
            except:
                pass
            return []
    
    def _load_settings(self):
        """Load settings from file."""
        try:
            import json
            if os.path.exists(self.settings_file):
                with open(self.settings_file, 'r') as f:
                    return json.load(f)
        except:
            pass
        return {}
    
    def _save_settings(self):
        """Save settings to file."""
        try:
            import json
            with open(self.settings_file, 'w') as f:
                json.dump(self.settings, f, indent=2)
            try:
                # Refresh SMPTE diagnostics immediately after any settings save
                if hasattr(self, 'smpte_diag_var'):
                    _update_smpte_diag()
            except Exception:
                pass
        except:
            pass
    
    def _send_midi_note(self, note, velocity, channel, duration):
        """Send MIDI note on/off messages."""
        # Always flash UI to reflect a marker trigger, even if backend missing
        try:
            self._last_midi_note_text = f"Note {note} Ch {channel} Vel {velocity}"
        except Exception:
            pass
        self._flash_midi_activity()
        if not self.has_midi or not self.midi_output_port:
            debug_log(f"DEBUG: MIDI not available or port not set (has_midi={self.has_midi}, port={self.midi_output_port})")
            return
        
        # Use Windows native MIDI when available and selected port is Windows-style
        if HAS_WINDOWS_MIDI and isinstance(self.midi_output_port, str) and self.midi_output_port.strip().startswith("["):
            debug_log("DEBUG: Routing to Windows MIDI backend")
            self._send_windows_midi_note(note, velocity, channel, duration)
            return
        # Otherwise, try mido backend
        if HAS_MIDI_MIDO:
            try:
                self._send_mido_note(note, velocity, channel, duration)
                return
            except Exception as e:
                debug_log(f"MIDO send error: {e}")
                return
        debug_log("DEBUG: No suitable MIDI backend available")

    def _get_osc_client(self, ip: str, port: int):
        key = (ip, int(port))
        cli = self._osc_clients.get(key)
        if cli is not None:
            return cli
        try:
            from pythonosc.udp_client import SimpleUDPClient
            cli = SimpleUDPClient(ip, int(port))
            self._osc_clients[key] = cli
            return cli
        except Exception as e:
            try:
                debug_log(f"ERROR: python-osc client unavailable: {e}")
            except Exception:
                pass
            return None

    def _get_osc_socket(self, ip: str, port: int):
        """Get or create a UDP socket bound to the configured OSC interface for a target."""
        key = (self.osc_network_interface if hasattr(self, 'osc_network_interface') else '0.0.0.0', ip, int(port))
        sock = self._osc_sockets.get(key)
        if sock:
            return sock
        try:
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            # Bind to selected interface (0.0.0.0 for any)
            try:
                s.bind((key[0], 0))
            except Exception:
                # Fallback to default
                pass
            self._osc_sockets[key] = s
            return s
        except Exception:
            return None

    def _send_osc(self, ip: str, port: int, address: str, args: list):
        # Normalize args and build display message
        payload = args if isinstance(args, list) else ([args] if args is not None else [])
        arg_text = " ".join(str(a) for a in payload) if payload else ""
        msg_text = f"{address} {arg_text}".strip()
        # Always flash indicator and update last message on main thread
        try:
            self.root.after(0, lambda: self._flash_osc_activity(msg_text))
        except Exception:
            pass
        # Attempt to send via socket bound to selected interface; build OSC datagram manually if python-osc is missing
        def _encode_osc(address_str: str, values: list) -> bytes:
            # Minimal OSC encoder: address + type tag string + arguments, all 4-byte padded
            def _pad(b: bytes) -> bytes:
                pad = (4 - (len(b) % 4)) % 4
                return b + (b"\x00" * pad)
            # address
            addr_b = _pad(address_str.encode('ascii') + b"\x00")
            # build typetags and args
            tags = ','
            arg_bytes = b''
            import struct
            for v in values:
                if isinstance(v, bool):
                    # no native bool in OSC, map to int
                    tags += 'i'; arg_bytes += struct.pack('>i', 1 if v else 0)
                elif isinstance(v, int):
                    tags += 'i'; arg_bytes += struct.pack('>i', int(v))
                elif isinstance(v, float):
                    tags += 'f'; arg_bytes += struct.pack('>f', float(v))
                elif isinstance(v, (bytes, bytearray)):
                    tags += 'b'; arg_bytes += _pad(bytes(v))
                else:
                    s = str(v)
                    tags += 's'; arg_bytes += _pad(s.encode('utf-8') + b"\x00")
            tag_b = _pad(tags.encode('ascii') + b"\x00")
            return addr_b + tag_b + arg_bytes
        try:
            sock = self._get_osc_socket(ip, port)
            if sock:
                try:
                    # Try python-osc for robustness; fall back to manual encoding
                    try:
                        from pythonosc.osc_message_builder import OscMessageBuilder
                        b = OscMessageBuilder(address=address)
                        for a in payload:
                            b.add_arg(a)
                        data = b.build().dgram
                    except Exception:
                        data = _encode_osc(address, payload)
                    sock.sendto(data, (ip, int(port)))
                    debug_log(f"DEBUG: OSC sent via socket {getattr(self,'osc_network_interface','0.0.0.0')} -> {ip}:{port} {address} {payload}")
                    return
                except Exception as e:
                    debug_log(f"ERROR: OSC socket send failed: {e}")
        except Exception:
            pass
        # Fallback to python-osc client
        try:
            cli = self._get_osc_client(ip, port)
            if cli:
                cli.send_message(address, payload)
                debug_log(f"DEBUG: OSC sent via client {ip}:{port} {address} {payload}")
        except Exception as e:
            try:
                debug_log(f"ERROR: OSC send error to {ip}:{port} {address} {args}: {e}")
            except Exception:
                pass
    
    # === OSC Listener (incoming) ===
    def _osc_log_line(self, text: str):
        """Buffer OSC log lines and flush in batches for UI responsiveness."""
        try:
            ts = __import__("datetime").datetime.now().strftime("%H:%M:%S")
            line = f"[{ts}] {text}\n"
            # Buffer line
            self._osc_log_buffer.append(line)
            # Schedule a flush if not already scheduled
            if self._osc_log_flush_id is None:
                try:
                    self._osc_log_flush_id = self.root.after(50, self._flush_osc_log)
                except Exception:
                    # Fallback: flush immediately if scheduling fails
                    self._flush_osc_log()
        except Exception:
            pass

    def _flush_osc_log(self):
        buf = getattr(self, "_osc_log_buffer", None)
        if not buf:
            self._osc_log_flush_id = None
            return
        try:
            if hasattr(self, 'osc_log_text') and self.osc_log_text and str(self.osc_log_text) != ".!text":
                # Trim if too many lines
                try:
                    cur_lines = int(self.osc_log_text.index('end-1c').split('.')[0])
                except Exception:
                    cur_lines = 0
                if cur_lines > int(getattr(self, 'osc_log_max_lines', 1000)):
                    try:
                        self.osc_log_text.delete('1.0', '101.0')
                    except Exception:
                        pass
                try:
                    self.osc_log_text.insert('end', ''.join(buf))
                    self.osc_log_text.see('end')
                except Exception:
                    pass
        finally:
            try:
                buf.clear()
            except Exception:
                pass
            self._osc_log_flush_id = None

    def _on_osc_message(self, address, *args):
        # Support optional sender (ip, port) tuple as first arg when dispatcher passes reply address
        sender_ip = None
        sender_port = None
        try:
            if args and isinstance(args[0], tuple) and len(args[0]) == 2:
                try:
                    sender_ip = str(args[0][0])
                    sender_port = int(args[0][1])
                except Exception:
                    sender_ip, sender_port = None, None
                args = args[1:]
        except Exception:
            sender_ip = None
            sender_port = None
        try:
            prefix = f"{sender_ip}:{sender_port} " if sender_ip else ""
            msg_text = prefix + (f"{address} " + " ".join(str(a) for a in args) if args else f"{address}")
        except Exception:
            msg_text = (f"{sender_ip} " if sender_ip else "") + str(address)
        try:
            # flash activity and append to log on UI thread
            self.root.after(0, lambda: self._flash_osc_activity(msg_text))
            self.root.after(0, lambda: self._osc_log_line(msg_text))
        except Exception:
            pass

    def _on_osc_play(self, address, *args):
        # Route-level logging is handled by dispatcher wrapper when available
        if not getattr(self, '_osc_already_logged', False):
            try:
                self.root.after(0, lambda: self._on_osc_message(address, *args))
            except Exception:
                pass
        try:
            # Execute on UI thread
            self.root.after(0, self._play)
        except Exception:
            pass

    def _on_osc_stop(self, address, *args):
        if not getattr(self, '_osc_already_logged', False):
            try:
                self.root.after(0, lambda: self._on_osc_message(address, *args))
            except Exception:
                pass
        try:
            # Execute on UI thread
            self.root.after(0, self._stop)
        except Exception:
            pass

    def _on_osc_pause(self, address, *args):
        if not getattr(self, '_osc_already_logged', False):
            try:
                self.root.after(0, lambda: self._on_osc_message(address, *args))
            except Exception:
                pass
        def _do_pause():
            try:
                # Force user-initiated pause to bypass protection guard
                self._user_initiated_pause = True
            except Exception:
                pass
            try:
                self._pause()
            except Exception:
                pass
            try:
                self._user_initiated_pause = False
            except Exception:
                pass
        try:
            self.root.after(0, _do_pause)
        except Exception:
            pass

    def _on_osc_rewind(self, address, *args):
        if not getattr(self, '_osc_already_logged', False):
            try:
                self.root.after(0, lambda: self._on_osc_message(address, *args))
            except Exception:
                pass
        try:
            self.root.after(0, self._rewind)
        except Exception:
            pass

    def _on_osc_playhead_set(self, address, *args):
        # Accept seconds (float/int) or HH:MM:SS[.mmm] string
        try:
            if not args:
                return
            val = args[0]
            new_pos = None
            try:
                if isinstance(val, (int, float)):
                    new_pos = float(val)
                else:
                    s = str(val).strip()
                    try:
                        new_pos = float(s)
                    except Exception:
                        parts = s.split(":")
                        if 1 <= len(parts) <= 3:
                            parts = [p.strip() for p in parts]
                            while len(parts) < 3:
                                parts.insert(0, "0")
                            h, m, sec = parts
                            h = int(h); m = int(m); sec = float(sec)
                            new_pos = max(0.0, h*3600 + m*60 + sec)
            except Exception:
                new_pos = None
            if new_pos is None:
                return
            # Clamp
            try:
                smpte_max = 0.0
                if getattr(self, 'smpte_markers', []):
                    smpte_max = max((mk.get('t', 0.0) + float(mk.get('duration', 0.0)) for mk in self.smpte_markers), default=0.0)
            except Exception:
                smpte_max = 0.0
            try:
                tl_max = max((evt.get("t", 0) for evt in self.timeline_data), default=0) if self.timeline_data else 0.0
            except Exception:
                tl_max = 0.0
            try:
                aud_max = float(self.audio_duration) if getattr(self, 'audio_duration', None) else 0.0
            except Exception:
                aud_max = 0.0
            max_end = max(aud_max, tl_max, smpte_max)
            clamped = max(0.0, min(float(new_pos), max_end if max_end > 0 else float(new_pos)))
            def _apply_seek():
                try:
                    self.playhead_pos = clamped
                    self.waveform_cached = False
                    self._update_canvas_view()
                except Exception:
                    pass
                # If currently playing, resync audio device without toggling global play state
                try:
                    if self.is_playing:
                        self._stop_audio()
                        if self.audio_file:
                            self._play_audio()
                except Exception:
                    pass
            # Log and apply on UI thread
            if not getattr(self, '_osc_already_logged', False):
                try:
                    self.root.after(0, lambda: self._on_osc_message(address, *args))
                except Exception:
                    pass
            try:
                self.root.after(0, _apply_seek)
            except Exception:
                pass
        except Exception:
            pass

    def _on_osc_seek_play(self, address, *args):
        # Seek to position then play from there
        try:
            def _after_seek_then_play():
                try:
                    # If not playing, start; if playing, resync audio
                    if not self.is_playing:
                        self._play()
                    else:
                        self._stop_audio()
                        if self.audio_file:
                            self._play_audio()
                    self._update_canvas_view()
                except Exception:
                    pass
            # Reuse set handler to compute and apply position
            self._on_osc_playhead_set(address, *args)
            # Schedule play after seek
            self.root.after(50, _after_seek_then_play)
        except Exception:
            pass

    def _on_osc_load(self, address, *args):
        # Load a timeline file via OSC: first argument is filename (no autoplay)
        try:
            # Log the incoming command (if not already logged by wrapper)
            if not getattr(self, '_osc_already_logged', False):
                try:
                    self.root.after(0, lambda: self._on_osc_message(address, *args))
                except Exception:
                    pass
            if not args:
                try:
                    self.root.after(0, lambda: self._show_status("OSC load: missing filename"))
                except Exception:
                    pass
                return
            raw = args[0]
            try:
                fname = str(raw).strip()
            except Exception:
                fname = ""
            if not fname:
                try:
                    self.root.after(0, lambda: self._show_status("OSC load: empty filename"))
                except Exception:
                    pass
                return
            import os, sys
            # Expand user and normalize
            cand = os.path.normpath(os.path.expanduser(fname))
            paths_to_try = []
            # Absolute given
            if os.path.isabs(cand):
                paths_to_try.append(cand)
            else:
                # 1) current working dir
                paths_to_try.append(os.path.normpath(os.path.join(os.getcwd(), cand)))
                # 2) folder of last_opened_timeline, if available
                try:
                    last_path = None
                    if isinstance(getattr(self, 'settings', None), dict):
                        last_path = self.settings.get('last_opened_timeline')
                    if last_path:
                        base_dir = os.path.dirname(last_path)
                        if base_dir:
                            paths_to_try.append(os.path.normpath(os.path.join(base_dir, cand)))
                except Exception:
                    pass
                # 3) application directory
                try:
                    app_dir = os.path.dirname(os.path.abspath(sys.argv[0]))
                    paths_to_try.append(os.path.normpath(os.path.join(app_dir, cand)))
                except Exception:
                    pass
            # Optional: try adding .timeline if no extension
            final_path = None
            for p in paths_to_try:
                if os.path.exists(p):
                    final_path = p; break
                rootp, extp = os.path.splitext(p)
                if extp == "":
                    pt = rootp + ".timeline"
                    if os.path.exists(pt):
                        final_path = pt; break
            if final_path is None:
                try:
                    self.root.after(0, lambda: self._show_status(f"OSC load failed: not found: {fname}"))
                except Exception:
                    pass
                return
            def _do_load():
                ok = False
                try:
                    ok = bool(self._load_timeline_path(final_path, show_error=False, remember=True))
                except Exception:
                    ok = False
                try:
                    if ok:
                        name = os.path.basename(final_path)
                        self._show_status(f"Loaded {name}")
                    else:
                        self._show_status(f"OSC load failed: {final_path}")
                except Exception:
                    pass
            try:
                self.root.after(0, _do_load)
            except Exception:
                _do_load()
        except Exception:
            pass

    def _on_osc_autoplay(self, address, *args):
        # Load a timeline file then automatically start playback
        try:
            # Log the incoming command (if not already logged by wrapper)
            if not getattr(self, '_osc_already_logged', False):
                try:
                    self.root.after(0, lambda: self._on_osc_message(address, *args))
                except Exception:
                    pass
            # Ensure any current playback is fully stopped before switching files
            try:
                self.root.after(0, self._stop)
            except Exception:
                pass
            if not args:
                try:
                    self.root.after(0, lambda: self._show_status("OSC autoplay: missing filename"))
                except Exception:
                    pass
                return
            raw = args[0]
            try:
                fname = str(raw).strip()
            except Exception:
                fname = ""
            if not fname:
                try:
                    self.root.after(0, lambda: self._show_status("OSC autoplay: empty filename"))
                except Exception:
                    pass
                return
            import os, sys
            cand = os.path.normpath(os.path.expanduser(fname))
            paths_to_try = []
            if os.path.isabs(cand):
                paths_to_try.append(cand)
            else:
                paths_to_try.append(os.path.normpath(os.path.join(os.getcwd(), cand)))
                try:
                    last_path = None
                    if isinstance(getattr(self, 'settings', None), dict):
                        last_path = self.settings.get('last_opened_timeline')
                    if last_path:
                        base_dir = os.path.dirname(last_path)
                        if base_dir:
                            paths_to_try.append(os.path.normpath(os.path.join(base_dir, cand)))
                except Exception:
                    pass
                try:
                    app_dir = os.path.dirname(os.path.abspath(sys.argv[0]))
                    paths_to_try.append(os.path.normpath(os.path.join(app_dir, cand)))
                except Exception:
                    pass
            final_path = None
            for p in paths_to_try:
                if os.path.exists(p):
                    final_path = p; break
                rootp, extp = os.path.splitext(p)
                if extp == "":
                    pt = rootp + ".timeline"
                    if os.path.exists(pt):
                        final_path = pt; break
            if final_path is None:
                try:
                    self.root.after(0, lambda: self._show_status(f"OSC autoplay failed: not found: {fname}"))
                except Exception:
                    pass
                return
            def _do_load_and_play():
                ok = False
                try:
                    ok = bool(self._load_timeline_path(final_path, show_error=False, remember=True))
                except Exception:
                    ok = False
                try:
                    if ok:
                        name = os.path.basename(final_path)
                        self._show_status(f"Loaded {name} (autoplay)")
                        # Ensure new playback starts from the beginning of the newly loaded track
                        try:
                            self.playhead_pos = 0.0
                            self.waveform_cached = False
                            # Move view to start
                            if hasattr(self, 'canvas') and self.canvas:
                                try:
                                    self.canvas.xview_moveto(0)
                                except Exception:
                                    pass
                            # Redraw now to reflect reset position
                            self._update_canvas_view()
                        except Exception:
                            pass
                        try:
                            self.root.after(50, self._play)
                        except Exception:
                            pass
                    else:
                        self._show_status(f"OSC autoplay failed: {final_path}")
                except Exception:
                    pass
            # Give the UI a brief moment to process the stop before loading
            try:
                self.root.after(75, _do_load_and_play)
            except Exception:
                _do_load_and_play()
        except Exception:
            pass

    def _start_osc_listener(self):
        if getattr(self, '_osc_server', None) is not None:
            return
        try:
            from pythonosc.dispatcher import Dispatcher
            from pythonosc.osc_server import ThreadingOSCUDPServer
        except Exception as e:
            try:
                messagebox.showerror("OSC Listener", f"python-osc not available: {e}")
            except Exception:
                pass
            return
        try:
            disp = Dispatcher()
            try:
                # Default handler for any address, include sender reply address if supported
                disp.set_default_handler(lambda addr, reply, *a: self._on_osc_message(addr, reply, *a), needs_reply_address=True)
            except Exception:
                # Fallback attempts without reply address
                try:
                    disp.set_default_handler(lambda addr, *a: self._on_osc_message(addr, *a))
                except Exception:
                    # Last resort: wildcard map
                    try:
                        disp.map("/*", lambda addr, reply, *a: self._on_osc_message(addr, reply, *a), needs_reply_address=True)
                    except Exception:
                        disp.map("/*", lambda addr, *a: self._on_osc_message(addr, *a))
            # Route specific commands to player controls
            try:
                # Wrap each to log once with sender IP if available, then call handler
                def _wrap(handler):
                    def _h(addr, *a):
                        # No reply address provided (older python-osc); let handler log itself
                        return handler(addr, *a)
                    def _h_with_reply(addr, reply, *a):
                        try:
                            self._osc_already_logged = True
                            self._on_osc_message(addr, reply, *a)
                        except Exception:
                            pass
                        try:
                            return handler(addr, *a)
                        finally:
                            try:
                                self._osc_already_logged = False
                            except Exception:
                                pass
                    return _h, _h_with_reply
                play_h, play_hr = _wrap(self._on_osc_play)
                stop_h, stop_hr = _wrap(self._on_osc_stop)
                pause_h, pause_hr = _wrap(self._on_osc_pause)
                rewind_h, rewind_hr = _wrap(self._on_osc_rewind)
                set_h, set_hr = _wrap(self._on_osc_playhead_set)
                seek_h, seek_hr = _wrap(self._on_osc_seek_play)
                load_h, load_hr = _wrap(self._on_osc_load)
                autoplay_h, autoplay_hr = _wrap(self._on_osc_autoplay)
                # Try mapping with reply address support first
                try:
                    disp.map("/timeline/player/play", play_hr, needs_reply_address=True)
                    disp.map("/timeline/player/stop", stop_hr, needs_reply_address=True)
                    disp.map("/timeline/player/pause", pause_hr, needs_reply_address=True)
                    disp.map("/timeline/player/rewind", rewind_hr, needs_reply_address=True)
                    disp.map("/timeline/playhead/set", set_hr, needs_reply_address=True)
                    disp.map("/timeline/player/seek_play", seek_hr, needs_reply_address=True)
                    disp.map("/timeline/player/load", load_hr, needs_reply_address=True)
                    disp.map("/timeline/player/autoplay", autoplay_hr, needs_reply_address=True)
                except Exception:
                    # Fallback: map without reply address
                    disp.map("/timeline/player/play", play_h)
                    disp.map("/timeline/player/stop", stop_h)
                    disp.map("/timeline/player/pause", pause_h)
                    disp.map("/timeline/player/rewind", rewind_h)
                    disp.map("/timeline/playhead/set", set_h)
                    disp.map("/timeline/player/seek_play", seek_h)
                    disp.map("/timeline/player/load", load_h)
                    disp.map("/timeline/player/autoplay", autoplay_h)
            except Exception:
                pass
            bind_ip = str(getattr(self, 'osc_listener_bind', getattr(self, 'osc_network_interface', '0.0.0.0')))
            port = int(getattr(self, 'osc_listener_port', 8000))
            server = None
            try:
                server = ThreadingOSCUDPServer((bind_ip, port), disp)
                # Enable socket reuse to prevent "address already in use" errors
                server.socket.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            except OSError as oe:
                # Try fallback to 0.0.0.0 if specific IP fails
                if bind_ip != '0.0.0.0':
                    try:
                        server = ThreadingOSCUDPServer(('0.0.0.0', port), disp)
                        server.socket.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
                        bind_ip = '0.0.0.0'  # Update for status message
                        debug_log(f"OSC: Fell back to 0.0.0.0:{port}")
                    except OSError:
                        pass
                
                if server is None:
                    try:
                        self._show_status(f"OSC bind failed {bind_ip}:{port}")
                    except Exception:
                        pass
                    try:
                        debug_log(f"OSC listener bind failed: {bind_ip}:{port} - {oe}")
                    except Exception:
                        pass
                    return
            self._osc_server = server
            def _serve():
                try:
                    # Use a short poll interval so shutdown is responsive
                    server.serve_forever(poll_interval=0.1)
                except Exception:
                    pass
            t = threading.Thread(target=_serve, daemon=True)
            self._osc_server_thread = t
            t.start()
            try:
                self._show_status(f"OSC listening on {bind_ip}:{port}")
            except Exception:
                pass
        except Exception as e:
            try:
                debug_log(f"OSC listener start error: {e}")
            except Exception:
                pass

    def _stop_osc_listener(self, wait_for_shutdown=False):
        """Stop OSC listener. Set wait_for_shutdown=True during app exit to ensure port is released."""
        try:
            srv = getattr(self, '_osc_server', None)
            thr = getattr(self, '_osc_server_thread', None)
            # Clear references first to avoid re-entrancy
            self._osc_server = None
            self._osc_server_thread = None
            if srv is not None:
                if wait_for_shutdown:
                    # Synchronous shutdown during exit to ensure port is released
                    try:
                        srv.shutdown()
                    except Exception:
                        pass
                    try:
                        srv.server_close()
                    except Exception:
                        pass
                    # Wait for thread to finish with timeout
                    if thr and thr.is_alive():
                        try:
                            thr.join(timeout=1.0)
                        except Exception:
                            pass
                else:
                    # Async shutdown during normal operation to avoid UI freeze
                    def _do_stop():
                        try:
                            try:
                                srv.shutdown()
                            except Exception:
                                pass
                            try:
                                srv.server_close()
                            except Exception:
                                pass
                        except Exception:
                            pass
                    try:
                        threading.Thread(target=_do_stop, daemon=True).start()
                    except Exception:
                        # Fallback inline without blocking
                        try:
                            srv.shutdown()
                        except Exception:
                            pass
                        try:
                            srv.server_close()
                        except Exception:
                            pass
            # Do NOT join the server thread on the UI thread during normal ops to avoid freezes
        except Exception:
            pass

    def _ensure_osc_listener_running(self):
        try:
            enabled = bool(getattr(self, 'osc_listener_enabled', False))
            if enabled:
                if getattr(self, '_osc_server', None) is None:
                    self._start_osc_listener()
            else:
                if getattr(self, '_osc_server', None) is not None:
                    self._stop_osc_listener()
        except Exception:
            pass
    
    def _send_windows_midi_note(self, note, velocity, channel, duration):
        """Send MIDI note using Windows native API."""
        try:
            # Extract device ID from port name "[0] Device Name"
            device_id = int(self.midi_output_port.split("]")[0].strip("["))
            debug_log(f"DEBUG: Windows MIDI device_id={device_id} from '{self.midi_output_port}'")
            
            winmm = ctypes.windll.winmm
            
            # If a handle exists but for a different device, close it
            try:
                if self.windows_midi_handle is not None:
                    # No direct way to query device id from handle; conservatively reset on port change
                    # Close existing handle to avoid stale device state
                    winmm.midiOutReset(self.windows_midi_handle)
                    winmm.midiOutClose(self.windows_midi_handle)
                    self.windows_midi_handle = None
                    debug_log("DEBUG: Closed previous Windows MIDI handle")
            except Exception as e:
                debug_log(f"DEBUG: Error closing previous MIDI handle: {e}")

            # Open device if not already open
            if self.windows_midi_handle is None:
                handle = ctypes.c_void_p()
                result = winmm.midiOutOpen(ctypes.byref(handle), device_id, 0, 0, 0)
                if result != 0:
                    debug_log(f"ERROR: Failed to open Windows MIDI device {device_id}, code={result}")
                    return
                self.windows_midi_handle = handle
                debug_log(f"DEBUG: Windows MIDI opened, handle={handle}")
            
            # Create MIDI note on message
            status = 0x90 + (channel - 1)  # note on
            msg_on = status | (note << 8) | (velocity << 16)
            rc = winmm.midiOutShortMsg(self.windows_midi_handle, msg_on)
            debug_log(f"DEBUG: midiOutShortMsg(note_on) rc={rc}")
            if rc == 0:
                self._show_status(f"MIDI note_on {note} ch {channel} via Windows")
            
            # Schedule note off
            def send_note_off():
                try:
                    if self.windows_midi_handle:
                        status_off = 0x80 + (channel - 1)  # note off
                        msg_off = status_off | (note << 8) | (0 << 16)
                        rc2 = winmm.midiOutShortMsg(self.windows_midi_handle, msg_off)
                        debug_log(f"DEBUG: midiOutShortMsg(note_off) rc={rc2}")
                except:
                    pass
            
            timer = threading.Timer(duration, send_note_off)
            timer.daemon = True
            timer.start()
        except Exception as e:
            debug_log(f"Windows MIDI send error: {e}")

    def _get_mido_midi_devices(self):
        """List MIDI outputs via mido (CoreMIDI on macOS)."""
        if not HAS_MIDI_MIDO:
            return []
        try:
            return list(mido.get_output_names())
        except Exception as e:
            debug_log(f"MIDO list error: {e}")
            return []

    def _send_mido_note(self, note, velocity, channel, duration):
        """Send a MIDI note via mido to the selected output port."""
        if not HAS_MIDI_MIDO or not self.midi_output_port or self.midi_output_port == "None":
            return
        try:
            # mido uses 0-based channels
            ch = max(0, int(channel) - 1)
        except Exception:
            ch = 0
        try:
            port_name = str(self.midi_output_port)
            out = mido.open_output(port_name)
        except Exception as e:
            raise RuntimeError(f"open_output failed for '{self.midi_output_port}': {e}")
        try:
            on = mido.Message('note_on', note=int(note), velocity=int(velocity), channel=ch)
            out.send(on)
            self._show_status(f"MIDI note_on {note} ch {channel} via mido")
        except Exception as e:
            try:
                out.close()
            except Exception:
                pass
            raise
        # Schedule note off
        def _note_off():
            try:
                off = mido.Message('note_off', note=int(note), velocity=0, channel=ch)
                out.send(off)
            except Exception:
                pass
            try:
                out.close()
            except Exception:
                pass
        t = threading.Timer(float(duration), _note_off)
        t.daemon = True
        t.start()
    
    def _on_exit(self):
        """Clean up and exit application."""
        try:
            if not self._maybe_save_on_exit():
                return
        except Exception:
            pass
        # Stop OSC listener with synchronous cleanup to release port
        try:
            self._stop_osc_listener(wait_for_shutdown=True)
        except Exception:
            pass
        # Stop SMPTE listener
        try:
            self._stop_smpte_listener()
        except Exception:
            pass
        # Close MIDI port if open
        if self.midi_port:
            try:
                self.midi_port.close()
            except:
                pass
        
        # Close Windows MIDI handle if open
        if hasattr(self, 'windows_midi_handle') and self.windows_midi_handle:
            try:
                winmm = ctypes.windll.winmm
                winmm.midiOutClose(self.windows_midi_handle)
            except:
                pass
        
        # Close MIDI Clock handle if open
        if hasattr(self, '_midi_clock_handle') and self._midi_clock_handle:
            try:
                winmm = ctypes.windll.winmm
                winmm.midiOutClose(self._midi_clock_handle)
            except:
                pass
        
        # Log app exit
        try:
            debug_log("APP EXIT: Timeline GUI closing")
            ts = __import__("datetime").datetime.now().astimezone().isoformat()
            line = f"{ts} APP EXIT\n"
            try:
                with open(_VERBOSE_FILE, "a", encoding="utf-8", errors="replace") as df:
                    df.write(line)
            except Exception:
                pass
        except Exception:
            pass
        self.root.quit()
    
    def _open_settings(self, tab_name: str = None):
        """Open settings window.
        
        Args:
            tab_name: Optional tab to select on open. One of: 'network', 'audio', 
                      'midi', 'midi_output', 'timecode', 'osc', 'video', 'appearance'
        """
        import socket
        import sounddevice as sd
        
        # Set dialog flag to suppress hotkeys
        self._dialog_open = True
        
        def on_close():
            self._dialog_open = False
            settings_win.destroy()
        
        settings_win = tk.Toplevel(self.root)
        settings_win.title("Settings - Network, Audio, MIDI & Timecode")
        # Allow resizing to avoid controls being cut off
        settings_win.resizable(True, True)
        try:
            settings_win.geometry("900x700")
        except Exception:
            pass
        settings_win.protocol("WM_DELETE_WINDOW", on_close)
        
        # Use a tabbed preferences layout to reduce crowding
        try:
            settings_win.configure(bg=getattr(self, "_c_panel_bg", "#ffffff"))
        except Exception:
            pass
        notebook = ttk.Notebook(settings_win)
        notebook.pack(fill=tk.BOTH, expand=True, padx=6, pady=6)

        # Helper to create scrollable tab
        def _make_scrollable_tab():
            tab_outer = ttk.Frame(notebook, style="Panel.TFrame")
            canvas = tk.Canvas(tab_outer, bg=getattr(self, "_c_panel_bg", "#ffffff"), highlightthickness=0)
            scrollbar = ttk.Scrollbar(tab_outer, orient="vertical", command=canvas.yview)
            tab_inner = ttk.Frame(canvas, style="Panel.TFrame")
            tab_inner.bind("<Configure>", lambda e: canvas.configure(scrollregion=canvas.bbox("all")))
            canvas.create_window((0, 0), window=tab_inner, anchor="nw")
            canvas.configure(yscrollcommand=scrollbar.set)
            canvas.pack(side="left", fill="both", expand=True)
            scrollbar.pack(side="right", fill="y")
            # Enable mousewheel scrolling
            def _on_mousewheel(event):
                try:
                    canvas.yview_scroll(int(-1*(event.delta/120)), "units")
                except Exception:
                    pass
            canvas.bind_all("<MouseWheel>", _on_mousewheel)
            return tab_outer, tab_inner

        # Create tabs with scrollbars
        net_tab_outer, net_tab = _make_scrollable_tab()
        audio_tab_outer, audio_tab = _make_scrollable_tab()
        midi_tab_outer, midi_tab = _make_scrollable_tab()
        midi_clock_tab_outer, midi_clock_tab = _make_scrollable_tab()
        smpte_tab_outer, smpte_tab = _make_scrollable_tab()
        osc_tab_outer, osc_tab = _make_scrollable_tab()
        appearance_tab_outer, appearance_tab = _make_scrollable_tab()
        video_tab_outer, video_tab = _make_scrollable_tab()
        notebook.add(net_tab_outer, text="Network")
        notebook.add(audio_tab_outer, text="Audio")
        notebook.add(midi_tab_outer, text="MIDI")
        notebook.add(midi_clock_tab_outer, text="MIDI Output")
        notebook.add(smpte_tab_outer, text="Timecode")
        notebook.add(osc_tab_outer, text="OSC")
        notebook.add(video_tab_outer, text="Video")
        notebook.add(appearance_tab_outer, text="Appearance")
        
        # Select requested tab if specified
        if tab_name:
            tab_map = {
                'network': 0, 'audio': 1, 'midi': 2, 'midi_output': 3,
                'timecode': 4, 'osc': 5, 'video': 6, 'appearance': 7
            }
            tab_idx = tab_map.get(tab_name.lower(), 0)
            try:
                notebook.select(tab_idx)
            except Exception:
                pass
        
        # Network tab - Artnet Network Interface
        left_frame = ttk.LabelFrame(net_tab, text="Artnet Network Interface", padding=10, style="Panel.TLabelframe")
        left_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=10)
        
        try:
            # Get all network interfaces
            interfaces = socket.gethostbyname_ex(socket.gethostname())[2]
            interfaces = list(set(["0.0.0.0"] + interfaces))
        except:
            interfaces = ["0.0.0.0"]
        
        network_var = tk.StringVar(value=self.network_interface)
        def _on_network_change(*_):
            try:
                new_interface = str(network_var.get())
                if new_interface != self.network_interface:
                    self.network_interface = new_interface
                    if isinstance(getattr(self, 'settings', None), dict):
                        self.settings['network_interface'] = self.network_interface
                        self._save_settings()
                    # MUST restart DMX monitor to rebind to new interface for capture
                    force_log(f"Network interface changed to {new_interface}, restarting DMX monitor...")
                    self._restart_dmx_monitor()
            except Exception as e:
                force_log(f"Network change error: {e}")
        try:
            network_var.trace_add('write', _on_network_change)
        except Exception:
            pass
        
        net_row = ttk.Frame(left_frame, style="Panel.TFrame")
        net_row.pack(fill=tk.X)
        ttk.Label(net_row, text="Interface:").pack(side=tk.LEFT, padx=(0,8))
        net_combo = ttk.Combobox(net_row, textvariable=network_var, values=interfaces, state="readonly", width=18)
        net_combo.pack(side=tk.LEFT)
        
        # Audio tab - Audio Device
        middle_frame = ttk.LabelFrame(audio_tab, text="Audio Output Device", padding=10, style="Panel.TLabelframe")
        middle_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=10)
        
        try:
            # Cache device list to avoid re-querying during active playback
            # Query devices only if not playing or cache doesn't exist
            if not hasattr(self, '_cached_audio_devices') or not self.is_playing:
                devices = sd.query_devices()
                device_names = []
                for i, device in enumerate(devices):
                    if device['max_output_channels'] > 0:  # Only output devices
                        device_names.append((i, device['name']))
                self._cached_audio_devices = device_names
            else:
                device_names = self._cached_audio_devices
        except:
            device_names = [(None, "Default")]
        
        audio_var = tk.StringVar(value=str(self.audio_device) if self.audio_device is not None else "Default")
        def _on_audio_change(*_):
            try:
                label = str(audio_var.get())
                # Map label back to device id using audio_map if present
                dev_id = None
                try:
                    dev_id = audio_map.get(label, None)
                except Exception:
                    # Fallback for legacy values
                    if label.lower() in ("none", "default"):
                        dev_id = None
                    else:
                        try:
                            dev_id = int(label)
                        except Exception:
                            dev_id = None
                self.audio_device = dev_id
                if isinstance(getattr(self, 'settings', None), dict):
                    self.settings['audio_device'] = self.audio_device
                    self._save_settings()
                # If main audio stream is active, restart it on the new device
                try:
                    if getattr(self, '_main_audio_stream', None):
                        self._stop_audio()
                        if self.audio_file and self.is_playing:
                            self._play_audio()
                except Exception:
                    pass
            except Exception:
                pass
        try:
            audio_var.trace_add('write', _on_audio_change)
        except Exception:
            pass
        
        # Use a compact combobox for audio device selection
        audio_map = {"Default": None}
        audio_items = ["Default"]
        for dev_id, dev_name in device_names:
            label = f"[{dev_id}] {dev_name}"
            audio_map[label] = dev_id
            audio_items.append(label)

        # Determine current selection label
        try:
            if self.audio_device is None:
                audio_var.set("Default")
            else:
                current_label = None
                for lbl, idx in audio_map.items():
                    if idx == self.audio_device:
                        current_label = lbl
                        break
                audio_var.set(current_label or "Default")
        except Exception:
            pass

        audio_row = ttk.Frame(middle_frame, style="Panel.TFrame")
        audio_row.pack(fill=tk.X)
        ttk.Label(audio_row, text="Output Device:").pack(side=tk.LEFT, padx=(0,8))
        audio_combo = ttk.Combobox(audio_row, textvariable=audio_var, values=audio_items, state="readonly", width=42)
        audio_combo.pack(side=tk.LEFT, fill=tk.X, expand=True)
        
        # DMX/Audio Sync Offset - compensate for audio latency
        sync_frame = ttk.LabelFrame(audio_tab, text="DMX/Audio Sync", padding=10, style="Panel.TLabelframe")
        sync_frame.pack(fill=tk.X, padx=10, pady=10)
        
        sync_offset = self.settings.get('dmx_audio_sync_offset', 0.05)
        sync_var = tk.DoubleVar(value=sync_offset * 1000)  # Convert to ms for display
        
        sync_row = ttk.Frame(sync_frame, style="Panel.TFrame")
        sync_row.pack(fill=tk.X, pady=5)
        ttk.Label(sync_row, text="Audio Latency Compensation:").pack(side=tk.LEFT, padx=(0,8))
        
        sync_value_label = ttk.Label(sync_row, text=f"{sync_offset*1000:.0f} ms")
        sync_value_label.pack(side=tk.RIGHT, padx=(8,0))
        
        def _on_sync_change(val):
            try:
                ms = float(val)
                self.settings['dmx_audio_sync_offset'] = ms / 1000.0  # Convert back to seconds
                sync_value_label.config(text=f"{ms:.0f} ms")
                self._save_settings()
            except Exception:
                pass
        
        sync_scale = ttk.Scale(sync_row, from_=0, to=1000, variable=sync_var, 
                               orient=tk.HORIZONTAL, command=_on_sync_change)
        sync_scale.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=5)
        
        ttk.Label(sync_frame, text="Adjust if lights are out of sync with audio.\n"
                  "Increase if lights are BEHIND music, decrease if lights are AHEAD.",
                  foreground="#666666").pack(anchor="w", pady=(5,0))
        
        # MIDI tab - MIDI Output Device
        right_frame = ttk.LabelFrame(midi_tab, text="MIDI Output Device", padding=10, style="Panel.TLabelframe")
        right_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=10)
        
        midi_error = None
        midi_outputs = []
        
        # Show current status at top
        try:
            status_bg = getattr(self, "_c_panel_dark", "#e0e0e0")
            status_frame = tk.Frame(right_frame, bg=status_bg, highlightbackground=getattr(self, "_c_muted", "#888888"), highlightthickness=1, bd=0)
        except Exception:
            status_frame = tk.Frame(right_frame, bg="lightyellow", relief=tk.SOLID, bd=1)
        status_frame.pack(fill=tk.X, pady=(0, 10), padx=2)
        
        # Try Windows native MIDI first, then mido
        debug_log(f"DEBUG: HAS_WINDOWS_MIDI = {HAS_WINDOWS_MIDI}, HAS_MIDI_MIDO = {HAS_MIDI_MIDO}")
        if HAS_WINDOWS_MIDI:
            try:
                midi_outputs = self._get_windows_midi_devices()
                debug_log(f"DEBUG: Windows MIDI devices found: {midi_outputs}")
                if len(midi_outputs) > 0:
                    status_text = f"✓ Found {len(midi_outputs)} MIDI device(s) (Windows)"
                    status_color = "green"
                else:
                    status_text = "✓ Windows MIDI ready (no devices connected)"
                    status_color = "orange"
            except Exception as e:
                midi_error = str(e)
                debug_log(f"DEBUG: Windows MIDI error: {e}")
                status_text = "✗ Windows MIDI error"
                status_color = "red"
        elif HAS_MIDI_MIDO:
            try:
                midi_outputs = self._get_mido_midi_devices()
                if len(midi_outputs) > 0:
                    status_text = f"✓ Found {len(midi_outputs)} MIDI device(s) (mido)"
                    status_color = "green"
                else:
                    status_text = "✓ mido ready (no devices connected)"
                    status_color = "orange"
            except Exception as e:
                midi_error = str(e)
                status_text = "✗ mido MIDI error"
                status_color = "red"
        else:
            status_text = "✗ MIDI not available"
            status_color = "red"
        
        ttk.Label(status_frame, text=status_text, foreground=status_color, font=("Arial", 9, "bold")).pack(pady=5)
        
        # Debug output
        debug_log(f"Settings Dialog - has_midi: {self.has_midi}, midi_error: {midi_error}, midi_outputs: {len(midi_outputs)}")
        debug_log(f"MIDI device list: {midi_outputs}")
        
        # Show detected devices or instructions
        if not self.has_midi:
            ttk.Label(right_frame, text="Install MIDI support:", foreground="gray").pack(anchor="w", pady=2)
            if sys.platform == "darwin":
                ttk.Label(right_frame, text="pip install mido python-rtmidi", foreground="blue", font=("Courier", 8)).pack(anchor="w", padx=10, pady=2)
            else:
                ttk.Label(right_frame, text="pip install mido", foreground="blue", font=("Courier", 8)).pack(anchor="w", padx=10, pady=2)
        elif midi_error and "rtmidi" in midi_error:
            ttk.Label(right_frame, text="MIDI Backend Required:", foreground="red", font=("Arial", 9, "bold")).pack(anchor="w", pady=5)
            ttk.Label(right_frame, text="Option 1: Install loopMIDI", foreground="gray").pack(anchor="w", pady=2)
            ttk.Label(right_frame, text="(Virtual MIDI port, no compiler)", foreground="gray", font=("Arial", 7)).pack(anchor="w", padx=10)
            ttk.Label(right_frame, text="Option 2: Install python-rtmidi", foreground="gray").pack(anchor="w", pady=(5,2))
            ttk.Label(right_frame, text="(Requires C++ Build Tools)", foreground="gray", font=("Arial", 7)).pack(anchor="w", padx=10)
        elif len(midi_outputs) == 0:
            ttk.Label(right_frame, text="No MIDI Devices Connected", foreground="orange", font=("Arial", 9, "bold")).pack(anchor="w", pady=5)
            ttk.Label(right_frame, text="• Connect a USB MIDI device", foreground="gray").pack(anchor="w", pady=2)
            ttk.Label(right_frame, text="• Install loopMIDI for virtual port", foreground="gray").pack(anchor="w", pady=2)
            ttk.Label(right_frame, text="• Restart this app after connecting", foreground="gray").pack(anchor="w", pady=2)
        else:
            ttk.Label(right_frame, text="Select MIDI Output:", font=("Arial", 9, "bold")).pack(anchor="w", pady=(5, 5))
        
        # MIDI device selection
        midi_var = tk.StringVar(value=self.midi_output_port if self.midi_output_port else "None")
        def _on_midi_change(*_):
            try:
                self.midi_output_port = str(midi_var.get()) if midi_var.get() else None
                if isinstance(getattr(self, 'settings', None), dict):
                    self.settings['midi_output_port'] = self.midi_output_port
                    self._save_settings()
            except Exception:
                pass
        try:
            midi_var.trace_add('write', _on_midi_change)
        except Exception:
            pass
        
        if len(midi_outputs) > 0:
            # Compact combobox for MIDI output selection
            midi_items = ["Disable MIDI Output"] + midi_outputs
            try:
                cur = self.midi_output_port if self.midi_output_port else "Disable MIDI Output"
                if cur not in midi_items:
                    cur = "Disable MIDI Output"
                midi_var.set(cur)
            except Exception:
                pass
            midi_row = ttk.Frame(right_frame, style="Panel.TFrame")
            midi_row.pack(fill=tk.X)
            ttk.Label(midi_row, text="Output Port:").pack(side=tk.LEFT, padx=(0,8))
            midi_combo = ttk.Combobox(midi_row, textvariable=midi_var, values=midi_items, state="readonly", width=42)
            midi_combo.pack(side=tk.LEFT, fill=tk.X, expand=True)
        
        # MIDI Clock tab - MIDI Clock Sync settings
        midi_clock_frame = ttk.LabelFrame(midi_clock_tab, text="MIDI Clock Sync", padding=10, style="Panel.TLabelframe")
        midi_clock_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=10)
        
        ttk.Label(midi_clock_frame, text="Send MIDI Clock during playback (24 PPQ)").grid(row=0, column=0, columnspan=2, sticky="w", pady=(0,10))
        
        # Enable MIDI Clock checkbox
        midi_clock_enable_var = tk.BooleanVar(value=self.midi_clock_enabled)
        def _on_midi_clock_enable_change(*_):
            try:
                self.midi_clock_enabled = bool(midi_clock_enable_var.get())
                self.settings["midi_clock_enabled"] = self.midi_clock_enabled
                self._save_settings()
            except Exception:
                pass
        midi_clock_enable_var.trace_add('write', _on_midi_clock_enable_change)
        ttk.Checkbutton(midi_clock_frame, text="Enable MIDI Clock Output", variable=midi_clock_enable_var).grid(row=1, column=0, columnspan=2, sticky="w", pady=5)
        
        # MIDI Clock Device Selection
        ttk.Label(midi_clock_frame, text="Clock Output Device:").grid(row=2, column=0, sticky="w", padx=(0,6), pady=(6,0))
        
        # Get MIDI devices for clock
        midi_clock_devices = []
        if HAS_WINDOWS_MIDI:
            try:
                midi_clock_devices = self._get_windows_midi_devices()
            except Exception:
                pass
        elif HAS_MIDI_MIDO:
            try:
                midi_clock_devices = self._get_mido_midi_devices()
            except Exception:
                pass
        
        midi_clock_dev_items = ["Same as MIDI Note Output"] + midi_clock_devices
        midi_clock_dev_var = tk.StringVar(value=self.midi_clock_device if self.midi_clock_device else "Same as MIDI Note Output")
        def _on_midi_clock_dev_change(*_):
            try:
                clock_dev = str(midi_clock_dev_var.get())
                self.midi_clock_device = None if clock_dev == "Same as MIDI Note Output" else clock_dev
                self.settings["midi_clock_device"] = self.midi_clock_device
                self._save_settings()
            except Exception:
                pass
        midi_clock_dev_var.trace_add('write', _on_midi_clock_dev_change)
        midi_clock_dev_combo = ttk.Combobox(midi_clock_frame, textvariable=midi_clock_dev_var, values=midi_clock_dev_items, state="readonly", width=42)
        midi_clock_dev_combo.grid(row=2, column=1, sticky="we", pady=(6,0))
        
        # BPM Setting
        ttk.Label(midi_clock_frame, text="BPM (Tempo):").grid(row=3, column=0, sticky="w", padx=(0,6), pady=(6,0))
        midi_clock_bpm_var = tk.DoubleVar(value=self.midi_clock_bpm)
        def _on_midi_clock_bpm_change(*_):
            try:
                self.midi_clock_bpm = float(midi_clock_bpm_var.get())
                self.settings["midi_clock_bpm"] = self.midi_clock_bpm
                self._save_settings()
            except Exception:
                pass
        midi_clock_bpm_var.trace_add('write', _on_midi_clock_bpm_change)
        midi_clock_bpm_spin = ttk.Spinbox(midi_clock_frame, from_=20.0, to=300.0, textvariable=midi_clock_bpm_var, width=10, increment=1.0)
        midi_clock_bpm_spin.grid(row=3, column=1, sticky="w", pady=(6,0))
        
        # Send Transport Messages
        midi_clock_transport_var = tk.BooleanVar(value=self.midi_clock_send_transport)
        def _on_midi_clock_transport_change(*_):
            try:
                self.midi_clock_send_transport = bool(midi_clock_transport_var.get())
                self.settings["midi_clock_send_transport"] = self.midi_clock_send_transport
                self._save_settings()
            except Exception:
                pass
        midi_clock_transport_var.trace_add('write', _on_midi_clock_transport_change)
        ttk.Checkbutton(midi_clock_frame, text="Send Start/Stop/Continue messages", variable=midi_clock_transport_var).grid(row=4, column=0, columnspan=2, sticky="w", pady=(10,5))
        
        # Status indicator
        midi_clock_status_var = tk.StringVar(value="Status: Inactive")
        ttk.Label(midi_clock_frame, textvariable=midi_clock_status_var, foreground="gray").grid(row=5, column=0, columnspan=2, sticky="w", pady=(10,0))
        self.midi_clock_status_var = midi_clock_status_var

        # MIDI Timecode (MTC) OUTPUT section
        mtc_frame = ttk.LabelFrame(midi_clock_tab, text="MIDI Timecode (MTC) Output", padding=10, style="Panel.TLabelframe")
        mtc_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=10)

        # Enable MTC output
        mtc_enable_var = tk.BooleanVar(value=self.mtc_enabled)
        def _on_mtc_enable_change(*_):
            try:
                self.mtc_enabled = bool(mtc_enable_var.get())
                self.settings["mtc_enabled"] = self.mtc_enabled
                self._save_settings()
            except Exception:
                pass
        mtc_enable_var.trace_add('write', _on_mtc_enable_change)
        ttk.Checkbutton(mtc_frame, text="Enable MIDI Timecode Output", variable=mtc_enable_var).grid(row=0, column=0, columnspan=2, sticky="w", pady=(0,8))

        # Device selection (Same as MIDI Note Output or specific device)
        ttk.Label(mtc_frame, text="Output Device:").grid(row=1, column=0, sticky="w")
        mtc_devices = []
        if HAS_WINDOWS_MIDI:
            try:
                mtc_devices = self._get_windows_midi_devices()
            except Exception:
                mtc_devices = []
        elif HAS_MIDI_MIDO:
            try:
                mtc_devices = self._get_mido_midi_devices()
            except Exception:
                mtc_devices = []
        mtc_dev_items = ["Same as MIDI Note Output", "Same as MIDI Clock"] + mtc_devices
        # Handle special values for display
        mtc_display_value = "Same as MIDI Note Output"
        if self.mtc_device == "__midi_clock__":
            mtc_display_value = "Same as MIDI Clock"
        elif self.mtc_device:
            mtc_display_value = self.mtc_device
        mtc_dev_var = tk.StringVar(value=mtc_display_value)
        def _on_mtc_dev_change(*_):
            try:
                dev = str(mtc_dev_var.get())
                if dev == "Same as MIDI Note Output":
                    self.mtc_device = None
                elif dev == "Same as MIDI Clock":
                    self.mtc_device = "__midi_clock__"
                else:
                    self.mtc_device = dev
                self.settings["mtc_device"] = self.mtc_device
                self._save_settings()
            except Exception:
                pass
        mtc_dev_var.trace_add('write', _on_mtc_dev_change)
        mtc_dev_combo = ttk.Combobox(mtc_frame, textvariable=mtc_dev_var, values=mtc_dev_items, state="readonly", width=42)
        mtc_dev_combo.grid(row=1, column=1, sticky="w")

        # Frame rate
        ttk.Label(mtc_frame, text="Frame Rate:").grid(row=2, column=0, sticky="w", pady=(6,0))
        mtc_rate_items = ["24", "25", "29.97", "30"]
        mtc_rate_var = tk.StringVar(value=str(self.mtc_frame_rate))
        def _on_mtc_rate_change(*_):
            try:
                val = str(mtc_rate_var.get())
                self.mtc_frame_rate = 29.97 if val == "29.97" else float(val)
                self.settings["mtc_frame_rate"] = self.mtc_frame_rate
                self._save_settings()
            except Exception:
                pass
        mtc_rate_var.trace_add('write', _on_mtc_rate_change)
        ttk.Combobox(mtc_frame, textvariable=mtc_rate_var, values=mtc_rate_items, state="readonly", width=10).grid(row=2, column=1, sticky="w", pady=(6,0))

        # Use SMPTE frame rate
        mtc_use_smpte_var = tk.BooleanVar(value=self.mtc_use_smpte_rate)
        def _on_mtc_use_smpte_change(*_):
            try:
                self.mtc_use_smpte_rate = bool(mtc_use_smpte_var.get())
                self.settings["mtc_use_smpte_rate"] = self.mtc_use_smpte_rate
                self._save_settings()
            except Exception:
                pass
        mtc_use_smpte_var.trace_add('write', _on_mtc_use_smpte_change)
        ttk.Checkbutton(mtc_frame, text="Use SMPTE frame rate when available", variable=mtc_use_smpte_var).grid(row=3, column=0, columnspan=2, sticky="w", pady=(6,0))

        # Info text
        ttk.Label(mtc_frame, text="Outputs MIDI Timecode Quarter-Frame messages synced to the playhead.\nFull SMPTE drop-frame math is not applied; 29.97 uses its code for compatibility.", foreground="gray", wraplength=600, justify="left").grid(row=4, column=0, columnspan=2, sticky="w", pady=(10,0))
        
        # Info text
        info_text = """MIDI Clock sends 24 pulses per quarter note (PPQ) for synchronizing external hardware.
Start/Stop/Continue messages control transport state on external devices.
Clock output is active only during playback."""
        ttk.Label(midi_clock_frame, text=info_text, foreground="gray", wraplength=600, justify="left").grid(row=6, column=0, columnspan=2, sticky="w", pady=(10,0))
        
        # Timecode tab: source selection and SMPTE/MTC sections
        # Source selector
        tc_source_frame = ttk.LabelFrame(smpte_tab, text="Timecode Source", padding=10, style="Panel.TLabelframe")
        tc_source_frame.pack(fill=tk.X, padx=10, pady=(10,0))
        tc_source_var = tk.StringVar(value=self.timecode_source)
        def _on_tc_source_change(*_):
            try:
                old_source = self.timecode_source
                self.timecode_source = str(tc_source_var.get())
                self.settings["timecode_source"] = self.timecode_source
                self._save_settings()
                
                # Auto-enable the selected source
                if self.timecode_source == 'smpte':
                    # Enable SMPTE, disable MTC
                    self.smpte_enabled = True
                    self.mtc_input_enabled = False
                    self.settings["smpte_enabled"] = True
                    self.settings["mtc_input_enabled"] = False
                    debug_log("Timecode source changed to SMPTE - enabling SMPTE listener")
                elif self.timecode_source == 'mtc':
                    # Enable MTC, disable SMPTE
                    self.mtc_input_enabled = True
                    self.smpte_enabled = False
                    self.settings["mtc_input_enabled"] = True
                    self.settings["smpte_enabled"] = False
                    debug_log("Timecode source changed to MTC - enabling MTC listener")
                self._save_settings()
                
                # Per-lane mode: listeners are managed per-lane, not globally
                # Only restart global listener if no lanes exist
                if not getattr(self, 'smpte_markers', []):
                    try:
                        self._stop_timecode_listener()
                    except Exception:
                        pass
                    try:
                        self._ensure_timecode_listener_running()
                    except Exception:
                        pass
                else:
                    debug_log("Per-lane mode active - listeners managed by lanes, not global settings")
            except Exception as e:
                debug_log(f"Error changing timecode source: {e}")
                pass
        tc_source_var.trace_add('write', _on_tc_source_change)
        ttk.Radiobutton(tc_source_frame, text="SMPTE (Audio/LTC)", value="smpte", variable=tc_source_var).pack(side=tk.LEFT, padx=8)
        ttk.Radiobutton(tc_source_frame, text="MIDI Timecode (MTC)", value="mtc", variable=tc_source_var).pack(side=tk.LEFT, padx=8)

        smpte_frame = ttk.LabelFrame(smpte_tab, text="SMPTE / LTC", padding=10, style="Panel.TLabelframe")
        smpte_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=10)
        # Configure grid: 4 columns with equal weight
        try:
            for c in range(0, 4):
                smpte_frame.columnconfigure(c, weight=1)
            for r in range(0, 20):
                smpte_frame.rowconfigure(r, weight=0)
        except Exception:
            pass
        
        # Check if any lane is using MTC - if so, disable SMPTE settings
        has_mtc_lane = False
        try:
            for lane in getattr(self, 'smpte_markers', []):
                if lane.get('source') == 'mtc':
                    has_mtc_lane = True
                    break
        except Exception:
            pass
        
        # === ROW 0: Enable checkbox ===
        has_smpte_items = bool(getattr(self, 'smpte_markers', []))
        self.smpte_enabled = bool(self.settings.get("smpte_enabled", False))
        smpte_enable_var = tk.BooleanVar(value=self.smpte_enabled and has_smpte_items)
        smpte_enable_chk = ttk.Checkbutton(smpte_frame, text="Enable Timecode (SMPTE/LTC)", variable=smpte_enable_var)
        if not has_smpte_items or has_mtc_lane:
            try:
                smpte_enable_chk.configure(state="disabled")
            except Exception:
                pass
        smpte_enable_chk.grid(row=0, column=0, columnspan=2, sticky="w", pady=(0,8))
        
        # Show note if MTC lane is disabling SMPTE
        if has_mtc_lane:
            ttk.Label(smpte_frame, text="⚠ SMPTE settings disabled (MTC lane active)", 
                     foreground="orange", font=("Arial", 9, "italic")).grid(row=0, column=2, columnspan=2, sticky="w", pady=(0,8), padx=(10,0))
        
        def _on_smpte_enable_toggle(*_):
            try:
                effective_enabled = bool(smpte_enable_var.get()) and bool(getattr(self, 'smpte_markers', []))
                self.smpte_enabled = effective_enabled
                if isinstance(getattr(self, 'settings', None), dict):
                    self.settings["smpte_enabled"] = effective_enabled
                    self._save_settings()
                # Per-lane mode: listeners are managed per-lane, not globally
                # Only start/stop global listener if no lanes exist
                try:
                    if getattr(self, 'smpte_markers', []):
                        # Per-lane mode: do nothing here, lanes manage themselves
                        pass
                    elif self.smpte_enabled:
                        self._ensure_timecode_listener_running()
                    else:
                        self._stop_timecode_listener()
                except Exception:
                    pass
            except Exception:
                pass
        try:
            smpte_enable_var.trace_add('write', lambda *args: _on_smpte_enable_toggle())
        except Exception:
            pass
        
        # === ROW 1: Status indicator ===
        self.smpte_status_var = tk.StringVar(value="Timecode (SMPTE): idle")
        self.smpte_status_label = ttk.Label(smpte_frame, textvariable=self.smpte_status_var, foreground="gray")
        self.smpte_status_label.grid(row=1, column=0, columnspan=2, sticky="w", pady=(0,4))
        
        # Input level indicator on right side of row 1
        self.smpte_level_label = ttk.Label(smpte_frame, textvariable=self.smpte_level_var if hasattr(self, 'smpte_level_var') else None, foreground="gray")
        self.smpte_level_label.grid(row=1, column=2, columnspan=2, sticky="e", pady=(0,4))
        
        # === ROW 2: Strict mode toggle ===
        self.smpte_strict = bool(self.settings.get("smpte_strict", True))
        smpte_strict_var = tk.BooleanVar(value=self.smpte_strict)
        smpte_strict_chk = ttk.Checkbutton(
            smpte_frame,
            text="Strict decoding (require LTC frames, no time fallback)",
            variable=smpte_strict_var
        )
        smpte_strict_chk.grid(row=2, column=0, columnspan=4, sticky="w", pady=(0,6))

        def _on_smpte_strict_toggle(*_):
            try:
                self.smpte_strict = bool(smpte_strict_var.get())
                if isinstance(getattr(self, 'settings', None), dict):
                    self.settings["smpte_strict"] = self.smpte_strict
                    self._save_settings()
                try:
                    _update_smpte_diag()
                except Exception:
                    pass
                if getattr(self, 'smpte_enabled', False) and getattr(self, 'smpte_markers', []):
                    try:
                        self._stop_smpte_listener()
                    except Exception:
                        pass
                    dev_idx = None
                    try:
                        sel = str(getattr(self, 'smpte_input_device', self.settings.get('smpte_input_device', 'Auto')))
                        if sel.startswith('['):
                            end = sel.find(']')
                            dev_idx = int(sel[1:end])
                    except Exception:
                        dev_idx = None
                    try:
                        self._start_smpte_listener(device_index=dev_idx)
                    except Exception:
                        pass
            except Exception:
                pass
        try:
            smpte_strict_var.trace_add('write', lambda *_: _on_smpte_strict_toggle())
        except Exception:
            pass

        # === ROW 3: Diagnostics line ===
        try:
            import importlib
            _has_ctypes_ltc = False
            try:
                from . import ltc_decoder as _ct
                _has_ctypes_ltc = True
            except Exception:
                _has_ctypes_ltc = False
            _has_pylibltc = importlib.util.find_spec('pylibltc') is not None
            _has_pyltc = importlib.util.find_spec('pyltc') is not None
        except Exception:
            _has_ctypes_ltc = False
            _has_pylibltc = False
            _has_pyltc = False
        _dec_text = 'libltc OK' if _has_ctypes_ltc else ('pylibltc OK' if _has_pylibltc else ('pyltc OK' if _has_pyltc else 'decoder missing'))
        mode_text = 'Strict' if self.smpte_strict else 'Flexible'
        self.smpte_diag_var = tk.StringVar(value=f"Decoder: {_dec_text} | Device: Auto | SR: {str(self.settings.get('smpte_sample_rate','48000'))} | Bit: {str(self.settings.get('smpte_bit_depth','16-bit'))} | FPS: 30 | Mode: {mode_text} | Conf: --")
        ttk.Label(smpte_frame, textvariable=self.smpte_diag_var, foreground="gray").grid(row=3, column=0, columnspan=4, sticky="we", pady=(2,6))
        
        self.smpte_conf_var = tk.StringVar(value="-- %")
        try:
            for col in range(4):
                smpte_frame.columnconfigure(col, weight=1)
        except Exception:
            pass
        def _update_smpte_diag(conf_text=None):
            try:
                import importlib
                has_ct = False
                try:
                    from . import ltc_decoder as _ct
                    has_ct = True
                except Exception:
                    has_ct = False
                has_pltc = importlib.util.find_spec('pylibltc') is not None
                has_pyltc = importlib.util.find_spec('pyltc') is not None
                dec_txt = 'libltc OK' if has_ct else ('pylibltc OK' if has_pltc else ('pyltc OK' if has_pyltc else 'decoder missing'))
                dev_text = str(getattr(self, 'smpte_input_device', self.settings.get('smpte_input_device','Auto')))
                sr_val = int(getattr(self, 'smpte_sample_rate', self.settings.get('smpte_sample_rate',48000)))
                bd_val = str(getattr(self, 'smpte_bit_depth', self.settings.get('smpte_bit_depth','16-bit')))
                fps_val = str(getattr(self, 'smpte_frame_rate', self.settings.get('smpte_frame_rate','30')))
                mode_txt = 'Strict' if bool(getattr(self, 'smpte_strict', self.settings.get('smpte_strict', True))) else 'Flexible'
                conf_txt = str(conf_text if conf_text is not None else getattr(self, '_smpte_last_conf_txt', '--'))
                last_tc = str(getattr(self, '_smpte_last_tc_str', ''))
                extra = f" | Last: {last_tc}" if last_tc else ""
                self.smpte_diag_var.set(f"Decoder: {dec_txt} | Device: {dev_text} | SR: {sr_val} | Bit: {bd_val} | FPS: {fps_val} | Mode: {mode_txt} | Conf: {conf_txt}{extra}")
            except Exception:
                pass
        
        # === ROW 3: Input Device ===
        ttk.Label(smpte_frame, text="Input Device:").grid(row=4, column=0, sticky="w", padx=(0,6), pady=(6,0))
        smpte_input_var = tk.StringVar(value=str(self.settings.get("smpte_input_device", "Auto")))
        smpte_dev_values = ["Auto"]
        try:
            import sounddevice as sd
            # Cache device list to avoid re-querying during active playback
            if not hasattr(self, '_cached_input_devices') or not self.is_playing:
                input_devices = []
                for i, d in enumerate(sd.query_devices()):
                    if int(d.get('max_input_channels', 0)) > 0:
                        input_devices.append(f"[{i}] {d.get('name','Device')}")
                self._cached_input_devices = input_devices
            smpte_dev_values.extend(self._cached_input_devices)
        except Exception:
            pass
        smpte_input_combo = ttk.Combobox(smpte_frame, textvariable=smpte_input_var, values=smpte_dev_values, width=48, state="readonly")
        smpte_input_combo.grid(row=4, column=1, columnspan=3, sticky="we", pady=(6,0))
        
        def _on_smpte_device_change(*_):
            try:
                sel = str(smpte_input_var.get())
                self.smpte_input_device = sel
                if isinstance(getattr(self, 'settings', None), dict):
                    self.settings["smpte_input_device"] = sel
                    self._save_settings()
                try:
                    self._stop_smpte_listener()
                except Exception:
                    pass
                dev_idx = None
                try:
                    if sel.startswith('['):
                        end = sel.find(']')
                        dev_idx = int(sel[1:end])
                except Exception:
                    dev_idx = None
                try:
                    if getattr(self, 'smpte_enabled', False) and getattr(self, 'smpte_markers', []):
                        self._start_smpte_listener(device_index=dev_idx)
                        try:
                            self.smpte_status_var.set("SMPTE: listening")
                        except Exception:
                            pass
                except Exception:
                    pass
            except Exception:
                pass
        try:
            smpte_input_combo.bind("<<ComboboxSelected>>", lambda e: _on_smpte_device_change())
        except Exception:
            pass
        
        # === ROW 4: Confidence Score (prominent and visible) ===
        ttk.Label(smpte_frame, text="Confidence Score:").grid(row=5, column=0, sticky="w", padx=(0,6), pady=(8,0))
        self.smpte_conf_label = ttk.Label(smpte_frame, textvariable=self.smpte_conf_var, anchor="center", font=("Segoe UI", 12, "bold"))
        self.smpte_conf_label.grid(row=5, column=1, columnspan=3, sticky="we", pady=(8,0))
        
        # === ROW 5: FPS and Bit Depth ===
        ttk.Label(smpte_frame, text="Frames Per Second:").grid(row=6, column=0, sticky="w", padx=(0,6), pady=(6,0))
        smpte_fps_var = tk.StringVar(value=str(self.settings.get("smpte_frame_rate", "30")))
        smpte_fps_combo = ttk.Combobox(smpte_frame, textvariable=smpte_fps_var, values=["23.976","24","25","29.97","30"], width=12, state="readonly")
        smpte_fps_combo.grid(row=6, column=1, sticky="w", pady=(6,0))
        
        def _on_smpte_fps_change(*_):
            try:
                fr = str(smpte_fps_var.get())
                self.settings["smpte_frame_rate"] = fr
                try:
                    self.smpte_frame_rate = float(fr.replace('DF','').strip())
                except Exception:
                    self.smpte_frame_rate = 30.0
                try:
                    _update_smpte_diag()
                except Exception:
                    pass
                self._save_settings()
            except Exception:
                pass
        try:
            smpte_fps_combo.bind("<<ComboboxSelected>>", lambda e: _on_smpte_fps_change())
        except Exception:
            pass
        
        ttk.Label(smpte_frame, text="Bit Depth:").grid(row=6, column=2, sticky="e", padx=(0,6), pady=(6,0))
        smpte_bd_values = ["8-bit", "16-bit", "24-bit"]
        smpte_bd_var = tk.StringVar(value=str(self.settings.get("smpte_bit_depth", "16-bit")))
        smpte_bd_combo = ttk.Combobox(smpte_frame, textvariable=smpte_bd_var, values=smpte_bd_values, width=12, state="readonly")
        smpte_bd_combo.grid(row=6, column=3, sticky="w", pady=(6,0))
        
        def _on_smpte_bd_change(*_):
            try:
                bd = str(smpte_bd_var.get())
                self.smpte_bit_depth = bd
                if isinstance(getattr(self, 'settings', None), dict):
                    self.settings["smpte_bit_depth"] = bd
                    self._save_settings()
                try:
                    _update_smpte_diag()
                except Exception:
                    pass
                try:
                    self._stop_smpte_listener()
                except Exception:
                    pass
                try:
                    if getattr(self, 'smpte_enabled', False) and getattr(self, 'smpte_markers', []):
                        dev_idx = None
                        try:
                            sel = str(getattr(self, 'smpte_input_device', self.settings.get('smpte_input_device', 'Auto')))
                            if sel.startswith('['):
                                end = sel.find(']')
                                dev_idx = int(sel[1:end])
                        except Exception:
                            dev_idx = None
                        self._start_smpte_listener(device_index=dev_idx)
                        try:
                            self.smpte_status_var.set("SMPTE: listening")
                        except Exception:
                            pass
                except Exception:
                    pass
            except Exception:
                pass
        try:
            smpte_bd_combo.bind("<<ComboboxSelected>>", lambda e: _on_smpte_bd_change())
        except Exception:
            pass
        
        # === ROW 6: Sample Rate and Decode Mode ===
        ttk.Label(smpte_frame, text="Sample Rate:").grid(row=7, column=0, sticky="w", padx=(0,6), pady=(6,0))
        smpte_sr_values = ["44100","48000","96000"]
        smpte_sr_var = tk.StringVar(value=str(self.settings.get("smpte_sample_rate", "48000")))
        smpte_sr_combo = ttk.Combobox(smpte_frame, textvariable=smpte_sr_var, values=smpte_sr_values, width=12, state="readonly")
        smpte_sr_combo.grid(row=7, column=1, sticky="w", pady=(6,0))
        
        def _on_smpte_sr_change(*_):
            try:
                val = str(smpte_sr_var.get())
                sr = int(val) if val.isdigit() else 48000
                self.smpte_sample_rate = sr
                if isinstance(getattr(self, 'settings', None), dict):
                    self.settings["smpte_sample_rate"] = sr
                    self._save_settings()
                try:
                    _update_smpte_diag()
                except Exception:
                    pass
                try:
                    self._stop_smpte_listener()
                except Exception:
                    pass
                try:
                    if getattr(self, 'smpte_enabled', False) and getattr(self, 'smpte_markers', []):
                        dev_idx = None
                        try:
                            sel = str(getattr(self, 'smpte_input_device', self.settings.get('smpte_input_device', 'Auto')))
                            if sel.startswith('['):
                                end = sel.find(']')
                                dev_idx = int(sel[1:end])
                        except Exception:
                            dev_idx = None
                        self._start_smpte_listener(device_index=dev_idx)
                        try:
                            self.smpte_status_var.set("SMPTE: listening")
                        except Exception:
                            pass
                except Exception:
                    pass
            except Exception:
                pass
        try:
            smpte_sr_combo.bind("<<ComboboxSelected>>", lambda e: _on_smpte_sr_change())
        except Exception:
            pass
        
        ttk.Label(smpte_frame, text="Decode Mode:").grid(row=7, column=2, sticky="e", padx=(0,6), pady=(6,0))
        _old_mode = str(self.settings.get('smpte_decode_channel','stereo'))
        if _old_mode == 'mono':
            _old_mode = 'stereo'
        self.smpte_decode_channel_var = tk.StringVar(value=_old_mode)
        _decode_combo = ttk.Combobox(smpte_frame, textvariable=self.smpte_decode_channel_var, values=["stereo","left","right"], width=12, state="readonly")
        _decode_combo.grid(row=7, column=3, sticky="w", pady=(6,0))
        
        def _on_decode_chan_change(*_):
            try:
                val = str(self.smpte_decode_channel_var.get())
                if isinstance(getattr(self, 'settings', None), dict):
                    self.settings['smpte_decode_channel'] = val
                    self._save_settings()
                try:
                    self.smpte_decode_channel = val
                except Exception:
                    pass
            except Exception:
                pass
        try:
            _decode_combo.bind('<<ComboboxSelected>>', lambda e: _on_decode_chan_change())
            smpte_frame.after(0, _on_decode_chan_change)
        except Exception:
            pass
        
        # === ROW 7: Smoothing ===
        ttk.Label(smpte_frame, text="Smoothing:").grid(row=7, column=0, sticky="w", padx=(0,6), pady=(6,0))
        self.smpte_smooth_var = tk.IntVar(value=int(self.settings.get("smpte_smoothing", 0)))
        ttk.Spinbox(smpte_frame, from_=0, to=30, textvariable=self.smpte_smooth_var, width=6).grid(row=7, column=1, sticky="w", pady=(6,0))
        
        # === ROW 8: Separator ===
        ttk.Separator(smpte_frame, orient="horizontal").grid(row=8, column=0, columnspan=4, sticky="ew", pady=(10,10))

        # MTC Input section
        mtc_in_frame = ttk.LabelFrame(smpte_tab, text="MIDI Timecode (MTC) Input", padding=10, style="Panel.TLabelframe")
        mtc_in_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=10)
        
        # Check if per-lane MTC mode is active
        has_mtc_lanes = any(lane.get('source') == 'mtc' for lane in getattr(self, 'smpte_markers', []) if isinstance(lane, dict))
        
        # If per-lane mode, disable global controls and show info
        if has_mtc_lanes:
            ttk.Label(mtc_in_frame, text="⚠ Per-lane MTC mode active", foreground="#FF8800", font=("Arial", 10, "bold")).grid(row=0, column=0, columnspan=2, sticky="w", pady=(0,8))
            info_text = "MTC input is configured per timecode lane. Edit lanes to change device/frame rate settings."
            ttk.Label(mtc_in_frame, text=info_text, foreground="#666666", font=("Arial", 9), wraplength=450).grid(row=1, column=0, columnspan=2, sticky="w", pady=(0,12))
            mtc_controls_state = "disabled"
            row_start = 2
        else:
            mtc_controls_state = "normal"
            row_start = 0
        
        mtc_in_enable_var = tk.BooleanVar(value=self.mtc_input_enabled)
        def _on_mtc_in_enable_change(*_):
            try:
                self.mtc_input_enabled = bool(mtc_in_enable_var.get())
                self.settings["mtc_input_enabled"] = self.mtc_input_enabled
                self._save_settings()
                debug_log(f"MTC input enabled changed: {self.mtc_input_enabled}, timecode_source={self.timecode_source}")
                # Only start if source is MTC
                if self.timecode_source == 'mtc':
                    if self.mtc_input_enabled:
                        debug_log("Starting MTC listener (from prefs enable)")
                        self._ensure_timecode_listener_running()
                    else:
                        debug_log("Stopping MTC listener (from prefs disable)")
                        self._stop_timecode_listener()
                else:
                    debug_log(f"MTC listener not started - timecode source is {self.timecode_source}, not 'mtc'")
            except Exception as e:
                debug_log(f"Error in MTC enable change: {e}")
                pass
        mtc_in_enable_var.trace_add('write', _on_mtc_in_enable_change)
        chk = ttk.Checkbutton(mtc_in_frame, text="Enable MIDI Timecode Input", variable=mtc_in_enable_var)
        chk.grid(row=row_start, column=0, columnspan=2, sticky="w")
        if has_mtc_lanes:
            chk.config(state="disabled")
        
        ttk.Label(mtc_in_frame, text="Input Device:").grid(row=row_start+1, column=0, sticky="w", padx=(0,6), pady=(6,0))
        mtc_in_devices = []
        if HAS_WINDOWS_MIDI:
            try:
                # Get MIDI INPUT devices (not output)
                mtc_in_devices = self._get_windows_midi_input_devices()
            except Exception:
                mtc_in_devices = []
        elif HAS_MIDI_MIDO:
            try:
                import mido
                mtc_in_devices = [f"[{i}] {name}" for i, name in enumerate(mido.get_input_names())]
            except Exception:
                mtc_in_devices = []
        mtc_in_items = ["Auto"] + mtc_in_devices
        mtc_in_dev_var = tk.StringVar(value=self.mtc_input_device if self.mtc_input_device else "Auto")
        def _on_mtc_in_dev_change(*_):
            try:
                dev = str(mtc_in_dev_var.get())
                self.mtc_input_device = dev
                self.settings["mtc_input_device"] = self.mtc_input_device
                self._save_settings()
                debug_log(f"MTC input device changed: {dev}")
                # Restart if running
                if self.timecode_source == 'mtc' and self.mtc_input_enabled:
                    debug_log("Restarting MTC listener with new device")
                    self._stop_timecode_listener()
                    self._ensure_timecode_listener_running()
            except Exception as e:
                debug_log(f"Error in MTC device change: {e}")
                pass
        mtc_in_dev_var.trace_add('write', _on_mtc_in_dev_change)
        dev_combo = ttk.Combobox(mtc_in_frame, textvariable=mtc_in_dev_var, values=mtc_in_items, state="readonly" if not has_mtc_lanes else "disabled", width=42)
        dev_combo.grid(row=row_start+1, column=1, sticky="w", pady=(6,0))
        
        ttk.Label(mtc_in_frame, text="Frame Rate:").grid(row=row_start+2, column=0, sticky="w", padx=(0,6), pady=(6,0))
        mtc_in_rate_items = ["24","25","29.97","30"]
        mtc_in_rate_var = tk.StringVar(value=str(self.mtc_input_frame_rate))
        def _on_mtc_in_rate_change(*_):
            try:
                val = str(mtc_in_rate_var.get())
                self.mtc_input_frame_rate = 29.97 if val == '29.97' else float(val)
                self.settings["mtc_input_frame_rate"] = self.mtc_input_frame_rate
                self._save_settings()
            except Exception:
                pass
        mtc_in_rate_var.trace_add('write', _on_mtc_in_rate_change)
        rate_combo = ttk.Combobox(mtc_in_frame, textvariable=mtc_in_rate_var, values=mtc_in_rate_items, state="readonly" if not has_mtc_lanes else "disabled", width=10)
        rate_combo.grid(row=row_start+2, column=1, sticky="w", pady=(6,0))
        
        mtc_in_use_smpte_var = tk.BooleanVar(value=self.mtc_input_use_smpte_rate)
        def _on_mtc_in_use_smpte_change(*_):
            try:
                self.mtc_input_use_smpte_rate = bool(mtc_in_use_smpte_var.get())
                self.settings["mtc_input_use_smpte_rate"] = self.mtc_input_use_smpte_rate
                self._save_settings()
            except Exception:
                pass
        mtc_in_use_smpte_var.trace_add('write', _on_mtc_in_use_smpte_change)
        use_smpte_chk = ttk.Checkbutton(mtc_in_frame, text="Use SMPTE frame rate when available", variable=mtc_in_use_smpte_var)
        use_smpte_chk.grid(row=row_start+3, column=0, columnspan=2, sticky="w", pady=(6,0))
        if has_mtc_lanes:
            use_smpte_chk.config(state="disabled")
        
        # Status indicator
        self.mtc_in_status_var = tk.StringVar(value="Timecode (MTC): idle")
        ttk.Label(mtc_in_frame, textvariable=self.mtc_in_status_var, foreground="gray").grid(row=row_start+4, column=0, columnspan=2, sticky="w", pady=(8,0))
        
        # Received timecode display (diagnostic - always visible, shows per-lane data when applicable)
        ttk.Label(mtc_in_frame, text="Received Timecode:").grid(row=row_start+5, column=0, sticky="w", pady=(6,0))
        self.mtc_received_tc_var = tk.StringVar(value="--:--:--:--")
        ttk.Entry(mtc_in_frame, textvariable=self.mtc_received_tc_var, state="readonly", width=15, font=("Courier", 10)).grid(row=row_start+5, column=1, sticky="w", pady=(6,0))
        
        # Show note about where timecode is coming from
        if has_mtc_lanes:
            note_text = "ℹ️ Showing timecode from per-lane MTC listeners"
            ttk.Label(mtc_in_frame, text=note_text, foreground="#0066CC", font=("Arial", 8), wraplength=450).grid(row=row_start+6, column=0, columnspan=2, sticky="w", pady=(4,0))
        
        # Loopback note (only show if no per-lane mode)
        if not has_mtc_lanes:
            note_text = "💡 Tip: Use a virtual MIDI loopback (e.g., loopMIDI) to route MTC Generator output back to input"
            ttk.Label(mtc_in_frame, text=note_text, foreground="#888888", font=("Arial", 8, "italic"), wraplength=450).grid(row=row_start+7, column=0, columnspan=2, sticky="w", pady=(6,0))
        
        # MTC Generator button (for testing input via loopback)
        ttk.Button(mtc_in_frame, text="Open MTC Generator (Test Tool)", command=self._open_mtc_generator_window).grid(row=row_start+8, column=0, columnspan=2, sticky="w", pady=(8,0))
        
        # === ROW 9: Tuning Parameters Header ===
        ttk.Label(smpte_frame, text="SMPTE Tuning Parameters:", font=("Arial", 9, "bold")).grid(row=9, column=0, columnspan=2, sticky="w", pady=(12,6))
        
        # === ROW 10: Lock Threshold ===
        ttk.Label(smpte_frame, text="Lock Threshold:").grid(row=10, column=0, sticky="w", padx=(0,6), pady=(6,0))
        self.smpte_lock_threshold_var = tk.DoubleVar(value=float(self.settings.get("smpte_lock_threshold", 0.6)))
        threshold_scale = ttk.Scale(smpte_frame, from_=0.0, to=1.0, orient=tk.HORIZONTAL, variable=self.smpte_lock_threshold_var)
        threshold_scale.grid(row=10, column=1, sticky="ew", pady=(6,0))
        threshold_label = ttk.Label(smpte_frame, text=f"{self.smpte_lock_threshold_var.get():.2f}")
        threshold_label.grid(row=10, column=2, sticky="w", padx=(6,0), pady=(6,0))
        def _on_threshold_change(*_):
            try:
                threshold_label.config(text=f"{self.smpte_lock_threshold_var.get():.2f}")
                if isinstance(getattr(self, 'settings', None), dict):
                    self.settings["smpte_lock_threshold"] = float(self.smpte_lock_threshold_var.get())
                    self._save_settings()
            except Exception:
                pass
        self.smpte_lock_threshold_var.trace_add('write', _on_threshold_change)
        
        # === ROW 11: Carrier Frequency ===
        ttk.Label(smpte_frame, text="Carrier Frequency (Hz):").grid(row=11, column=0, sticky="w", padx=(0,6), pady=(6,0))
        self.smpte_carrier_var = tk.IntVar(value=int(self.settings.get("smpte_carrier_freq", 2400)))
        carrier_spin = ttk.Spinbox(smpte_frame, from_=2000, to=2800, increment=50, textvariable=self.smpte_carrier_var, width=10)
        carrier_spin.grid(row=11, column=1, sticky="w", pady=(6,0))
        def _on_carrier_change(*_):
            try:
                if isinstance(getattr(self, 'settings', None), dict):
                    self.settings["smpte_carrier_freq"] = int(self.smpte_carrier_var.get())
                    self._save_settings()
            except Exception:
                pass
        self.smpte_carrier_var.trace_add('write', _on_carrier_change)
        
        # === ROW 12: Bit Rate ===
        ttk.Label(smpte_frame, text="Bit Rate (bps):").grid(row=12, column=0, sticky="w", padx=(0,6), pady=(6,0))
        self.smpte_bitrate_var = tk.IntVar(value=int(self.settings.get("smpte_bitrate", 2400)))
        bitrate_spin = ttk.Spinbox(smpte_frame, from_=1200, to=4800, increment=200, textvariable=self.smpte_bitrate_var, width=10)
        bitrate_spin.grid(row=12, column=1, sticky="w", pady=(6,0))
        def _on_bitrate_change(*_):
            try:
                if isinstance(getattr(self, 'settings', None), dict):
                    self.settings["smpte_bitrate"] = int(self.smpte_bitrate_var.get())
                    self._save_settings()
            except Exception:
                pass
        self.smpte_bitrate_var.trace_add('write', _on_bitrate_change)
        
        # === ROW 13: Frame Decoding Toggle ===
        ttk.Label(smpte_frame, text="Frame Decoding:").grid(row=13, column=0, sticky="w", padx=(0,6), pady=(6,0))
        self.smpte_try_frame_decode_var = tk.BooleanVar(value=bool(self.settings.get("smpte_try_frame_decode", True)))
        ttk.Checkbutton(smpte_frame, variable=self.smpte_try_frame_decode_var, text="Attempt to decode LTC frames (experimental)").grid(row=13, column=1, columnspan=2, sticky="w", pady=(6,0))
        def _on_frame_decode_change(*_):
            try:
                if isinstance(getattr(self, 'settings', None), dict):
                    self.settings["smpte_try_frame_decode"] = bool(self.smpte_try_frame_decode_var.get())
                    self._save_settings()
            except Exception:
                pass
        self.smpte_try_frame_decode_var.trace_add('write', _on_frame_decode_change)
        
        # === ROW 14: Action Buttons ===
        def _simulate_smpte_ramp():
            try:
                fps = float(getattr(self, 'smpte_frame_rate', 30.0) or 30.0)
                total_frames = int(fps * 30.0)
                start = int(self.playhead_pos * fps)
                def _tick(i):
                    try:
                        fr = start + i
                        hh = (fr // int(fps) // 3600) % 24
                        mm = (fr // int(fps) // 60) % 60
                        ss = (fr // int(fps)) % 60
                        ff = fr % int(fps)
                        tc_seconds = (hh * 3600) + (mm * 60) + ss + (ff / fps)
                        smooth_n = int(self.smpte_smooth_var.get()) if hasattr(self, 'smpte_smooth_var') else 0
                        if smooth_n > 0:
                            if not hasattr(self, '_smpte_smooth_buf'):
                                self._smpte_smooth_buf = []
                            self._smpte_smooth_buf.append(float(tc_seconds))
                            if len(self._smpte_smooth_buf) > smooth_n:
                                self._smpte_smooth_buf.pop(0)
                            self.playhead_pos = sum(self._smpte_smooth_buf)/len(self._smpte_smooth_buf)
                        else:
                            self.playhead_pos = float(tc_seconds)
                        self.smpte_tc_var.set(f"{hh:02}:{mm:02}:{ss:02}:{ff:02}")
                        self._update_canvas_view()
                    except Exception:
                        pass
                for i in range(total_frames):
                    try:
                        self.root.after(i * int(1000 / fps), lambda ii=i: _tick(ii))
                    except Exception:
                        pass
            except Exception:
                pass
        
        def _capture_input_wav():
            try:
                import sounddevice as sd
                import soundfile as sf
                sr = int(getattr(self, 'smpte_sample_rate', self.settings.get('smpte_sample_rate', 48000)))
                dev_idx = None
                try:
                    sel = str(getattr(self, 'smpte_input_device', self.settings.get('smpte_input_device', 'Auto')))
                    if sel.startswith('['):
                        end = sel.find(']')
                        dev_idx = int(sel[1:end])
                except Exception:
                    dev_idx = None
                duration = 2.0
                data = sd.rec(int(duration*sr), samplerate=sr, channels=1, dtype='float32', device=dev_idx)
                sd.wait()
                out_path = os.path.join(os.getcwd(), 'smpte_input.wav')
                sf.write(out_path, data, sr)
                messagebox.showinfo('SMPTE Capture', f'Saved input snapshot: {out_path}')
            except Exception as e:
                messagebox.showerror('SMPTE Capture', f'Failed to capture input: {e}')
        
        ttk.Button(smpte_frame, text="Capture 2s Input", command=_capture_input_wav).grid(row=14, column=0, sticky="w", pady=(12,0))
        ttk.Button(smpte_frame, text="Test SMPTE (30s)", command=_simulate_smpte_ramp).grid(row=14, column=1, sticky="w", pady=(12,0))
        ttk.Button(smpte_frame, text="Auto Detect (beta)", command=self._auto_detect_smpte_async).grid(row=14, column=2, sticky="w", pady=(12,0))
        
        # === ROW 15: Auto-configure toggle ===
        self.smpte_autoconfig_var = tk.BooleanVar(value=bool(self.settings.get('smpte_autoconfig_on_start', False)))
        ttk.Checkbutton(smpte_frame, variable=self.smpte_autoconfig_var, text="Run auto-detect when SMPTE starts").grid(row=15, column=0, columnspan=3, sticky="w", pady=(8,0))
        def _on_autoconfig_change(*_):
            try:
                if isinstance(getattr(self, 'settings', None), dict):
                    self.settings['smpte_autoconfig_on_start'] = bool(self.smpte_autoconfig_var.get())
                    self._save_settings()
            except Exception:
                pass
        self.smpte_autoconfig_var.trace_add('write', _on_autoconfig_change)
        
        # === ROW 16: Help text ===
        ttk.Label(smpte_frame, text="Settings save automatically when changed.", foreground="gray").grid(row=16, column=0, columnspan=4, sticky="w", pady=(8,0))

        # If SMPTE was enabled and items exist, ensure listener is running
        # === ROW 17+: Decoder Tunables ===
        ttk.Separator(smpte_frame, orient="horizontal").grid(row=17, column=0, columnspan=4, sticky="ew", pady=(10,10))
        ttk.Label(smpte_frame, text="Decoder Tunables:", font=("Arial", 9, "bold")).grid(row=18, column=0, columnspan=2, sticky="w", pady=(0,6))

        ttk.Label(smpte_frame, text="Alignment Scan (%):").grid(row=19, column=0, sticky="w", padx=(0,6))
        self.smpte_align_pct_var = tk.DoubleVar(value=float(self.settings.get('smpte_alignment_scan_pct', 0.15)))
        ttk.Spinbox(smpte_frame, from_=0.0, to=0.50, increment=0.01, textvariable=self.smpte_align_pct_var, width=8).grid(row=19, column=1, sticky="w")
        def _on_align_pct_change(*_):
            try:
                self.settings['smpte_alignment_scan_pct'] = float(self.smpte_align_pct_var.get())
                self._save_settings()
            except Exception:
                pass
        self.smpte_align_pct_var.trace_add('write', _on_align_pct_change)

        ttk.Label(smpte_frame, text="Min Frame Conf:").grid(row=19, column=2, sticky="e", padx=(0,6))
        self.smpte_min_conf_var = tk.DoubleVar(value=float(self.settings.get('smpte_min_frame_conf_accept', 0.30)))
        ttk.Spinbox(smpte_frame, from_=0.0, to=1.0, increment=0.05, textvariable=self.smpte_min_conf_var, width=8).grid(row=19, column=3, sticky="w")
        def _on_min_conf_change(*_):
            try:
                self.settings['smpte_min_frame_conf_accept'] = float(self.smpte_min_conf_var.get())
                self._save_settings()
            except Exception:
                pass
        self.smpte_min_conf_var.trace_add('write', _on_min_conf_change)

        ttk.Label(smpte_frame, text="Threshold Mode:").grid(row=20, column=0, sticky="w", padx=(0,6), pady=(6,0))
        self.smpte_thresh_mode_var = tk.StringVar(value=str(self.settings.get('smpte_threshold_mode', 'median')))
        ttk.Combobox(smpte_frame, textvariable=self.smpte_thresh_mode_var, values=["median","mean"], width=10, state="readonly").grid(row=20, column=1, sticky="w", pady=(6,0))
        def _on_thresh_mode_change(*_):
            try:
                self.settings['smpte_threshold_mode'] = str(self.smpte_thresh_mode_var.get())
                self._save_settings()
            except Exception:
                pass
        self.smpte_thresh_mode_var.trace_add('write', _on_thresh_mode_change)

        ttk.Label(smpte_frame, text="Env Lock Conf:").grid(row=20, column=2, sticky="e", padx=(0,6), pady=(6,0))
        self.smpte_env_lock_var = tk.DoubleVar(value=float(self.settings.get('smpte_min_env_lock_conf', 0.5)))
        ttk.Spinbox(smpte_frame, from_=0.0, to=1.0, increment=0.05, textvariable=self.smpte_env_lock_var, width=8).grid(row=20, column=3, sticky="w", pady=(6,0))
        def _on_env_lock_change(*_):
            try:
                self.settings['smpte_min_env_lock_conf'] = float(self.smpte_env_lock_var.get())
                self._save_settings()
            except Exception:
                pass
        self.smpte_env_lock_var.trace_add('write', _on_env_lock_change)
        try:
            if getattr(self, 'smpte_enabled', False) and getattr(self, 'smpte_markers', []):
                self._ensure_smpte_listener_running()
        except Exception:
            pass

        # If SMPTE was enabled and items exist, ensure listener is running
        try:
            if getattr(self, 'smpte_enabled', False) and getattr(self, 'smpte_markers', []):
                self._ensure_smpte_listener_running()
        except Exception:
            pass
        

        # Bottom buttons frame (global)
        button_frame = ttk.Frame(settings_win, padding=10)
        button_frame.pack(fill=tk.X)

        # Refresh Devices: re-open settings after re-querying devices
        def _refresh_devices():
            try:
                on_close()
            except Exception:
                pass
            try:
                # Delay slightly to allow UI teardown, then reopen
                self.root.after(50, self._open_settings)
            except Exception:
                self._open_settings()
        ttk.Button(button_frame, text="Refresh Devices", command=_refresh_devices).pack(side=tk.LEFT)
        
        # Note: All settings now save immediately when changed via trace callbacks
        # SMPTE settings are now in their own tab; no separate launcher button

        # Appearance tab content
        try:
            appear_frame = ttk.LabelFrame(appearance_tab, text="Theme", padding=12)
            appear_frame.pack(fill=tk.BOTH, expand=True, padx=12, pady=12)
            cur_theme = getattr(self, 'theme', 'dark')
            theme_var = tk.StringVar(value=cur_theme)
            ttk.Radiobutton(appear_frame, text="Light", value="light", variable=theme_var).pack(anchor="w", pady=4)
            ttk.Radiobutton(appear_frame, text="Dark", value="dark", variable=theme_var).pack(anchor="w", pady=4)

            def _apply_theme_now():
                try:
                    sel = theme_var.get()
                    self.settings["theme"] = sel
                    self._apply_theme(sel)
                    self._save_settings()
                    self._show_status(f"Theme applied: {sel}")
                except Exception:
                    pass
            ttk.Button(appear_frame, text="Apply Theme", command=_apply_theme_now).pack(anchor="w", pady=(8,0))
            ttk.Label(appear_frame, text="Changes apply immediately and persist.", foreground="gray").pack(anchor="w", pady=(4,0))
        except Exception:
            pass

        # Video tab content
        try:
            video_frame = ttk.LabelFrame(video_tab, text="Video Playback", padding=12, style="Panel.TLabelframe")
            video_frame.pack(fill=tk.BOTH, expand=True, padx=12, pady=12)
            
            # Check if video support is available
            has_video = getattr(self, 'HAS_VIDEO', False) or globals().get('HAS_VIDEO', False)
            if not has_video:
                ttk.Label(video_frame, text="Video support not available.", foreground="red", font=("Arial", 10, "bold")).pack(anchor="w", pady=5)
                ttk.Label(video_frame, text="Install VLC media player and python-vlc:", foreground="gray").pack(anchor="w", pady=2)
                ttk.Label(video_frame, text="  pip install python-vlc screeninfo", foreground="blue", font=("Courier", 9)).pack(anchor="w", padx=10, pady=2)
                ttk.Label(video_frame, text="Then install VLC from https://videolan.org", foreground="gray").pack(anchor="w", pady=2)
            else:
                # Video Enabled toggle
                video_enabled_var = tk.BooleanVar(value=bool(self.settings.get('video_enabled', True)))
                def _on_video_enabled_toggle(*_):
                    try:
                        self.settings['video_enabled'] = bool(video_enabled_var.get())
                        self._save_settings()
                    except Exception:
                        pass
                try:
                    video_enabled_var.trace_add('write', _on_video_enabled_toggle)
                except Exception:
                    pass
                ttk.Checkbutton(video_frame, text="Enable video playback", variable=video_enabled_var).pack(anchor="w", pady=4)
                
                # Fullscreen on play toggle
                video_fullscreen_var = tk.BooleanVar(value=bool(self.settings.get('video_fullscreen_on_play', False)))
                def _on_video_fullscreen_toggle(*_):
                    try:
                        val = bool(video_fullscreen_var.get())
                        self.settings['video_fullscreen_on_play'] = val
                        self.video_fullscreen_on_play = val  # Update instance variable
                        self._save_settings()
                        # Create or close the persistent fullscreen window (only when not playing)
                        if self._video_player and not self.is_playing:
                            if val and self.video_output_monitor >= 0:
                                self._video_player.create_persistent_fullscreen()
                            else:
                                self._video_player.close_persistent_fullscreen()
                    except Exception as e:
                        print(f"[Video Settings] Fullscreen toggle error: {e}")
                        import traceback
                        traceback.print_exc()
                try:
                    video_fullscreen_var.trace_add('write', _on_video_fullscreen_toggle)
                except Exception:
                    pass
                # Disable checkbox while playing to avoid crash
                fullscreen_state = 'disabled' if self.is_playing else 'normal'
                fullscreen_cb = ttk.Checkbutton(video_frame, text="Show video on secondary monitor (fullscreen)", 
                                                 variable=video_fullscreen_var, state=fullscreen_state)
                fullscreen_cb.pack(anchor="w", pady=4)
                if self.is_playing:
                    # Add note that setting can't be changed while playing
                    ttk.Label(video_frame, text="(Stop playback to change this setting)", 
                              foreground="gray").pack(anchor="w", padx=20)
                
                # Show preview toggle
                video_preview_var = tk.BooleanVar(value=bool(self.settings.get('video_show_preview', True)))
                def _on_video_preview_toggle(*_):
                    try:
                        self.settings['video_show_preview'] = bool(video_preview_var.get())
                        self._save_settings()
                        # If video is loaded, show/hide preview window
                        if getattr(self, 'video_file', None):
                            if bool(video_preview_var.get()):
                                self._show_video_preview()
                            else:
                                self._hide_video_preview()
                    except Exception:
                        pass
                try:
                    video_preview_var.trace_add('write', _on_video_preview_toggle)
                except Exception:
                    pass
                ttk.Checkbutton(video_frame, text="Show video preview window", variable=video_preview_var).pack(anchor="w", pady=4)
                
                # DMX/Video Sync Offset - compensate for video latency
                video_sync_frame = ttk.LabelFrame(video_tab, text="DMX/Video Sync", padding=10, style="Panel.TLabelframe")
                video_sync_frame.pack(fill=tk.X, padx=12, pady=(0,12))
                
                video_sync_offset = self.settings.get('dmx_video_sync_offset', 0.05)
                video_sync_var = tk.DoubleVar(value=video_sync_offset * 1000)  # Convert to ms for display
                
                video_sync_row = ttk.Frame(video_sync_frame, style="Panel.TFrame")
                video_sync_row.pack(fill=tk.X, pady=5)
                ttk.Label(video_sync_row, text="Video Latency Compensation:").pack(side=tk.LEFT, padx=(0,8))
                
                video_sync_value_label = ttk.Label(video_sync_row, text=f"{video_sync_offset*1000:.0f} ms")
                video_sync_value_label.pack(side=tk.RIGHT, padx=(8,0))
                
                def _on_video_sync_change(val):
                    try:
                        ms = float(val)
                        self.settings['dmx_video_sync_offset'] = ms / 1000.0  # Convert back to seconds
                        video_sync_value_label.config(text=f"{ms:.0f} ms")
                        self._save_settings()
                    except Exception:
                        pass
                
                video_sync_scale = ttk.Scale(video_sync_row, from_=0, to=1000, variable=video_sync_var, 
                                             orient=tk.HORIZONTAL, command=_on_video_sync_change)
                video_sync_scale.pack(side=tk.LEFT, fill=tk.X, expand=True, padx=5)
                
                ttk.Label(video_sync_frame, text="Adjust if lights are out of sync with video.\n"
                          "Increase if lights are BEHIND video, decrease if lights are AHEAD.",
                          foreground="#666666").pack(anchor="w", pady=(5,0))
                
                # Output monitor selection
                monitor_frame = ttk.LabelFrame(video_tab, text="Video Output Monitor", padding=12, style="Panel.TLabelframe")
                monitor_frame.pack(fill=tk.BOTH, expand=True, padx=12, pady=(0,12))
                
                # Get available monitors
                try:
                    from shared.video_player import get_monitors
                    monitors = get_monitors()
                    # MonitorInfo is a NamedTuple, use attribute access
                    monitor_names = [f"Monitor {m.index+1}: {m.width}x{m.height} ({m.name})" for m in monitors]
                    print(f"[Video Settings] Found {len(monitors)} monitors: {monitor_names}")
                except Exception as e:
                    print(f"[Video Settings] Monitor detection failed: {e}")
                    import traceback
                    traceback.print_exc()
                    monitors = []
                    monitor_names = ["Primary Monitor"]
                
                if len(monitor_names) == 0:
                    monitor_names = ["Primary Monitor"]
                
                current_monitor = int(self.settings.get('video_output_monitor', 0))
                if current_monitor >= len(monitor_names):
                    current_monitor = 0
                
                monitor_var = tk.StringVar(value=monitor_names[current_monitor] if monitor_names else "Primary Monitor")
                def _on_monitor_change(*_):
                    try:
                        sel = monitor_var.get()
                        for i, name in enumerate(monitor_names):
                            if name == sel:
                                self.settings['video_output_monitor'] = i
                                self.video_output_monitor = i  # Update instance variable
                                # Update video player if loaded
                                if self._video_player:
                                    self._video_player.set_fullscreen_monitor(i)
                                self._save_settings()
                                break
                    except Exception:
                        pass
                try:
                    monitor_var.trace_add('write', _on_monitor_change)
                except Exception:
                    pass
                
                monitor_row = ttk.Frame(monitor_frame, style="Panel.TFrame")
                monitor_row.pack(fill=tk.X)
                ttk.Label(monitor_row, text="Output:").pack(side=tk.LEFT, padx=(0,8))
                monitor_combo = ttk.Combobox(monitor_row, textvariable=monitor_var, values=monitor_names, state="readonly", width=40)
                monitor_combo.pack(side=tk.LEFT, fill=tk.X, expand=True)
                
                ttk.Label(monitor_frame, text="Select the monitor where fullscreen video will be displayed.", foreground="gray").pack(anchor="w", pady=(8,0))
                
                # Current video info
                info_frame = ttk.LabelFrame(video_tab, text="Current Video", padding=12, style="Panel.TLabelframe")
                info_frame.pack(fill=tk.BOTH, expand=True, padx=12, pady=(0,12))
                
                video_file = getattr(self, 'video_file', None)
                if video_file:
                    import os
                    ttk.Label(info_frame, text=f"File: {os.path.basename(video_file)}", font=("Arial", 9, "bold")).pack(anchor="w", pady=2)
                    ttk.Label(info_frame, text=f"Path: {video_file}", foreground="gray", wraplength=400).pack(anchor="w", pady=2)
                else:
                    ttk.Label(info_frame, text="No video loaded", foreground="gray").pack(anchor="w", pady=2)
                    ttk.Label(info_frame, text="Use File > Open Audio/Video to load a video file.", foreground="gray").pack(anchor="w", pady=2)
        except Exception as e:
            ttk.Label(video_tab, text=f"Error initializing video settings: {e}", foreground="red").pack(anchor="w", pady=5)

        # MIDI Tab utilities
        midi_controls_frame = ttk.Frame(right_frame)
        midi_controls_frame.pack(fill=tk.X, pady=(10,0))

        # Test MIDI button (Windows native only)
        def test_midi():
            try:
                port = midi_var.get()
                if not port or port == "None":
                    messagebox.showwarning("MIDI", "Select a MIDI output device first")
                    return
                # Temporarily use selected port and send a short test note
                prev_port = self.midi_output_port
                self.midi_output_port = port
                note = self.last_test_midi_note
                channel = self.last_test_midi_channel
                if HAS_WINDOWS_MIDI and port.strip().startswith("["):
                    self._send_windows_midi_note(note=note, velocity=110, channel=channel, duration=0.2)
                elif HAS_MIDI_MIDO:
                    self._send_mido_note(note=note, velocity=110, channel=channel, duration=0.2)
                else:
                    messagebox.showwarning("MIDI", "No MIDI backend available")
                # Persist last used
                self.settings["last_test_midi_note"] = note
                self.settings["last_test_midi_channel"] = channel
                self._save_settings()
                self.midi_output_port = prev_port
                self._show_status(f"Sent test MIDI to {port}")
            except Exception as e:
                messagebox.showerror("MIDI Test Failed", str(e))
        ttk.Button(midi_controls_frame, text="Test MIDI", command=test_midi).pack(side=tk.LEFT)

        # Test All (enumerate Windows MIDI devices and send)
        def test_midi_all():
            try:
                devices = []
                if HAS_WINDOWS_MIDI:
                    devices = self._get_windows_midi_devices()
                elif HAS_MIDI_MIDO:
                    devices = self._get_mido_midi_devices()
                if not devices:
                    messagebox.showwarning("MIDI", "No Windows MIDI devices found")
                    return
                prev_port = self.midi_output_port
                for dev in devices:
                    try:
                        self.midi_output_port = dev
                        debug_log(f"DEBUG: TestAll sending to {dev}")
                        if HAS_WINDOWS_MIDI and str(dev).strip().startswith("["):
                            self._send_windows_midi_note(note=60, velocity=110, channel=1, duration=0.2)
                        elif HAS_MIDI_MIDO:
                            self._send_mido_note(note=60, velocity=110, channel=1, duration=0.2)
                    except Exception as e:
                        debug_log(f"DEBUG: TestAll error for {dev}: {e}")
                self.midi_output_port = prev_port
                self._show_status("Sent test MIDI to all Windows devices")
            except Exception as e:
                messagebox.showerror("MIDI Test Failed", str(e))
        ttk.Button(midi_controls_frame, text="Test All MIDI", command=test_midi_all).pack(side=tk.LEFT, padx=6)

        # Quick controls to set last-used test note/channel
        controls = ttk.Frame(midi_controls_frame)
        controls.pack(fill=tk.X, pady=(8,0))
        ttk.Label(controls, text="Test Note:").pack(side=tk.LEFT)
        test_note_var = tk.IntVar(value=self.last_test_midi_note)
        ttk.Spinbox(controls, from_=0, to=127, textvariable=test_note_var, width=6).pack(side=tk.LEFT, padx=4)
        ttk.Label(controls, text="Channel:").pack(side=tk.LEFT, padx=(10,0))
        test_chan_var = tk.IntVar(value=self.last_test_midi_channel)
        ttk.Spinbox(controls, from_=1, to=16, textvariable=test_chan_var, width=6).pack(side=tk.LEFT, padx=4)
        # Test parameters are saved when test buttons are clicked

        # Removed per request: SMPTE settings are saved via Apply All
        
        # OSC tab - OSC Network Interface
        osc_frame = ttk.LabelFrame(osc_tab, text="OSC Network Interface", padding=10, style="Panel.TLabelframe")
        osc_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=10)
        try:
            osc_interfaces = socket.gethostbyname_ex(socket.gethostname())[2]
            osc_interfaces = list(set(["0.0.0.0"] + osc_interfaces))
        except Exception:
            osc_interfaces = ["0.0.0.0"]
        if not hasattr(self, "osc_network_interface"):
            self.osc_network_interface = self.settings.get("osc_network_interface", "0.0.0.0")
        osc_net_var = tk.StringVar(value=self.osc_network_interface)
        osc_row = ttk.Frame(osc_frame, style="Panel.TFrame")
        osc_row.pack(fill=tk.X)
        ttk.Label(osc_row, text="Interface:").pack(side=tk.LEFT, padx=(0,8))
        osc_combo = ttk.Combobox(osc_row, textvariable=osc_net_var, values=osc_interfaces, state="readonly", width=18)
        osc_combo.pack(side=tk.LEFT)
        def _on_osc_change(*_):
            try:
                self.osc_network_interface = str(osc_net_var.get())
                if isinstance(getattr(self, 'settings', None), dict):
                    self.settings['osc_network_interface'] = self.osc_network_interface
                    self._save_settings()
            except Exception:
                pass
        try:
            osc_net_var.trace_add('write', _on_osc_change)
        except Exception:
            pass

        # OSC Listener controls
        listener_frame = ttk.LabelFrame(osc_tab, text="OSC Listener", padding=10, style="Panel.TLabelframe")
        listener_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=(0,10))

        # Enable toggle
        osc_enable_var = tk.BooleanVar(value=bool(getattr(self, 'osc_listener_enabled', False)))
        def _on_osc_enable_toggle(*_):
            try:
                self.osc_listener_enabled = bool(osc_enable_var.get())
                if isinstance(getattr(self, 'settings', None), dict):
                    self.settings['osc_listener_enabled'] = self.osc_listener_enabled
                    self._save_settings()
                if self.osc_listener_enabled:
                    self._ensure_osc_listener_running()
                else:
                    self._stop_osc_listener()
            except Exception:
                pass
        try:
            osc_enable_var.trace_add('write', _on_osc_enable_toggle)
        except Exception:
            pass
        enable_row = ttk.Frame(listener_frame, style="Panel.TFrame")
        enable_row.pack(fill=tk.X, pady=(0,6))
        ttk.Checkbutton(enable_row, text="Enable OSC Listener", variable=osc_enable_var).pack(side=tk.LEFT)

        # Port entry
        port_row = ttk.Frame(listener_frame, style="Panel.TFrame")
        port_row.pack(fill=tk.X)
        ttk.Label(port_row, text="Port:").pack(side=tk.LEFT, padx=(0,8))
        osc_port_var = tk.IntVar(value=int(getattr(self, 'osc_listener_port', 8000)))
        def _on_osc_port_change(*_):
            try:
                val = int(osc_port_var.get())
                if val < 1 or val > 65535:
                    return
                changed = (int(getattr(self, 'osc_listener_port', 8000)) != val)
                self.osc_listener_port = val
                if isinstance(getattr(self, 'settings', None), dict):
                    self.settings['osc_listener_port'] = val
                    self._save_settings()
                if changed and bool(getattr(self, 'osc_listener_enabled', False)):
                    # restart listener
                    self._stop_osc_listener()
                    self._start_osc_listener()
            except Exception:
                pass
        try:
            osc_port_var.trace_add('write', _on_osc_port_change)
        except Exception:
            pass
        ttk.Spinbox(port_row, from_=1, to=65535, textvariable=osc_port_var, width=10).pack(side=tk.LEFT)

        # Live log
        log_row = ttk.Frame(listener_frame, style="Panel.TFrame")
        log_row.pack(fill=tk.BOTH, expand=True, pady=(8,0))
        log_scroll = ttk.Scrollbar(log_row, orient=tk.VERTICAL)
        txt = tk.Text(log_row, height=10, wrap='none', yscrollcommand=log_scroll.set)
        log_scroll.config(command=txt.yview)
        txt.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        log_scroll.pack(side=tk.RIGHT, fill=tk.Y)
        self.osc_log_text = txt
        btns = ttk.Frame(listener_frame, style="Panel.TFrame")
        btns.pack(fill=tk.X, pady=(6,0))
        def _clear_log():
            try:
                if self.osc_log_text:
                    self.osc_log_text.delete('1.0', 'end')
            except Exception:
                pass
        ttk.Button(btns, text="Clear Log", command=_clear_log).pack(side=tk.LEFT)
        
        # Add Close button at bottom of dialog
        close_frame = ttk.Frame(settings_win, style="Panel.TFrame")
        close_frame.pack(fill=tk.X, padx=12, pady=(0, 12))
        ttk.Button(close_frame, text="Close", command=on_close).pack(side=tk.RIGHT)
        
        # Bind Escape to close dialog
        settings_win.bind("<Escape>", lambda e: on_close())

    def _open_smpte_settings_dialog(self):
        """Open a dedicated dialog for SMPTE/LTC configuration."""
        try:
            dlg = tk.Toplevel(self.root)
            dlg.title("SMPTE / LTC Settings")
            try:
                dlg.geometry("520x360")
            except Exception:
                pass
            dlg.transient(self.root)
            dlg.grab_set()
            frame = ttk.Frame(dlg, padding=12)
            frame.pack(fill=tk.BOTH, expand=True)
            # This dialog is currently unused; settings are managed in the tabbed Preferences
            ttk.Label(frame, text="SMPTE settings are available in Settings → SMPTE / LTC").pack(anchor="w")
            ttk.Button(frame, text="Close", command=dlg.destroy).pack(anchor="e", pady=(12,0))
        except Exception:
            pass

        
    def _init_theme_styles(self):
        try:
            theme = getattr(self, 'theme', 'dark')
            dark = str(theme).lower() == 'dark'
            # Centralized colors used for tk widgets
            self._c_bg = '#1e1e1e' if dark else '#ffffff'
            self._c_panel_bg = '#252526' if dark else '#ffffff'
            self._c_panel_dark = '#2b2b2b' if dark else '#e0e0e0'
            self._c_fg = '#e6e6e6' if dark else '#000000'
            self._c_muted = '#b0b0b0' if dark else '#333333'
            # Button colors for dialogs
            self._c_button_bg = '#404040' if dark else '#e0e0e0'
            self._c_button_fg = '#ffffff' if dark else '#000000'
            self._c_button_frame_bg = '#2b2b2b' if dark else '#f0f0f0'
            self._c_entry_bg = '#3c3c3c' if dark else '#ffffff'
            self._c_entry_fg = '#ffffff' if dark else '#000000'
            # ttk styles for containers
            if not hasattr(self, 'style'):
                self.style = ttk.Style()
            self.style.configure('Panel.TFrame', background=self._c_panel_bg)
            self.style.configure('Panel.TLabelframe', background=self._c_panel_bg)
            self.style.configure('Panel.TLabelframe.Label', background=self._c_panel_bg, foreground=self._c_fg)
            # Ensure default ttk labels/buttons have readable foreground
            try:
                self.style.configure('TLabel', foreground=self._c_fg)
            except Exception:
                pass
            try:
                self.style.configure('TButton', foreground=self._c_fg)
            except Exception:
                pass
        except Exception:
            pass

    def _restyle_widgets(self):
        """Apply current theme colors to existing tk widgets that don't follow ttk themes."""
        try:
            # Settings/status label (if exists)
            if hasattr(self, '_status_label') and self._status_label:
                try:
                    self._status_label.configure(bg=("#333" if self.theme == 'dark' else self._c_panel_bg), fg=("white" if self.theme == 'dark' else self._c_fg))
                except Exception:
                    pass
            # Paned window background
            if hasattr(self, 'paned_window') and self.paned_window:
                try:
                    self.paned_window.configure(bg=self._c_panel_bg)
                except Exception:
                    pass
            # Monitor header
            if hasattr(self, '_monitor_header') and self._monitor_header:
                try:
                    self._monitor_header.configure(bg=self._c_panel_bg)
                    for w in self._monitor_header.winfo_children():
                        try:
                            w.configure(bg=self._c_panel_bg)
                        except Exception:
                            pass
                except Exception:
                    pass
            # Timecode container + label
            if hasattr(self, 'monitor_timecode_container') and self.monitor_timecode_container:
                try:
                    # ttk container uses style; no bg set
                    pass
                except Exception:
                    pass
            if hasattr(self, 'monitor_timecode_label') and self.monitor_timecode_label:
                try:
                    self.monitor_timecode_label.configure(bg=self._c_panel_bg, fg=self._c_fg)
                except Exception:
                    pass
            # Monitor activity block
            for name in ('monitor_activity_frame','monitor_midi_col','monitor_osc_col'):
                try:
                    obj = getattr(self, name, None)
                    if obj:
                        obj.configure(bg=self._c_panel_bg)
                except Exception:
                    pass
            for name in ('monitor_midi_last_label','monitor_osc_last_label'):
                try:
                    obj = getattr(self, name, None)
                    if obj:
                        obj.configure(bg=self._c_panel_bg, fg=self._c_muted)
                except Exception:
                    pass
            # Monitor header text and canvas
            if hasattr(self, 'monitor_channels_header') and self.monitor_channels_header:
                try:
                    self.monitor_channels_header.configure(bg=self._c_panel_bg, fg=self._c_fg)
                except Exception:
                    pass
            if hasattr(self, '_monitor_canvas') and self._monitor_canvas:
                try:
                    self._monitor_canvas.configure(bg=self._c_panel_bg)
                except Exception:
                    pass
            # Capture indicator
            if hasattr(self, 'capture_indicator') and self.capture_indicator:
                try:
                    if str(self.capture_indicator.cget('text')).upper().startswith('CAPTURE OFF'):
                        self.capture_indicator.configure(bg=self._c_panel_dark, fg=("lightgray" if self.theme=='dark' else "#333333"))
                except Exception:
                    pass
            # Settings window (if open)
            try:
                # If a settings_win exists in scope, it will be themed on open
                pass
            except Exception:
                pass
        except Exception:
            pass

    def _apply_theme(self, theme: str):
        """Switch theme (light/dark), update styles, and restyle non-ttk widgets."""
        try:
            self.theme = str(theme or self.theme)
        except Exception:
            pass
        try:
            import sv_ttk
            try:
                sv_ttk.set_theme(self.theme)
            except Exception:
                if str(self.theme).lower() == 'dark':
                    try:
                        sv_ttk.use_dark_theme()
                    except Exception:
                        pass
                else:
                    try:
                        sv_ttk.use_light_theme()
                    except Exception:
                        pass
        except Exception:
            pass
        try:
            self._init_theme_styles()
            self._restyle_widgets()
            # Refresh view to repaint canvas regions
            try:
                self._update_canvas_view()
            except Exception:
                pass
        except Exception:
            pass

    
    def _setup_ui(self):
        """Build the main UI with menu bar, timeline canvas, controls, and monitor."""
        # Configure theme-aware base styles for panels
        try:
            self._init_theme_styles()
        except Exception:
            pass
        # Menu bar
        menu_bar = tk.Menu(self.root)
        self.root.config(menu=menu_bar)
        
        file_menu = tk.Menu(menu_bar, tearoff=0)
        menu_bar.add_cascade(label="File", menu=file_menu)
        file_menu.add_command(label="New Timeline", command=self._new_timeline)
        file_menu.add_command(label="Open Timeline", command=self._open_timeline)
        file_menu.add_command(label="Save Timeline", command=self._save_timeline)
        file_menu.add_command(label="Save Timeline As...", command=self._save_timeline_as)
        file_menu.add_separator()
        file_menu.add_command(label="Exit", command=self._on_exit)
        
        record_menu = tk.Menu(menu_bar, tearoff=0)
        # Start recording with Art-Net output muted, like the toolbar's Quiet button
        def _menu_record_quiet():
            try:
                self.artnet_output_muted = True
                debug_log("Art-Net output muted for quiet recording (menu)")
            except Exception:
                pass
            try:
                self._start_recording()
            except Exception:
                pass
        record_menu.add_command(label="Record Quiet (Mute Output)", command=_menu_record_quiet)
        record_menu.add_command(label="Start Recording Artnet", command=self._start_recording, accelerator="A")
        record_menu.add_command(label="Stop Recording Artnet", command=self._stop_recording)
        # Bind keyboard shortcut for starting Art-Net recording
        def _on_a(event=None):
            # Check if dialog is open first
            if getattr(self, '_dialog_open', False):
                return "break"
            # Then check if focus is in a text widget or dialog
            try:
                w = self.root.focus_get()
                if w is not None:
                    # Check if focus is in a Toplevel (dialog)
                    try:
                        if w.winfo_toplevel() != self.root:
                            return "break"
                    except Exception:
                        pass
                    # Check if focus is in a text entry widget
                    cls = str(getattr(w, 'winfo_class', lambda: '')())
                    if cls in ("Entry", "TEntry", "Text", "Spinbox", "TSpinbox", "Combobox", "TCombobox"):
                        return "break"
            except Exception:
                pass
            self._start_recording()
            return "break"
        try:
            self.root.bind("<a>", _on_a)
        except Exception:
            pass
        # Bind copy/paste shortcuts for markers (use bind_all to catch regardless of focus)
        try:
            self.root.bind_all("<Control-c>", lambda e: (self._copy_selected_marker(), "break"))
            # Support both lower and upper variants for paste shortcuts
            self.root.bind_all("<Control-p>", lambda e: (self._paste_marker_at_playhead(), "break"))
            self.root.bind_all("<Control-P>", lambda e: (self._paste_marker_at_playhead(), "break"))
            self.root.bind_all("<Control-v>", lambda e: (self._paste_marker_at_playhead(), "break"))
            self.root.bind_all("<Control-V>", lambda e: (self._paste_marker_at_playhead(), "break"))
        except Exception:
            pass
        
        settings_menu = tk.Menu(menu_bar, tearoff=0)
        settings_menu.add_command(label="Timeline Preferences...", command=self._open_settings)
        settings_menu.add_separator()
        settings_menu.add_command(label="Network", command=lambda: self._open_settings('network'))
        settings_menu.add_command(label="Audio", command=lambda: self._open_settings('audio'))
        settings_menu.add_command(label="Video", command=lambda: self._open_settings('video'))
        settings_menu.add_separator()
        settings_menu.add_command(label="MIDI", command=lambda: self._open_settings('midi'))
        settings_menu.add_command(label="MIDI Output", command=lambda: self._open_settings('midi_output'))
        settings_menu.add_command(label="Timecode", command=lambda: self._open_settings('timecode'))
        settings_menu.add_command(label="OSC", command=lambda: self._open_settings('osc'))
        settings_menu.add_separator()
        settings_menu.add_command(label="Appearance", command=lambda: self._open_settings('appearance'))
        
        edit_menu = tk.Menu(menu_bar, tearoff=0)
        edit_menu.add_command(label="Add MIDI Marker", command=self._add_midi_marker, accelerator="M")
        edit_menu.add_command(label="Add OSC Marker", command=self._add_osc_marker, accelerator="O")
        edit_menu.add_command(label="Add TTS Marker", command=self._add_tts_marker, accelerator="T")
        edit_menu.add_separator()
        edit_menu.add_command(label="Delete Marker", command=self._delete_marker)
        edit_menu.add_separator()
        edit_menu.add_command(label="Edit Session Priorities", command=self._edit_session_priorities)
        edit_menu.add_command(label="DMX Channel Filter", command=self._open_dmx_filter)
        edit_menu.add_separator()
        edit_menu.add_command(label="Redo", command=self._redo, accelerator="Ctrl+Y")
        edit_menu.add_command(label="Rename Lane", command=self._rename_lane)
        edit_menu.add_command(label="Rename Session", command=self._rename_session)
        edit_menu.add_separator()
        edit_menu.add_command(label="Undo", command=self._undo, accelerator="Ctrl+Z")
        self.root.bind("<Control-z>", lambda e: self._undo())
        self.root.bind("<Control-y>", lambda e: self._redo())
        # Bind 'm' to add MIDI marker; remove conflicting plain marker hotkey
        def _on_m(event=None):
            if getattr(self, '_dialog_open', False) or _kb_in_dialog_or_text():
                return
            self._add_midi_marker()
        self.root.bind("<m>", _on_m)
        # Bind 'f' to zoom fit the timeline
        try:
            self.root.bind("<f>", lambda e: self._zoom_fit())
        except Exception:
            pass
        # Bind arrow keys to nudge playhead
        try:
            self.root.bind("<Left>", lambda e: self._nudge_playhead(-self._playhead_nudge_amount()))
            self.root.bind("<Right>", lambda e: self._nudge_playhead(self._playhead_nudge_amount()))
        except Exception:
            pass

        # Bind 'r' to rewind timeline (to start)
        try:
            def _rewind(_e=None):
                try:
                    # Rewind to start (0s). If SMPTE markers exist and start > 0, use earliest SMPTE start.
                    t0 = 0.0
                    try:
                        if getattr(self, 'smpte_markers', []):
                            t0 = float(min(m.get('t', 0.0) for m in self.smpte_markers))
                    except Exception:
                        t0 = 0.0
                    self.playhead_pos = float(t0)
                    self._update_canvas_view()
                except Exception:
                    pass
            self.root.bind("<r>", _rewind)
            self.root.bind("<KeyPress-R>", _rewind)
        except Exception:
            pass

        # Prompt to save on window close via unified exit handler
        try:
            self.root.protocol("WM_DELETE_WINDOW", self._on_exit)
        except Exception:
            pass
        
        playback_menu = tk.Menu(menu_bar, tearoff=0)
        playback_menu.add_command(label="Clear Loop", command=self._clear_loop)
        playback_menu.add_command(label="Set Loop In Point", command=self._set_loop_in, accelerator="Ctrl+I")
        playback_menu.add_command(label="Set Loop Out Point", command=self._set_loop_out, accelerator="Ctrl+O")
        playback_menu.add_command(label="Toggle Loop", command=self._toggle_loop, accelerator="L")
        def _kb_in_dialog_or_text():
            try:
                w = self.root.focus_get()
                if w is not None:
                    try:
                        if w.winfo_toplevel() is not self.root:
                            return True
                    except Exception:
                        pass
                    cls = str(getattr(w, 'winfo_class', lambda: '')())
                    if cls in ("Entry", "TEntry", "Text", "Spinbox", "TSpinbox", "Combobox", "TCombobox"):
                        return True
            except Exception:
                pass
            return False

        def _on_ctrl_i(event=None):
            if _kb_in_dialog_or_text():
                return
            try:
                self._set_loop_in()
            except Exception:
                pass
            return "break"
        def _on_ctrl_o(event=None):
            if _kb_in_dialog_or_text():
                return
            try:
                self._set_loop_out()
            except Exception:
                pass
            return "break"
        def _on_l(event=None):
            if _kb_in_dialog_or_text():
                return
            try:
                self._toggle_loop()
            except Exception:
                pass
            return "break"

        # Remap Loop In to Ctrl+I
        self.root.bind("<Control-i>", _on_ctrl_i)
        # Remap Loop Out to Ctrl+O so plain 'o' can add OSC markers
        self.root.bind("<Control-o>", _on_ctrl_o)
        self.root.bind("<l>", _on_l)
        # Bind Delete key to remove selected items (OSC/MIDI/session/frame)
        try:
            self.root.bind("<Delete>", self._on_delete_key)
        except Exception:
            pass
        # Space bar toggles play/pause
        def _toggle_play_pause(event=None):
            try:
                debug_log("KEY: space toggler invoked")
            except Exception:
                pass
            try:
                if self.is_playing:
                    # Mark as user-initiated so pause guard allows it
                    try:
                        self._user_initiated_pause = True
                        debug_log("PLAY PAUSE: user-initiated via spacebar")
                    except Exception:
                        pass
                    self._pause()
                else:
                    try:
                        debug_log("PLAY: user-initiated via spacebar")
                    except Exception:
                        pass
                    self._play()
            except Exception:
                pass
        # Bind globally and prevent default widget Space handling
        def _on_space(event=None):
            # Check explicit dialog flag first
            if getattr(self, '_dialog_open', False):
                return
            
            try:
                w = self.root.focus_get()
                if w is not None:
                    # If focus is inside a dialog (toplevel != root), don't toggle playback
                    try:
                        if w.winfo_toplevel() is not self.root:
                            return  # allow default handling (e.g., enter space in Entry)
                    except Exception:
                        pass
                    # If typing in text-like widgets, allow space character
                    cls = str(getattr(w, 'winfo_class', lambda: '')())
                    if cls in ("Entry", "TEntry", "Text", "Spinbox", "TSpinbox", "Combobox", "TCombobox"):
                        return
            except Exception:
                pass
            # If any modal dialog has an active grab, or any non-root Toplevel is visible,
            # avoid toggling playback so dialog editing isn't interrupted by Space.
            try:
                gc = self.root.grab_current()
                if gc is not None:
                    try:
                        if gc.winfo_toplevel() is not self.root:
                            return
                    except Exception:
                        pass
            except Exception:
                pass
            try:
                for child in self.root.winfo_children():
                    try:
                        # Skip video preview window - hotkeys should work with it open
                        if child is getattr(self, '_video_preview_window', None):
                            continue
                        if isinstance(child, tk.Toplevel) and child.winfo_viewable():
                            return
                    except Exception:
                        pass
            except Exception:
                pass
            try:
                debug_log("KEY: space pressed")
            except Exception:
                pass
            _toggle_play_pause()
            return "break"
        self.root.bind_all("<space>", _on_space)
        # Disable Space activation on button classes globally
        try:
            self.root.bind_class("TButton", "<space>", lambda e: "break")
            self.root.bind_class("Button", "<space>", lambda e: "break")
        except Exception:
            pass

        # Ensure buttons are never tab-stops to avoid Space activating them
        try:
            for widget in self.root.winfo_children():
                for child in widget.winfo_children():
                    if isinstance(child, (tk.Button, ttk.Button)):
                        try:
                            child.configure(takefocus=0)
                        except Exception:
                            pass
        except Exception:
            pass
        
        view_menu = tk.Menu(menu_bar, tearoff=0)
        view_menu.add_command(label="Fit Timeline", command=self._zoom_fit)
        view_menu.add_command(label="Log", command=self._show_log_viewer)
        view_menu.add_command(label="MTC Generator", command=self._open_mtc_generator_window)
        view_menu.add_separator()
        view_menu.add_command(label="Show Video Preview", command=self._toggle_video_preview)
        view_menu.add_separator()
        view_menu.add_command(label="Zoom In", command=lambda: self._zoom(10), accelerator="+")
        view_menu.add_command(label="Zoom Out", command=lambda: self._zoom(-10), accelerator="-")
        # View mode: mutually exclusive radiobuttons with check mark
        try:
            self.view_mode_var = tk.StringVar(value=str(getattr(self, 'monitor_mode', 'monitor')))
        except Exception:
            self.view_mode_var = tk.StringVar(value='monitor')
        def _set_palette_mode():
            try:
                self.view_mode_var.set('palette')
            except Exception:
                pass
            self._show_palette()
        def _set_channels_mode():
            try:
                self.view_mode_var.set('monitor')
            except Exception:
                pass
            self._show_channel_monitor()
        try:
            view_menu.add_radiobutton(label="Show Palette", variable=self.view_mode_var, value='palette', command=_set_palette_mode)
            view_menu.add_radiobutton(label="Show Channels", variable=self.view_mode_var, value='monitor', command=_set_channels_mode)
        except Exception:
            # Fallback: commands without radiobutton state
            view_menu.add_command(label="Show Palette", command=_set_palette_mode)
            view_menu.add_command(label="Show Channels", command=_set_channels_mode)
        # Keyboard shortcut remains available
        self.root.bind("<Control-m>", lambda e: self._toggle_monitor())

        # Help menu with Shortcuts
        help_menu = tk.Menu(menu_bar, tearoff=0)
        help_menu.add_command(label="User Manual...", command=self._show_user_manual)
        help_menu.add_separator()
        help_menu.add_command(label="About", command=self._show_about)
        help_menu.add_command(label="Shortcuts", command=self._show_keyboard_shortcuts)
        # Diagnostic: Test Filter dialog to compare two DMX snapshots
        help_menu.add_command(label="Test Filter", command=self._show_test_filter)

        # Arrange menu bar order: File, Edit, View, Playback, Record, Settings, Help
        try:
            # Re-attach menus in desired order
            menu_bar.delete(0, tk.END)
        except Exception:
            pass
        menu_bar.add_cascade(label="File", menu=file_menu)
        menu_bar.add_cascade(label="Edit", menu=edit_menu)
        menu_bar.add_cascade(label="View", menu=view_menu)
        menu_bar.add_cascade(label="Playback", menu=playback_menu)
        # Record as top-level after Playback
        menu_bar.add_cascade(label="Record", menu=record_menu)
        menu_bar.add_cascade(label="Settings", menu=settings_menu)
        menu_bar.add_cascade(label="Help", menu=help_menu)

        # Keyboard zoom shortcuts: '+' to zoom in, '-' to zoom out
        def _on_zoom_in(event=None):
            # Avoid triggering while typing in text-like widgets or dialogs
            if _kb_in_dialog_or_text():
                return
            try:
                self._zoom(10)
            except Exception:
                pass
            return "break"
        def _on_zoom_out(event=None):
            if _kb_in_dialog_or_text():
                return
            try:
                self._zoom(-10)
            except Exception:
                pass
            return "break"
        # Bind common keysyms including keypad variants; use bind_all so focus doesn't block
        try:
            # Plus can arrive as 'plus', 'Shift-=' on US keyboards, and keypad add
            self.root.bind_all("<KeyPress-plus>", _on_zoom_in)
            self.root.bind_all("<KeyPress-=>", _on_zoom_in)  # Shift+='+'
            self.root.bind_all("<KP_Add>", _on_zoom_in)
            # Minus and keypad subtract
            self.root.bind_all("<KeyPress-minus>", _on_zoom_out)
            self.root.bind_all("<KP_Subtract>", _on_zoom_out)
        except Exception:
            pass
        
        # Main container (remove top padding to pull UI up under menu)
        main_frame = ttk.Frame(self.root, style="Panel.TFrame")
        main_frame.pack(fill=tk.BOTH, expand=True, padx=5, pady=(0, 5))
        
        # Header with logo and title
        header_frame = ttk.Frame(main_frame, style="Panel.TFrame")
        header_frame.pack(fill=tk.X, pady=(0, 4))
        # Load logo if available (prefer PIL for smoother scaling)
        self._header_logo_img = None
        try:
            logo_candidates = [
                os.path.join(os.path.dirname(__file__), "logo.png"),
                os.path.join(os.path.dirname(__file__), "assets", "logo.png"),
                os.path.join(os.path.dirname(os.path.dirname(__file__)), "logo.png"),
            ]
            for p in logo_candidates:
                if os.path.exists(p):
                    # Prefer PIL for high-quality resize preserving aspect ratio
                    try:
                        from PIL import Image, ImageTk
                        im = Image.open(p).convert("RGBA")
                        # Target max height 80px, width up to 300px (larger)
                        target_h, target_w = 80, 300
                        im.thumbnail((target_w, target_h), resample=Image.LANCZOS)
                        self._header_logo_img = ImageTk.PhotoImage(im)
                        break
                    except Exception:
                        # Fallback to Tk PhotoImage without rough subsampling if small enough
                        try:
                            img = tk.PhotoImage(file=p)
                            if img.height() > target_h or img.width() > target_w:
                                # As last resort, apply integer subsample to reduce size
                                h_factor = max(1, img.height() // target_h)
                                w_factor = max(1, img.width() // target_w)
                                factor = max(1, min(h_factor, w_factor))
                                img = img.subsample(factor)
                            self._header_logo_img = img
                            break
                        except Exception:
                            self._header_logo_img = None
        except Exception:
            self._header_logo_img = None
        # Logo in header removed per request; using space for toolbar + status controls
        # Define a larger, touch-friendly style for toolbar buttons
        try:
            self._toolbar_button_font = getattr(self, '_toolbar_button_font', ("Segoe UI", 11, "bold"))
            style = ttk.Style()
            style.configure("Toolbar.TButton", padding=(10, 8), font=self._toolbar_button_font)
        except Exception:
            pass
        # Transport toolbar moved INTO header to eliminate extra gap under menu
        toolbar_frame = ttk.Frame(header_frame, style="Panel.TFrame")
        toolbar_frame.pack(side=tk.LEFT, fill=tk.X, expand=True, pady=0)
        # Right-side compact panel for status controls
        right_panel = ttk.Frame(header_frame)
        right_panel.pack(side=tk.RIGHT)
        # (Temporary pane info button removed)
        
        # Wrap commands to add visual feedback and user-initiated pause
        def _on_rewind_click():
            try:
                if hasattr(self, 'rewind_btn'):
                    self._flash_button(self.rewind_btn, "ToolbarRewindActive.TButton", 160)
            except Exception:
                pass
            self._rewind()
        def _on_play_click():
            self._play()
        def _on_pause_click():
            try:
                self._user_initiated_pause = True
            except Exception:
                pass
            self._pause()
        def _on_stop_click():
            self._stop()

        # Use tk.Buttons for reliable background color control across themes
        def _palette():
            dark = getattr(self, 'theme', 'dark') == 'dark'
            return {
                'normal_bg': '#424242' if dark else '#e0e0e0',
                'normal_fg': 'white' if dark else '#222222',
                'play_bg': '#2e7d32',
                'pause_bg': '#f9a825',
                'stop_bg': '#c62828',
                'rewind_bg': '#1565c0',
                'active_fg_dark': 'white',
                'active_fg_light': '#1b1b1b',
            }
        _pal = _palette()
        common_btn = dict(font=self._toolbar_button_font, padx=12, pady=8, relief=tk.RAISED, bd=2, takefocus=0)
        self.rewind_btn = tk.Button(toolbar_frame, text="⏮ Rewind", command=_on_rewind_click,
                                    bg=_pal['normal_bg'], fg=_pal['normal_fg'], activebackground=_pal['rewind_bg'],
                                    activeforeground=_pal['active_fg_dark'], **common_btn)
        self.rewind_btn.pack(side=tk.LEFT, padx=2)
        self.play_btn = tk.Button(toolbar_frame, text="▶ Play", command=_on_play_click,
                                  bg=_pal['normal_bg'], fg=_pal['normal_fg'], activebackground=_pal['play_bg'],
                                  activeforeground=_pal['active_fg_dark'], **common_btn)
        self.play_btn.pack(side=tk.LEFT, padx=2)
        self.pause_btn = tk.Button(toolbar_frame, text="⏸ Pause", command=_on_pause_click,
                                   bg=_pal['normal_bg'], fg=_pal['normal_fg'], activebackground=_pal['pause_bg'],
                                   activeforeground=_pal['active_fg_light'], **common_btn)
        self.pause_btn.pack(side=tk.LEFT, padx=2)
        self.stop_btn = tk.Button(toolbar_frame, text="⏹ Stop", command=_on_stop_click,
                                  bg=_pal['normal_bg'], fg=_pal['normal_fg'], activebackground=_pal['stop_bg'],
                                  activeforeground=_pal['active_fg_dark'], **common_btn)
        self.stop_btn.pack(side=tk.LEFT, padx=2)
        # (Removed) Quick action: Add TTS Marker button
        # Record toggle button (single button: click to start/stop)
        def _toggle_recording():
            try:
                if not self.recording:
                    self._start_recording()
                    # Update button only if recording actually started
                    if self.recording:
                        try:
                            self.record_btn.configure(text="● Recording", bg="#c62828", fg="white", activebackground="#b71c1c", activeforeground="white")
                        except Exception:
                            pass
                else:
                    self._stop_recording()
                    try:
                        self.record_btn.configure(text="● Record", bg="#424242", fg="white", activebackground="#2c2c2c", activeforeground="white")
                    except Exception:
                        pass
            except Exception:
                pass
        self.record_btn = tk.Button(toolbar_frame, text="● Record", command=_toggle_recording, takefocus=0,
                        bg="#424242", fg="white", activebackground="#2c2c2c", activeforeground="white", width=12,
                        relief=tk.RAISED, bd=2, font=getattr(self, '_toolbar_button_font', ("Segoe UI", 11, "bold")),
                        padx=12, pady=8)
        # Quiet record button: mutes outgoing Art-Net while capturing
        def _start_recording_quiet():
            try:
                self.artnet_output_muted = True
                debug_log("Art-Net output muted for quiet recording")
            except Exception:
                pass
            try:
                if not getattr(self, 'recording', False):
                    self._start_recording()
                    if self.recording:
                        try:
                            self.record_quiet_btn.configure(text="● Recording (Quiet)", bg="#c62828", fg="white", activebackground="#b71c1c", activeforeground="white")
                        except Exception:
                            pass
                else:
                    # already recording; keep muted state
                    pass
            except Exception:
                pass
        self.record_quiet_btn = tk.Button(toolbar_frame, text="● Record (Quiet)", command=_start_recording_quiet, takefocus=0,
                          bg="#424242", fg="white", activebackground="#2c2c2c", activeforeground="white", width=16,
                          relief=tk.RAISED, bd=2, font=getattr(self, '_toolbar_button_font', ("Segoe UI", 11, "bold")),
                          padx=12, pady=8)
        self.record_quiet_btn.pack(side=tk.LEFT, padx=8)
        self.record_btn.pack(side=tk.LEFT, padx=8)
        
        # MIDI Clock indicator
        try:
            ttk.Separator(toolbar_frame, orient=tk.VERTICAL).pack(side=tk.LEFT, fill=tk.Y, padx=6)
        except Exception:
            pass
        try:
            dark = getattr(self, 'theme', 'dark') == 'dark'
            self.midi_clock_indicator = tk.Label(
                toolbar_frame,
                text="⏱ MIDI Clock",
                bg="#424242" if dark else "#e0e0e0",
                fg="#666666",  # Inactive gray
                font=("Segoe UI", 9),
                relief=tk.GROOVE,
                width=12,
                padx=8,
                pady=6
            )
            self.midi_clock_indicator.pack(side=tk.LEFT, padx=4)
        except Exception:
            pass
        
        # MTC Input indicator - shows incoming timecode
        try:
            dark = getattr(self, 'theme', 'dark') == 'dark'
            self.mtc_input_indicator = tk.Label(
                toolbar_frame,
                text="MTC: --:--:--:--",
                bg="#424242" if dark else "#e0e0e0",
                fg="#666666",  # Inactive gray
                font=("Courier", 10, "bold"),
                relief=tk.GROOVE,
                width=18,
                padx=8,
                pady=6
            )
            self.mtc_input_indicator.pack(side=tk.LEFT, padx=4)
            self._mtc_input_last_update = 0
        except Exception:
            pass
        
        # Move Zoom + Fit controls up into the transport toolbar (after Record)
        try:
            ttk.Separator(toolbar_frame, orient=tk.VERTICAL).pack(side=tk.LEFT, fill=tk.Y, padx=6)
        except Exception:
            pass
        ttk.Label(toolbar_frame, text="Zoom (+/-):").pack(side=tk.LEFT, padx=(6, 2))
        ttk.Button(toolbar_frame, text="-", command=lambda: self._zoom(-10), takefocus=0, style="Toolbar.TButton").pack(side=tk.LEFT)
        ttk.Button(toolbar_frame, text="+", command=lambda: self._zoom(10), takefocus=0, style="Toolbar.TButton").pack(side=tk.LEFT, padx=2)
        ttk.Button(toolbar_frame, text="Fit Timeline", command=self._zoom_fit, takefocus=0, style="Toolbar.TButton").pack(side=tk.LEFT, padx=6)
        # Secondary control panel (below toolbar)
        control_frame = ttk.Frame(main_frame, style="Panel.TFrame")
        control_frame.pack(fill=tk.X, pady=5)
        
        # Enable session priority checkbox (pack first since we're packing from right)
        def _toggle_priority():
            try:
                # Sync from UI variable to avoid accidental re-enabling
                cur = bool(self.session_priority_var.get()) if hasattr(self, 'session_priority_var') else self.session_priority_enabled
                self.session_priority_enabled = cur
                self.session_priority_var.set(self.session_priority_enabled)
                self._show_status("Session Priority ON" if self.session_priority_enabled else "Session Priority OFF")
                # Persist to settings to survive playback toggles
                try:
                    self.settings['session_priority_enabled'] = self.session_priority_enabled
                    with open(self.settings_file, 'w') as f:
                        import json
                        json.dump(self.settings, f, indent=2)
                except Exception:
                    pass
            except Exception:
                pass
        self.session_priority_var = tk.BooleanVar(value=self.session_priority_enabled)
        # Prevent keyboard focus so spacebar won't toggle it
        ttk.Checkbutton(right_panel, text="Session Priority", command=_toggle_priority, variable=self.session_priority_var, takefocus=0).pack(side=tk.RIGHT, padx=6)
        
        # Logging toggle (moved to header right panel)
        def _toggle_verbose():
            try:
                self.verbose_logging = not self.verbose_logging
                self.settings["verbose_logging"] = self.verbose_logging
                set_verbose_logging(self.verbose_logging)
                self._save_settings()
                # Update button color/state
                try:
                    if self.verbose_logging:
                        self.verbose_btn.configure(bg="#c62828", fg="white", activebackground="#b71c1c", activeforeground="white")
                        try:
                            debug_log("Verbose logging enabled")
                        except Exception:
                            pass
                    else:
                        self.verbose_btn.configure(bg="#424242", fg="white", activebackground="#2c2c2c", activeforeground="white")
                        try:
                            debug_log("Verbose logging disabled")
                        except Exception:
                            pass
                except Exception:
                    pass
                self._show_status("Verbose logging ON" if self.verbose_logging else "Verbose logging OFF")
            except Exception:
                pass
        # Use tk.Button so we can color it (ttk doesn't support bg easily)
        init_bg = "#c62828" if getattr(self, "verbose_logging", False) else "#424242"
        init_abg = "#b71c1c" if getattr(self, "verbose_logging", False) else "#2c2c2c"
        self.verbose_btn = tk.Button(right_panel, text="Verbose Log", command=_toggle_verbose, takefocus=0,
                                     bg=init_bg, fg="white", activebackground=init_abg, activeforeground="white", width=12,
                                     relief=tk.RAISED, bd=2)
        self.verbose_btn.pack(side=tk.RIGHT, padx=6)

        # Removed Capture indicator from top-right per request
        # Removed Ignore status label from top-right; keep refresher safe no-op if label absent
        def _refresh_ignore_status():
            try:
                if not hasattr(self, 'ignore_status') or self.ignore_status is None:
                    return
                if getattr(self, "ignored_on_capture_enabled", False):
                    uni_count = len([u for u, chans in getattr(self, "ignored_on_capture", {}).items() if chans])
                    ch_count = sum(len(chans) for chans in getattr(self, "ignored_on_capture", {}).values())
                    self.ignore_status.config(text=f"Ignore: {uni_count}U/{ch_count}ch", foreground="orange")
                else:
                    self.ignore_status.config(text="Ignore: OFF", foreground="lightgray")
            except Exception:
                pass
        self._refresh_ignore_status = _refresh_ignore_status
        self._refresh_ignore_status()
        
        # Zoom controls moved to toolbar above
        # Mark In/Out and Loop toggle buttons
        try:
            ttk.Button(control_frame, text="Mark In", command=self._set_mark_in).pack(side=tk.LEFT, padx=4)
            ttk.Button(control_frame, text="Mark Out", command=self._set_mark_out).pack(side=tk.LEFT, padx=4)
            self.loop_toggle_btn = ttk.Button(control_frame, text="Loop Disabled", command=self._toggle_loop_enabled)
            self.loop_toggle_btn.pack(side=tk.LEFT, padx=4)
        except Exception:
            pass
        # Quick-add marker buttons before the Song select area (ensure always visible)
        ttk.Button(control_frame, text="TTS Marker", command=self._add_tts_marker, takefocus=0).pack(side=tk.LEFT, padx=4)
        ttk.Button(control_frame, text="MIDI Marker", command=self._add_midi_marker, takefocus=0).pack(side=tk.LEFT, padx=4)
        ttk.Button(control_frame, text="OSC Marker", command=self._add_osc_marker, takefocus=0).pack(side=tk.LEFT, padx=4)
        
        # Art-Net lane management buttons in their own pane
        try:
            ttk.Separator(control_frame, orient=tk.VERTICAL).pack(side=tk.LEFT, fill=tk.Y, padx=6)
        except Exception:
            pass
        artnet_lane_frame = ttk.Frame(control_frame, style="Panel.TFrame")
        artnet_lane_frame.pack(side=tk.LEFT, padx=2)
        ttk.Button(artnet_lane_frame, text="Add Artnet Lane", command=self._add_artnet_lane, takefocus=0).pack(side=tk.LEFT, padx=4)
        ttk.Button(artnet_lane_frame, text="Remove Artnet Lane", command=self._remove_artnet_lane, takefocus=0).pack(side=tk.LEFT, padx=4)
        
        # Move Universe, Speed, Target IP controls to Monitor area
        self.universe_var = tk.StringVar(value=str(self.selected_universe))
        self.speed_var = tk.StringVar(value="1.0")
        self.target_var = tk.StringVar(value="255.255.255.255")
        
        ttk.Label(control_frame, text="Song:").pack(side=tk.LEFT, padx=(20, 2))
        ttk.Button(control_frame, text="Open Audio", command=self._open_audio, takefocus=0).pack(side=tk.LEFT, padx=2)
        self.audio_label = ttk.Label(control_frame, text="None", foreground="cyan", width=30)
        self.audio_label.pack(side=tk.LEFT, padx=2)
        
        # Timeline and monitor split with resizable divider
        # Use only supported options for PanedWindow (no highlightthickness/bd)
        self.paned_window = tk.PanedWindow(main_frame, orient=tk.HORIZONTAL, sashwidth=8,
                           bg=getattr(self, "_c_panel_bg", "#ffffff"))
        self.paned_window.pack(fill=tk.BOTH, expand=True)
        # When the PanedWindow (sash) is adjusted, always zoom-to-fit after it settles
        try:
            def _on_pane_configure(_evt=None):
                try:
                    # Debounce frequent configure events while dragging the sash
                    if hasattr(self, '_pane_fit_debounce_id') and self._pane_fit_debounce_id:
                        try:
                            self.root.after_cancel(self._pane_fit_debounce_id)
                        except Exception:
                            pass
                        self._pane_fit_debounce_id = None
                    def _do_fit():
                        try:
                            self._request_zoom_fit(80)
                        except Exception:
                            try:
                                self._zoom_fit()
                            except Exception:
                                pass
                    try:
                        self._pane_fit_debounce_id = self.root.after(150, _do_fit)
                    except Exception:
                        # Fallback to immediate
                        _do_fit()
                    # Also honor any explicitly requested fit-on-next-configure immediately
                    if getattr(self, '_fit_on_next_configure', False):
                        try:
                            self._request_zoom_fit(80)
                        except Exception:
                            try:
                                self._zoom_fit()
                            except Exception:
                                pass
                        self._fit_on_next_configure = False
                except Exception:
                    pass
            self.paned_window.bind('<Configure>', _on_pane_configure)
        except Exception:
            pass
        
        # Left: Timeline canvas
        self.timeline_frame = ttk.LabelFrame(self.paned_window, text="Timeline", height=400, style="Panel.TLabelframe")
        self.paned_window.add(self.timeline_frame, stretch="always")
        
        # Create a dedicated container so the scrollbar placement doesn't affect bottom info bar
        self.timeline_canvas_container = tk.Frame(self.timeline_frame, bg="#000000")
        self.timeline_canvas_container.pack(fill=tk.BOTH, expand=True)
        # Add vertical scrollbar on the LEFT and the canvas on the RIGHT within the container
        self.canvas = tk.Canvas(self.timeline_canvas_container, bg="#000000", height=300, cursor="crosshair", highlightthickness=0, bd=0)
        try:
            self.timeline_vscroll = ttk.Scrollbar(self.timeline_canvas_container, orient="vertical", command=self.canvas.yview)
            self.canvas.configure(yscrollcommand=self.timeline_vscroll.set)
            # Pack scrollbar on LEFT, canvas fills remaining space on RIGHT
            self.timeline_vscroll.pack(side="left", fill="y")
            self.canvas.pack(side="right", fill=tk.BOTH, expand=True)
        except Exception:
            # Fallback: pack canvas normally if scrollbar cannot be created
            self.canvas.pack(fill=tk.BOTH, expand=True)
        # Ensure an initial zoom-to-fit once the canvas is realized
        try:
            self._did_initial_fit = False
            def _on_canvas_configure(event):
                try:
                    if not getattr(self, '_did_initial_fit', False):
                        w = self.canvas.winfo_width()
                        if w and w > 0:
                            # Delay slightly to ensure layout settled and data possibly loaded
                            self.root.after(150, self._zoom_fit)
                            self._did_initial_fit = True
                    # If a fit was requested to run after the next size change, honor it now
                    if getattr(self, '_fit_on_next_configure', False):
                        try:
                            self._request_zoom_fit(100)
                        except Exception:
                            try:
                                self._zoom_fit()
                            except Exception:
                                pass
                        self._fit_on_next_configure = False
                except Exception:
                    pass
            self.canvas.bind('<Configure>', _on_canvas_configure)
            # Debounce expensive redraws during window/canvas resizing
            try:
                self._resize_debounce_id = None
                self._resizing = False
            except Exception:
                pass
            def _on_resize_configure(_evt=None):
                try:
                    self._resizing = True
                    if getattr(self, '_resize_debounce_id', None):
                        try:
                            self.root.after_cancel(self._resize_debounce_id)
                        except Exception:
                            pass
                    self._resize_debounce_id = self.root.after(150, _end_resize_debounce)
                    # If a fit was requested, honor it post-resize as well
                    if getattr(self, '_fit_on_next_configure', False):
                        try:
                            self._request_zoom_fit(120)
                        except Exception:
                            try:
                                self._zoom_fit()
                            except Exception:
                                pass
                        self._fit_on_next_configure = False
                except Exception:
                    pass
            def _end_resize_debounce():
                try:
                    self._resizing = False
                    self._resize_debounce_id = None
                    self._update_canvas_view()
                    # Always zoom-to-fit after pane/canvas resize so the track fills the view
                    try:
                        self._request_zoom_fit(80)
                    except Exception:
                        try:
                            self._zoom_fit()
                        except Exception:
                            pass
                except Exception:
                    pass
            # Bind on both container and canvas for robust detection
            try:
                self.timeline_canvas_container.bind('<Configure>', _on_resize_configure)
            except Exception:
                pass
            try:
                self.canvas.bind('<Configure>', _on_resize_configure)
            except Exception:
                pass
        except Exception:
            pass
        self.canvas.bind("<Button-1>", self._on_canvas_click)
        self.canvas.bind("<B1-Motion>", self._on_canvas_drag)
        self.canvas.bind("<ButtonRelease-1>", self._on_canvas_release)
        self.canvas.bind("<Motion>", self._on_canvas_motion)
        self.canvas.bind("<Button-3>", self._on_canvas_right_click)  # Right-click for delete
        # Removed tooltip hint on hover per request
        # Ctrl+MouseWheel zoom in/out, centered around playhead
        try:
            def _on_ctrl_wheel(event):
                try:
                    if getattr(event, "delta", 0) > 0:
                        self._zoom(10)
                    else:
                        self._zoom(-10)
                except Exception:
                    pass
                return "break"
            # Windows/macOS wheel
            self.canvas.bind("<Control-MouseWheel>", _on_ctrl_wheel)
            # Linux/X11 wheel buttons
            self.canvas.bind("<Control-Button-4>", lambda e: (_on_ctrl_wheel(type("E", (), {"delta": 120})()), "break") )
            self.canvas.bind("<Control-Button-5>", lambda e: (_on_ctrl_wheel(type("E", (), {"delta": -120})()), "break") )
        except Exception:
            pass
        # Vertical scroll with mouse wheel and Up/Down keys
        try:
            def _on_timeline_wheel(event):
                try:
                    delta = -1 if getattr(event, 'delta', 0) > 0 else 1
                    self.canvas.yview_scroll(delta, 'units')
                except Exception:
                    pass
                return 'break'
            # Windows/macOS wheel
            self.canvas.bind('<MouseWheel>', _on_timeline_wheel)
            # Linux/X11 wheel buttons
            self.canvas.bind('<Button-4>', lambda e: (self.canvas.yview_scroll(-1, 'units'), 'break'))
            self.canvas.bind('<Button-5>', lambda e: (self.canvas.yview_scroll(1, 'units'), 'break'))
            # Arrow keys
            def _on_arrow_up(event):
                try:
                    self.canvas.yview_scroll(-1, 'units')
                except Exception:
                    pass
                return 'break'
            def _on_arrow_down(event):
                try:
                    self.canvas.yview_scroll(1, 'units')
                except Exception:
                    pass
                return 'break'
            self.root.bind('<Up>', _on_arrow_up)
            self.root.bind('<Down>', _on_arrow_down)
        except Exception:
            pass
        self.canvas.bind("<Double-Button-1>", self._on_canvas_double_click)  # Double-click to edit
        self.root.bind("<Delete>", self._on_delete_key)  # Delete selected frame/session
        
        timeline_info_frame = ttk.Frame(self.timeline_frame)
        timeline_info_frame.pack(fill=tk.X, padx=5, pady=5)
        
        # Build info bar using grid to avoid pack-order clipping and ensure visibility
        try:
            timeline_info_frame.grid_columnconfigure(0, weight=0)
            timeline_info_frame.grid_columnconfigure(1, weight=0)
            timeline_info_frame.grid_columnconfigure(2, weight=0)
            timeline_info_frame.grid_columnconfigure(3, weight=0)
            timeline_info_frame.grid_columnconfigure(4, weight=1)  # spacer expands
            timeline_info_frame.grid_columnconfigure(5, weight=0)
            # Buttons first (always visible)
            self.btn_mark_in = ttk.Button(timeline_info_frame, text="Mark In", command=self._set_mark_in)
            self.btn_mark_in.grid(row=0, column=0, padx=6, pady=4, sticky="w")
            self.btn_mark_out = ttk.Button(timeline_info_frame, text="Mark Out", command=self._set_mark_out)
            self.btn_mark_out.grid(row=0, column=1, padx=6, pady=4, sticky="w")
            self.loop_toggle_btn = ttk.Button(timeline_info_frame, text="Loop Disabled", command=self._toggle_loop_enabled)
            self.loop_toggle_btn.grid(row=0, column=2, padx=6, pady=4, sticky="w")

            # Spacer to push status labels to the right
            ttk.Label(timeline_info_frame, text="").grid(row=0, column=4, sticky="ew")

            # Status labels
            ttk.Label(timeline_info_frame, text="Duration:").grid(row=0, column=5, sticky="e")
            self.duration_label = ttk.Label(timeline_info_frame, text="0:00.000", foreground="cyan")
            self.duration_label.grid(row=0, column=6, padx=(4, 10), sticky="w")

            ttk.Label(timeline_info_frame, text="Playhead:").grid(row=0, column=7, sticky="e")
            self.playhead_label = ttk.Label(timeline_info_frame, text="0:00.000", foreground="lime")
            self.playhead_label.grid(row=0, column=8, padx=(4, 10), sticky="w")

            ttk.Label(timeline_info_frame, text="SMPTE:").grid(row=0, column=9, sticky="e")
            self.smpte_tc_var = tk.StringVar(value="--:--:--:--")
            self.smpte_tc_label = ttk.Label(timeline_info_frame, textvariable=self.smpte_tc_var, foreground="magenta")
            self.smpte_tc_label.grid(row=0, column=10, padx=(4, 10), sticky="w")

            ttk.Label(timeline_info_frame, text="Events:").grid(row=0, column=11, sticky="e")
            self.events_label = ttk.Label(timeline_info_frame, text="0", foreground="yellow")
            self.events_label.grid(row=0, column=12, padx=(4, 10), sticky="w")

            self.loop_label = ttk.Label(timeline_info_frame, text="", foreground="lime")
            self.loop_label.grid(row=0, column=13, padx=(4, 10), sticky="w")
        except Exception:
            # Fallback to original pack layout
            ttk.Label(timeline_info_frame, text="Duration:").pack(side=tk.LEFT)
            self.duration_label = ttk.Label(timeline_info_frame, text="0:00.000", foreground="cyan")
            self.duration_label.pack(side=tk.LEFT, padx=10)
            ttk.Label(timeline_info_frame, text="Playhead:").pack(side=tk.LEFT)
            self.playhead_label = ttk.Label(timeline_info_frame, text="0:00.000", foreground="lime")
            self.playhead_label.pack(side=tk.LEFT, padx=10)
            ttk.Label(timeline_info_frame, text="SMPTE:").pack(side=tk.LEFT, padx=(15, 0))
            self.smpte_tc_var = tk.StringVar(value="--:--:--:--")
            self.smpte_tc_label = ttk.Label(timeline_info_frame, textvariable=self.smpte_tc_var, foreground="magenta")
            self.smpte_tc_label.pack(side=tk.LEFT, padx=10)
            ttk.Label(timeline_info_frame, text="Events:").pack(side=tk.LEFT)
            self.events_label = ttk.Label(timeline_info_frame, text="0", foreground="yellow")
            self.events_label.pack(side=tk.LEFT, padx=10)
            self.loop_label = ttk.Label(timeline_info_frame, text="", foreground="lime")
            self.loop_label.pack(side=tk.LEFT, padx=10)

        # Ensure Mark In/Out and Loop toggle are visible in the top info bar
        try:
            ttk.Separator(timeline_info_frame, orient='vertical').pack(side=tk.LEFT, fill='y', padx=8)
            btn_container = ttk.Frame(timeline_info_frame)
            # Pack on the LEFT so buttons appear first and are always visible
            btn_container.pack(side=tk.LEFT)
            ttk.Button(btn_container, text="Mark In", command=self._set_mark_in).pack(side=tk.LEFT, padx=4)
            ttk.Button(btn_container, text="Mark Out", command=self._set_mark_out).pack(side=tk.LEFT, padx=4)
            self.loop_toggle_btn = ttk.Button(btn_container, text="Loop Disabled", command=self._toggle_loop_enabled)
            self.loop_toggle_btn.pack(side=tk.LEFT, padx=4)
        except Exception:
            pass
        
        # Right: DMX monitor (compact by default; resizable)
        # Palette/monitor mode control (persisted in settings)
        try:
            self.monitor_mode = str(self.settings.get('monitor_mode', 'monitor'))
            self._palette_container = None
            self._palette_canvas = None
            self._palette_scrollbar = None
        except Exception:
            pass
        self.monitor_frame = ttk.LabelFrame(self.paned_window, text="DMX Monitor (All 512 Channels)", width=360, style="Panel.TLabelframe")
        self.paned_window.add(self.monitor_frame, stretch="never")
        # Apply initial mode per settings after basic layout
        try:
            if str(self.monitor_mode) == 'palette':
                # Defer to allow geometry to settle
                self.root.after(10, self._show_palette)
            else:
                self.root.after(10, self._show_channel_monitor)
        except Exception:
            pass
        # If no saved sash settings, use the current pane location as the default
        try:
            if "monitor_sash_ratio" not in self.settings and "monitor_sash_left_px" not in self.settings:
                # Allow initial layout to settle, then capture current sash
                def _capture_initial_sash():
                    try:
                        total_w = self.paned_window.winfo_width()
                        left_w = self.timeline_frame.winfo_width()
                        if total_w and left_w:
                            ratio = max(0.2, min(0.95, left_w / total_w))
                            self.settings["monitor_sash_ratio"] = ratio
                            self.settings["monitor_sash_left_px"] = int(left_w)
                            self._save_settings()
                            if self.verbose_logging:
                                debug_log(f"SASH INIT DEFAULT: total_w={total_w} left_w={left_w} ratio={ratio:.3f}")
                    except Exception:
                        pass
                self.root.after(250, _capture_initial_sash)
        except Exception:
            pass
        # Restore saved sash ratio if present; else default to 70% timeline
        # Guard: avoid saving sash during startup restore
        try:
            self._sash_restoring = True
            self._sash_initialized = False
        except Exception:
            pass
        def _restore_sash(retry=0):
            try:
                total_w = self.paned_window.winfo_width()
                # Ensure panes exist and we have a usable width
                panes = getattr(self.paned_window, 'panes', lambda: [])()
                if total_w is None or total_w < 100 or not panes or len(panes) < 2:
                    if retry < 10:
                        self.root.after(200, lambda: _restore_sash(retry + 1))
                    return
                # Prefer persisted pixel width if present; fallback to ratio
                left_px = int(self.monitor_sash_left_px) if int(self.monitor_sash_left_px) > 0 else None
                ratio = float(self.monitor_sash_ratio)
                ratio = 0.7 if ratio <= 0 or ratio >= 1 else ratio
                left_w = left_px if left_px else int(total_w * ratio)
                # Clamp to sensible bounds to avoid hiding the timeline
                min_left = max(300, int(total_w * 0.2))
                max_left = max(min_left + 200, int(total_w * 0.95))
                left_w = max(min_left, min(left_w, max_left))
                if self.verbose_logging:
                    try:
                        debug_log(f"SASH RESTORE: total_w={total_w} ratio={ratio:.3f} left_w={left_w} panes={len(panes)} retry={retry}")
                    except Exception:
                        pass
                try:
                    self.paned_window.sash_place(0, left_w, 0)
                except Exception:
                    if retry < 10:
                        self.root.after(200, lambda: _restore_sash(retry + 1))
                else:
                    # After sash is restored, rebuild monitor view once geometry is stable
                    try:
                        # Mark restore complete so future Configure events can persist
                        self._sash_restoring = False
                        self._sash_initialized = True
                    except Exception:
                        pass
                    try:
                        if str(getattr(self, 'monitor_mode', 'monitor')) == 'monitor':
                            self.root.after(50, self._show_channel_monitor)
                    except Exception:
                        pass
            except Exception:
                pass
        self.root.after(300, _restore_sash)
        # Also restore once more after initial layout settles
        self.root.after(1000, _restore_sash)
        # (Removed prior enforced-locked sash behavior.)

        # Report pane dimensions after user adjusts the sash
        def _report_sash(event=None):
            try:
                total_w = self.paned_window.winfo_width()
                left_w = self.timeline_frame.winfo_width()
                right_w = self.monitor_frame.winfo_width()
                msg = (
                    f"Pane Sizes:\n"
                    f"Total Width: {total_w}\n"
                    f"Timeline (left): {left_w}\n"
                    f"DMX Monitor (right): {right_w}\n\n"
                    f"Sash Position (left width): {left_w}"
                )
                try:
                    messagebox.showinfo("Pane Dimensions", msg)
                except Exception:
                    debug_log(msg)
            except Exception as e:
                debug_log(f"SASH REPORT ERROR: {e}")
        # Hook into existing sash events to report dimensions after changes
        try:
            def _report_after_save(event=None):
                try:
                    self.root.after(10, _report_sash)
                except Exception:
                    pass
            self.paned_window.bind("<ButtonRelease-1>", _report_after_save)
            self.paned_window.bind("<B1-Motion>", _report_after_save)
            self.paned_window.bind("<Configure>", _report_after_save)
        except Exception:
            pass

        # Save sash ratio on user adjustment
        def _save_sash_ratio(event=None):
            try:
                # Ignore saves until initial restore completes
                if getattr(self, '_sash_restoring', False) or not getattr(self, '_sash_initialized', False):
                    return
                # Compute ratio from actual pane widths to avoid coord quirks
                total_w = self.paned_window.winfo_width()
                left_w = self.timeline_frame.winfo_width()
                if total_w and left_w:
                    ratio = max(0.2, min(0.95, left_w / total_w))
                    self.settings["monitor_sash_ratio"] = ratio
                    self.settings["monitor_sash_left_px"] = int(left_w)
                    self._save_settings()
                    if self.verbose_logging:
                        try:
                            debug_log(f"SASH SAVE: total_w={total_w} left_w={left_w} ratio={ratio:.3f}")
                        except Exception:
                            pass
            except Exception:
                pass
        # Bind to sash movement (drag and release) and window resize
        self.paned_window.bind("<B1-Motion>", _save_sash_ratio)
        self.paned_window.bind("<ButtonRelease-1>", _save_sash_ratio)
        self.paned_window.bind("<Configure>", _save_sash_ratio)
        # Ensure save also occurs after app resize events at root level
        self.root.bind("<Configure>", _save_sash_ratio)
        # Persist window size, position, and maximize state
        def _save_window_geometry(event=None):
            try:
                # If maximized, remember state; else capture size
                is_zoomed = False
                try:
                    is_zoomed = (self.root.state() == "zoomed")
                except Exception:
                    pass
                self.settings["window_maximized"] = bool(is_zoomed)
                if not is_zoomed:
                    w = self.root.winfo_width()
                    h = self.root.winfo_height()
                    x = self.root.winfo_x()
                    y = self.root.winfo_y()
                    if w and h:
                        self.settings["window_width"] = int(w)
                        self.settings["window_height"] = int(h)
                    try:
                        self.settings["window_x"] = int(x)
                        self.settings["window_y"] = int(y)
                    except Exception:
                        pass
                self._save_settings()
            except Exception:
                pass
        self.root.bind("<Configure>", _save_window_geometry)
        
        # Initialize DMX labels dictionary
        self.dmx_labels = {}
        
        # Create the monitor layout only when in monitor mode; palette is handled separately
        try:
            if str(getattr(self, 'monitor_mode', 'monitor')) == 'monitor':
                self._update_dmx_monitor_layout()
        except Exception:
            pass
        
        # Bind frame resize events to rebuild monitor layout
        self.monitor_frame.bind("<Configure>", self._on_monitor_frame_resize)
        
        # Start DMX monitor update loop
        self._update_dmx_monitor_loop()
    
    def _edit_session_priorities(self):
        """Open dialog to edit per-session priorities."""
        dlg = tk.Toplevel(self.root)
        dlg.title("Edit Session Priorities")
        dlg.geometry("500x420")
        dlg.configure(bg="gray20")
        dlg.transient(self.root)
        dlg.grab_set()

        ttk.Label(dlg, text="1 is highest; smaller numbers override when enabled.", foreground="white", background="gray20").pack(pady=8)

        frame = ttk.Frame(dlg, padding=10)
        frame.pack(fill=tk.BOTH, expand=True)

        # Table headers
        hdr = ttk.Frame(frame)
        hdr.pack(fill=tk.X)
        ttk.Label(hdr, text="Session", width=12).pack(side=tk.LEFT)
        ttk.Label(hdr, text="Name", width=20).pack(side=tk.LEFT)
        ttk.Label(hdr, text="Priority", width=12).pack(side=tk.LEFT)

        # Scrollable list
        canvas = tk.Canvas(frame, bg="gray20", highlightthickness=0)
        scroll = ttk.Scrollbar(frame, orient="vertical", command=canvas.yview)
        inner = ttk.Frame(canvas)
        inner.bind("<Configure>", lambda e: canvas.configure(scrollregion=canvas.bbox("all")))
        canvas.create_window((0,0), window=inner, anchor="nw")
        canvas.configure(yscrollcommand=scroll.set, height=280)
        canvas.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        scroll.pack(side=tk.RIGHT, fill=tk.Y)

        # Collect sessions
        sessions = sorted({e.get('session',1) for e in (self.timeline_data or [])})
        spin_vars = {}
        for s_id in sessions:
            row = ttk.Frame(inner)
            row.pack(fill=tk.X, pady=3)
            ttk.Label(row, text=f"{s_id}", width=12).pack(side=tk.LEFT)
            name = self.session_names.get(s_id, f"Session {s_id}")
            ttk.Label(row, text=name, width=20).pack(side=tk.LEFT)
            pr = int(self.session_priorities.get(s_id, s_id))
            var = tk.IntVar(value=pr)
            spin = ttk.Spinbox(row, from_=0, to=999, textvariable=var, width=6)
            spin.pack(side=tk.LEFT)
            spin_vars[s_id] = var

        # Buttons
        btns = ttk.Frame(dlg, padding=10)
        btns.pack(fill=tk.X)
        def save_priorities():
            try:
                for s_id, var in spin_vars.items():
                    self.session_priorities[s_id] = int(var.get())
                self._show_status("Session priorities saved")
                dlg.destroy()
            except Exception as e:
                messagebox.showerror("Error", str(e))
        ttk.Button(btns, text="Save", command=save_priorities).pack(side=tk.RIGHT, padx=6)
        ttk.Button(btns, text="Close", command=dlg.destroy).pack(side=tk.RIGHT)

    def _open_audio(self):
        """Load an audio or video file."""
        # Disallow audio/video when a SMPTE lane exists
        try:
            if getattr(self, 'smpte_markers', []):
                messagebox.showwarning(
                    "Media Not Allowed",
                    "Media files and SMPTE are mutually exclusive.\n\n"
                    "Remove the SMPTE lane to load a media file, or keep SMPTE and do not add media."
                )
                return
        except Exception:
            pass

        # Build file type list based on available backends
        filetypes = [
            ("Media files", "*.wav *.mp3 *.flac *.ogg *.m4a *.mp4 *.mov *.avi *.mkv *.wmv *.webm"),
            ("Audio files", "*.wav *.mp3 *.flac *.ogg *.m4a"),
        ]
        if HAS_VIDEO:
            filetypes.insert(1, ("Video files", "*.mp4 *.mov *.avi *.mkv *.wmv *.webm *.m4v *.flv"))
        filetypes.append(("All files", "*.*"))
        
        file_path = filedialog.askopenfilename(filetypes=filetypes)
        if not file_path:
            return
            
        try:
            fname = os.path.basename(file_path)
            ext = os.path.splitext(fname)[1].lower()
            
            # Determine if this is a video file
            video_extensions = ['.mp4', '.mov', '.avi', '.mkv', '.wmv', '.webm', '.m4v', '.flv']
            is_video = ext in video_extensions
            
            if is_video:
                self._load_video_file(file_path)
            else:
                self._load_audio_file(file_path)
                
        except Exception as e:
            messagebox.showerror("Error", f"Failed to load media: {e}")
    
    def _load_video_file(self, file_path: str):
        """Load a video file for playback."""
        force_log(f"VIDEO LOAD: Starting to load video: {file_path}")
        if not HAS_VIDEO:
            messagebox.showerror("Video Not Available", 
                "Video playback requires VLC media player.\n\n"
                "Please install VLC from https://www.videolan.org/\n"
                "Then restart the application.")
            return
        
        fname = os.path.basename(file_path)
        
        # Stop any current playback
        if self.is_playing:
            self._pause()
        
        # Release previous video player if exists
        if self._video_player:
            try:
                self._video_player.release()
            except Exception:
                pass
            self._video_player = None
        
        # Create new video player
        try:
            self._video_player = VideoPlayer()
            if not self._video_player.is_available():
                messagebox.showerror("Video Error", "VLC is not properly installed.")
                return
            
            if not self._video_player.load(file_path):
                messagebox.showerror("Video Error", f"Failed to load video:\n{file_path}")
                return
            
            # Get duration
            self.audio_duration = self._video_player.get_duration()
            if self.audio_duration <= 0:
                self.audio_duration = 60.0  # Fallback
            
            # Set video output monitor
            self._video_player.set_fullscreen_monitor(self.video_output_monitor)
            
            # Create persistent fullscreen window if enabled (stays black until playback)
            if self.video_fullscreen_on_play and self.video_output_monitor >= 0:
                self._video_player.create_persistent_fullscreen()
            
            # Store as both video and audio file (video takes priority for playback)
            self.audio_file = file_path  # Keep path for waveform/duration reference
            self.video_file = file_path
            self.media_type = 'video'
            
            # Update label
            self.audio_label.config(text=f"🎬 {fname}", foreground="#ff9800")  # Orange for video
            
            # Reset playhead to beginning
            self.playhead_pos = 0.0
            
            # Show video preview window
            if self.video_show_preview:
                self._show_video_preview()
            
            # Force canvas update (without waveform initially)
            self.waveform_cached = False
            self._update_canvas_view()
            
            # Zoom to fit
            try:
                self._prune_content_beyond_audio()
            except Exception:
                pass
            try:
                self._request_zoom_fit(100)
            except Exception:
                self._zoom_fit()
            try:
                self._fit_on_next_configure = True
            except Exception:
                pass
            
            self.is_dirty = True
            self._show_status(f"Video loaded: {fname} ({self.audio_duration:.1f}s) - Extracting waveform...")
            
            # Extract audio in background thread so UI stays responsive
            self.audio_data = None
            def extract_audio_background():
                try:
                    force_log(f"VIDEO: Starting background audio extraction...")
                    self._extract_audio_from_video(file_path)
                    if self.audio_data and len(self.audio_data) > 0:
                        force_log(f"VIDEO: Audio extracted successfully, {len(self.audio_data)} samples")
                        # Update UI on main thread
                        def update_ui():
                            try:
                                self.waveform_cached = False
                                self._update_canvas_view()
                                self._show_status(f"Video loaded: {fname} ({self.audio_duration:.1f}s) - Waveform ready")
                            except Exception:
                                pass
                        self.root.after(0, update_ui)
                    else:
                        force_log(f"VIDEO: No audio data extracted")
                        self.root.after(0, lambda: self._show_status(f"Video loaded: {fname} ({self.audio_duration:.1f}s) - No audio track"))
                except Exception as e:
                    force_log(f"VIDEO: Audio extraction failed: {e}")
            
            import threading
            threading.Thread(target=extract_audio_background, daemon=True).start()
            
        except Exception as e:
            messagebox.showerror("Video Error", f"Failed to load video:\n{e}")
    
    def _extract_audio_from_video(self, video_path: str):
        """Extract audio track from video file for waveform display."""
        try:
            import numpy as np  # Ensure numpy is available
            
            # Try using moviepy first (most reliable for video audio extraction)
            try:
                # Try new moviepy API first (v2.x)
                try:
                    from moviepy import VideoFileClip
                    force_log("VIDEO AUDIO: Using moviepy v2 API")
                except ImportError:
                    # Fallback to old API (v1.x)
                    from moviepy.editor import VideoFileClip
                    force_log("VIDEO AUDIO: Using moviepy v1 API")
                
                force_log(f"VIDEO AUDIO: Loading video with moviepy: {video_path}")
                clip = VideoFileClip(video_path)
                force_log(f"VIDEO AUDIO: Clip loaded, audio={clip.audio}, duration={clip.duration}")
                if clip.audio is not None:
                    force_log(f"VIDEO AUDIO: Extracting audio track (duration: {clip.duration}s)")
                    # Get audio as numpy array
                    audio_array = clip.audio.to_soundarray(fps=22050)
                    force_log(f"VIDEO AUDIO: Got audio array shape: {audio_array.shape}")
                    # Convert to mono if stereo
                    if len(audio_array.shape) > 1:
                        audio_array = np.mean(audio_array, axis=1)
                    # Convert to int16 range
                    self.audio_data = (audio_array * 32767).astype(np.int16).tolist()
                    force_log(f"VIDEO AUDIO: Converted to {len(self.audio_data)} samples")
                    # Update duration from clip if more accurate
                    if clip.duration and clip.duration > 0:
                        self.audio_duration = clip.duration
                    clip.close()
                    force_log(f"VIDEO AUDIO: Extracted waveform via moviepy ({len(self.audio_data)} samples)")
                    return
                else:
                    force_log("VIDEO AUDIO: Video has no audio track (clip.audio is None)")
                clip.close()
            except ImportError as e:
                force_log(f"VIDEO AUDIO: moviepy not available ({e}), trying ffmpeg")
            except Exception as e:
                force_log(f"VIDEO AUDIO: moviepy failed: {e}")
            
            # Fallback: Try ffmpeg to extract audio to temp WAV
            import subprocess
            import tempfile
            
            # Check if ffmpeg is available (imageio_ffmpeg provides it)
            ffmpeg_path = 'ffmpeg'
            try:
                # Try to get ffmpeg from imageio_ffmpeg
                try:
                    from imageio_ffmpeg import get_ffmpeg_exe
                    ffmpeg_path = get_ffmpeg_exe()
                    force_log(f"VIDEO AUDIO: Using ffmpeg from imageio_ffmpeg: {ffmpeg_path}")
                except ImportError:
                    force_log("VIDEO AUDIO: imageio_ffmpeg not available, trying system ffmpeg")
                
                # Hide console window on Windows
                startupinfo = None
                if sys.platform == 'win32':
                    startupinfo = subprocess.STARTUPINFO()
                    startupinfo.dwFlags |= subprocess.STARTF_USESHOWWINDOW
                    startupinfo.wShowWindow = subprocess.SW_HIDE
                
                subprocess.run([ffmpeg_path, '-version'], capture_output=True, check=True, startupinfo=startupinfo)
                force_log(f"VIDEO AUDIO: ffmpeg is available at: {ffmpeg_path}")
            except (FileNotFoundError, subprocess.CalledProcessError) as e:
                force_log(f"VIDEO AUDIO: ffmpeg not found ({e}), waveform unavailable")
                return
            
            # Extract audio to temp WAV file
            with tempfile.NamedTemporaryFile(suffix='.wav', delete=False) as tmp:
                temp_wav = tmp.name
            
            try:
                force_log(f"VIDEO AUDIO: Extracting audio via ffmpeg to {temp_wav}")
                # Run ffmpeg to extract audio (hide console window on Windows)
                startupinfo = None
                if sys.platform == 'win32':
                    startupinfo = subprocess.STARTUPINFO()
                    startupinfo.dwFlags |= subprocess.STARTF_USESHOWWINDOW
                    startupinfo.wShowWindow = subprocess.SW_HIDE
                
                result = subprocess.run([
                    ffmpeg_path, '-y', '-i', video_path,
                    '-vn',  # No video
                    '-acodec', 'pcm_s16le',  # PCM 16-bit
                    '-ar', '22050',  # 22kHz sample rate (good enough for waveform)
                    '-ac', '1',  # Mono
                    temp_wav
                ], capture_output=True, timeout=120, startupinfo=startupinfo)
                
                if result.returncode == 0 and os.path.exists(temp_wav):
                    # Load the WAV file
                    import wave
                    import struct
                    with wave.open(temp_wav, 'rb') as wf:
                        frames = wf.readframes(wf.getnframes())
                        self.audio_data = list(struct.unpack(f'<{len(frames)//2}h', frames))
                    force_log(f"VIDEO AUDIO: Extracted waveform via ffmpeg ({len(self.audio_data)} samples)")
                else:
                    force_log(f"VIDEO AUDIO: ffmpeg failed with code {result.returncode}: {result.stderr.decode() if result.stderr else 'unknown error'}")
            finally:
                # Clean up temp file
                try:
                    os.unlink(temp_wav)
                except Exception:
                    pass
                    
        except Exception as e:
            force_log(f"VIDEO AUDIO: Failed to extract audio: {e}")
            import traceback
            force_log(f"VIDEO AUDIO: Traceback: {traceback.format_exc()}")
            self.audio_data = None
    
    def _load_audio_file(self, file_path: str):
        """Load an audio file for playback."""
        fname = os.path.basename(file_path)
        ext = os.path.splitext(fname)[1].lower()
        
        # Check if audio libraries available for non-WAV
        if ext != '.wav' and not self.has_audio:
            messagebox.showerror("Error", f"Cannot load {ext} files.\n\nMissing libraries.\n\nInstall: pip install mutagen soundfile")
            return
        
        # Release any video player
        if self._video_player:
            try:
                self._video_player.release()
            except Exception:
                pass
            self._video_player = None
        self.video_file = None
        self.media_type = 'audio'
        
        # Load WAV with wave module for waveform data
        if ext == '.wav':
            with wave.open(file_path, 'rb') as wf:
                self.audio_duration = wf.getnframes() / wf.getframerate()
                frames = wf.readframes(wf.getnframes())
                self.audio_data = struct.unpack(f'<{len(frames)//2}h', frames)
        else:
            # For MP3, FLAC, OGG - use mutagen for duration, soundfile for waveform
            if self.has_audio:
                try:
                    # Get duration from metadata
                    audio_info = mutagen.File(file_path)
                    if audio_info and hasattr(audio_info.info, 'length'):
                        self.audio_duration = audio_info.info.length
                    else:
                        self.audio_duration = 0.0
                    
                    # Try to load waveform data with soundfile
                    try:
                        data, samplerate = sf.read(file_path)
                        # Convert to mono if stereo
                        if len(data.shape) > 1:
                            data = np.mean(data, axis=1)
                        # Convert to int16 range for consistency
                        self.audio_data = (data * 32767).astype(np.int16).tolist()
                    except:
                        # If soundfile can't decode, just use duration without waveform
                        self.audio_data = None
                except Exception as e:
                    messagebox.showerror("Error", f"Failed to load {ext}: {e}")
                    return
        
        self.audio_file = file_path
        self.audio_label.config(text=fname, foreground="lime")
        
        # Reset playhead to beginning
        self.playhead_pos = 0.0
        
        # Zoom to fit the entire audio file in view
        self.waveform_cached = False
        # Remove any timeline content beyond audio length and cap view
        try:
            self._prune_content_beyond_audio()
        except Exception:
            pass
        try:
            self._request_zoom_fit(100)
        except Exception:
            self._zoom_fit()
        # Also fit again after the next canvas configure (final size)
        try:
            self._fit_on_next_configure = True
        except Exception:
            pass
        # Ensure a post-draw fit runs once the first full draw completes
        try:
            self._fit_pending_after_draw = True
        except Exception:
            pass
        # Final safety net: verify fit shortly after audio load
        try:
            self.root.after(600, lambda: self._ensure_open_fit(checks_remaining=2))
        except Exception:
            pass
        # Mark timeline as dirty after adding/replacing audio
        try:
            self.is_dirty = True
        except Exception:
            pass
    
    def _show_video_preview(self):
        """Show or create the video preview window."""
        if not self._video_player:
            return
        
        # Check if we need to recreate the preview frame (new video player)
        need_recreate = False
        if self._video_preview_window and self._video_preview_window.winfo_exists():
            # Window exists - check if preview frame has the current player
            if hasattr(self, '_video_preview_frame') and self._video_preview_frame:
                if self._video_preview_frame._player is not self._video_player:
                    # Player changed - need to recreate the frame
                    need_recreate = True
                    print("[Video Preview] Player changed, recreating preview frame")
        
        # Create preview window if not exists OR if we need to recreate
        if not self._video_preview_window or not self._video_preview_window.winfo_exists() or need_recreate:
            # Destroy old window if recreating
            if need_recreate and self._video_preview_window:
                try:
                    self._video_preview_window.destroy()
                except Exception:
                    pass
                self._video_preview_window = None
                self._video_preview_frame = None
            
            self._video_preview_window = tk.Toplevel(self.root)
            self._video_preview_window.title("Video Preview")
            self._video_preview_window.geometry("426x240")  # 16:9 aspect
            self._video_preview_window.configure(bg='black')
            self._video_preview_window.resizable(True, True)
            self._video_preview_window.minsize(160, 90)   # Minimum size
            self._video_preview_window.maxsize(1920, 1080)  # Maximum size
            
            # Keep window on top but don't take focus
            self._video_preview_window.attributes('-topmost', True)
            
            # Track visibility state explicitly
            self._video_preview_visible = True
            
            # Callback when preview is ready - seek to show current frame
            def on_preview_ready():
                # Only seek if not currently playing (avoid interfering with playback)
                if self._video_player and not self.is_playing:
                    # Seek to current playhead to show the frame in preview
                    self._video_player.seek(self.playhead_pos)
                    debug_log(f"VIDEO PREVIEW: Ready, seeking to {self.playhead_pos:.2f}s")
            
            # Create preview frame - HWND will be set automatically on <Map> event
            preview_frame = VideoPreviewFrame(
                self._video_preview_window, 
                self._video_player,
                width=426, height=240,
                on_ready=on_preview_ready
            )
            preview_frame.pack(fill='both', expand=True)
            self._video_preview_frame = preview_frame
            
            # Handle close - hide and update setting so it doesn't reappear on play
            def on_close():
                self._video_preview_window.withdraw()
                self._video_preview_visible = False
                # Update the setting so preview doesn't reappear on play
                self.video_show_preview = False
                self.settings['video_show_preview'] = False
                self._save_settings()
            self._video_preview_window.protocol("WM_DELETE_WINDOW", on_close)
            
            # Bind keys to close on Escape
            self._video_preview_window.bind("<Escape>", lambda e: on_close())
            
            # Forward keyboard hotkeys from preview window to work like main window
            def toggle_playback(e=None):
                if self.is_playing:
                    self._user_initiated_pause = True
                    self._pause()
                else:
                    self._play()
            
            def seek_to_start(e=None):
                self.playhead_pos = 0.0
                if self._video_player:
                    try:
                        self._video_player.seek(0)
                    except Exception:
                        pass
                self._update_canvas_view()
            
            def seek_to_end(e=None):
                self.playhead_pos = self.timeline_duration
                if self._video_player:
                    try:
                        self._video_player.seek(self.timeline_duration)
                    except Exception:
                        pass
                self._update_canvas_view()
            
            self._video_preview_window.bind("<space>", toggle_playback)
            self._video_preview_window.bind("<Home>", seek_to_start)
            self._video_preview_window.bind("<End>", seek_to_end)
            self._video_preview_window.bind("<Left>", lambda e: self._nudge_playhead(-1))
            self._video_preview_window.bind("<Right>", lambda e: self._nudge_playhead(1))
            
            # Return focus to main window after preview is created
            self.root.after(100, lambda: self.root.focus_force())
            
            debug_log("VIDEO PREVIEW: Window created")
        else:
            self._video_preview_window.deiconify()
            self._video_preview_window.lift()  # Bring to front
            self._video_preview_visible = True
            # Return focus to main window
            self.root.after(50, lambda: self.root.focus_force())
            debug_log("VIDEO PREVIEW: Window shown")
    
    def _toggle_video_preview(self):
        """Toggle video preview window visibility."""
        if not self._video_player:
            messagebox.showinfo("No Video", "No video file is loaded.\n\nLoad a video file first.")
            return
        
        # Check if window exists
        if self._video_preview_window and self._video_preview_window.winfo_exists():
            # Check actual window state (withdrawn means hidden)
            try:
                state = self._video_preview_window.state()
                is_visible = state != 'withdrawn' and state != 'iconic'
            except Exception:
                is_visible = getattr(self, '_video_preview_visible', False)
            
            if is_visible:
                self._video_preview_window.withdraw()
                self._video_preview_visible = False
                debug_log("VIDEO PREVIEW: Window hidden")
            else:
                self._video_preview_window.deiconify()
                self._video_preview_window.lift()
                self._video_preview_visible = True
                debug_log("VIDEO PREVIEW: Window shown")
        else:
            self._show_video_preview()
    
    def _hide_video_preview(self):
        """Hide the video preview window."""
        if self._video_preview_window:
            try:
                self._video_preview_window.withdraw()
            except Exception:
                pass
    
    def _open_timeline(self):
        """Load a timeline file."""
        file_path = filedialog.askopenfilename(
            filetypes=[("Timeline files", "*.timeline *.gz *.mpk"), ("All files", "*.*")]
        )
        if file_path:
            self._load_timeline_path(file_path)
    
    def _load_timeline_path(self, file_path, *, show_error=True, remember=True):
        """Load timeline data and metadata from a given path."""
        if not file_path:
            return False
        try:
            if not os.path.exists(file_path):
                raise FileNotFoundError(file_path)
            # Clear previous state to avoid leakage across sessions, similar to New Timeline
            try:
                # Core timeline and selection
                self.timeline_data = []
                self.recorded_events = []
                self.session_bounds = {}
                self.selected_frame = None
                self.selected_session = None
                self.playhead_pos = 0.0
                # Looping
                self.loop_enabled = False
                self.loop_start = 0.0
                self.loop_end = 0.0
                # Audio state
                self.audio_file = None
                self.audio_data = None
                self.audio_duration = 0.0
                if getattr(self, "audio_label", None):
                    self.audio_label.config(text="None", foreground="cyan")
                # Undo/redo
                self.undo_stack = []
                self.redo_stack = []
                # Dirty state
                self.is_dirty = False
                # Markers
                self.markers = []
                self.midi_markers = []
                self.selected_midi_marker = None
                # OSC markers
                self.osc_markers = []
                # TTS markers
                self.tts_markers = []
                # SMPTE markers and listener
                self.smpte_markers = []
                self.selected_smpte_marker = None
                try:
                    self.smpte_enabled = False
                    if isinstance(getattr(self, 'settings', None), dict):
                        self.settings["smpte_enabled"] = False
                        self._save_settings()
                except Exception:
                    pass
                try:
                    self._stop_smpte_listener()
                except Exception:
                    pass
                # Transport / playback
                self.recording = False
                self.is_playing = False
                if hasattr(self, "_stop_audio"):
                    try:
                        self._stop_audio()
                    except Exception:
                        pass
                # Stop video playback
                if hasattr(self, "_stop_video"):
                    try:
                        self._stop_video()
                    except Exception:
                        pass
                # Release video player for clean load
                try:
                    if self._video_player:
                        self._video_player.release()
                        self._video_player = None
                    self.video_file = None
                    self.media_type = 'audio'
                except Exception:
                    pass
            except Exception:
                pass
            try:
                debug_log(f"FILE OPEN: {file_path}")
            except Exception:
                pass
            from timeline.format import load_timeline
            self.timeline_data = load_timeline(file_path)
            # Normalize event fields to avoid type issues
            normalized = []
            for evt in self.timeline_data:
                if not isinstance(evt, dict):
                    continue
                t = evt.get("t", 0)
                try:
                    t = float(t)
                except Exception:
                    t = 0.0
                universe = evt.get("universe", 0)
                try:
                    universe = int(universe)
                except Exception:
                    universe = 0
                opcode = evt.get("opcode", 80)
                try:
                    opcode = int(opcode)
                except Exception:
                    opcode = 80
                session = evt.get("session", 1)
                try:
                    session = int(session)
                except Exception:
                    session = 1
                payload = evt.get("payload")
                normalized.append({"t": t, "universe": universe, "opcode": opcode, "session": session, "payload": payload})
            self.timeline_data = normalized
            self.playhead_pos = 0.0
            # Initialize capture session counter based on existing sessions in file
            try:
                existing_sessions = [e.get("session", 1) for e in self.timeline_data]
                max_session = max(existing_sessions) if existing_sessions else 0
                self.capture_session = int(max_session)
                self.current_session_id = int(max_session)
            except Exception:
                # Fallback: leave counters as-is
                pass

            # Load associated audio file if it exists
            import json
            metadata_path = file_path + ".meta"
            if os.path.exists(metadata_path):
                try:
                    with open(metadata_path, 'r') as f:
                        metadata = json.load(f)
                        audio_path = metadata.get("audio_file")
                        if audio_path:
                            # Resolve relative/moved paths by trying common locations
                            orig_path = audio_path
                            # If path is relative, anchor to timeline folder
                            if not os.path.isabs(audio_path):
                                candidate = os.path.join(os.path.dirname(file_path), audio_path)
                                if os.path.exists(candidate):
                                    audio_path = candidate
                            # If still missing, try basename in timeline dir and audio_cache
                            if not os.path.exists(audio_path):
                                base = os.path.basename(audio_path)
                                search_candidates = [
                                    os.path.join(os.path.dirname(file_path), base),
                                    os.path.join(os.path.dirname(file_path), 'audio_cache', base),
                                    os.path.join('audio_cache', base),
                                ]
                                for cand in search_candidates:
                                    try:
                                        if os.path.exists(cand):
                                            audio_path = cand
                                            break
                                    except Exception:
                                        pass
                            if os.path.exists(audio_path):
                                # Programmatically load the audio file
                                self.audio_file = audio_path
                                fname = os.path.basename(audio_path)

                                # Load audio data based on format
                                ext = os.path.splitext(fname)[1].lower()
                                if ext == '.wav':
                                    with wave.open(audio_path, 'rb') as wf:
                                        self.audio_duration = wf.getnframes() / wf.getframerate()
                                        frames = wf.readframes(wf.getnframes())
                                        self.audio_data = struct.unpack(f'<{len(frames)//2}h', frames)
                                else:
                                    # For other formats, use mutagen + soundfile
                                    try:
                                        import mutagen
                                        import soundfile as sf
                                        import numpy as np

                                        audio_info = mutagen.File(audio_path)
                                        if audio_info and hasattr(audio_info.info, 'length'):
                                            self.audio_duration = audio_info.info.length

                                        try:
                                            data, samplerate = sf.read(audio_path)
                                            if len(getattr(data, 'shape', [])) > 1:
                                                data = np.mean(data, axis=1)
                                            self.audio_data = (data * 32767).astype(np.int16).tolist()
                                        except Exception:
                                            self.audio_data = None
                                    except Exception:
                                        pass

                                self.audio_label.config(text=fname, foreground="lime")
                            else:
                                try:
                                    debug_log(f"AUDIO LOAD: Missing audio file {orig_path}; tried fallback paths, not found")
                                except Exception:
                                    pass

                        # Load video file if present
                        video_path = metadata.get("video_file")
                        if video_path:
                            try:
                                # Resolve relative/moved paths
                                orig_vpath = video_path
                                if not os.path.isabs(video_path):
                                    candidate = os.path.join(os.path.dirname(file_path), video_path)
                                    if os.path.exists(candidate):
                                        video_path = candidate
                                if not os.path.exists(video_path):
                                    base = os.path.basename(video_path)
                                    search_candidates = [
                                        os.path.join(os.path.dirname(file_path), base),
                                    ]
                                    for cand in search_candidates:
                                        try:
                                            if os.path.exists(cand):
                                                video_path = cand
                                                break
                                        except Exception:
                                            pass
                                if os.path.exists(video_path):
                                    self.video_file = video_path
                                    self.media_type = "video"
                                    # Load video to get duration
                                    try:
                                        self._load_video_file(video_path)
                                    except Exception as e:
                                        debug_log(f"VIDEO LOAD: Error loading video: {e}")
                                else:
                                    try:
                                        debug_log(f"VIDEO LOAD: Missing video file {orig_vpath}; tried fallback paths, not found")
                                    except Exception:
                                        pass
                            except Exception as e:
                                debug_log(f"VIDEO LOAD: Error processing video path: {e}")

                        # Load session names, markers, loop state, and network prefs
                        self.session_names = metadata.get("session_names", {})
                        # Convert string keys back to integers for session_names
                        self.session_names = {int(k): v for k, v in self.session_names.items()}
                        self.markers = metadata.get("markers", [])
                        # Load MIDI markers and normalize types
                        raw_midi = metadata.get("midi_markers", [])
                        normalized_midi = []
                        for m in raw_midi:
                            if not isinstance(m, dict):
                                continue
                            try:
                                t = float(m.get("t", 0.0))
                            except Exception:
                                t = 0.0
                            try:
                                note = int(m.get("note", 0))
                            except Exception:
                                note = 0
                            try:
                                velocity = int(m.get("velocity", 0))
                            except Exception:
                                velocity = 0
                            try:
                                channel = int(m.get("channel", 1))
                            except Exception:
                                channel = 1
                            try:
                                duration = float(m.get("duration", 0.0))
                            except Exception:
                                duration = 0.0
                            label = m.get("label", "")
                            normalized_midi.append({
                                "t": t,
                                "note": note,
                                "velocity": velocity,
                                "channel": channel,
                                "duration": duration,
                                "label": label
                            })
                        self.midi_markers = normalized_midi
                        # Load OSC markers and normalize types
                        raw_osc = metadata.get("osc_markers", [])
                        normalized_osc = []
                        for m in raw_osc:
                            if not isinstance(m, dict):
                                continue
                            try:
                                t = float(m.get("t", 0.0))
                            except Exception:
                                t = 0.0
                            name = str(m.get("name", "OSC"))
                            ip = str(m.get("ip", "127.0.0.1"))
                            try:
                                port = int(m.get("port", 8000))
                            except Exception:
                                port = 8000
                            address = str(m.get("address", "/"))
                            args = m.get("args", [])
                            if not isinstance(args, list):
                                args = [str(args)]
                            normalized_osc.append({
                                "t": t,
                                "name": name,
                                "ip": ip,
                                "port": port,
                                "address": address,
                                "args": args
                            })
                        self.osc_markers = normalized_osc
                        # Load SMPTE markers (now timecode lanes with backward compatibility)
                        try:
                            raw_smpte = metadata.get("smpte_markers", [])
                            normalized_smpte = []
                            for m in raw_smpte:
                                if not isinstance(m, dict):
                                    continue
                                try:
                                    t = float(m.get("t", 0.0))
                                except Exception:
                                    t = 0.0
                                name = str(m.get("name", "Timecode"))
                                try:
                                    duration = float(m.get("duration", 0.0))
                                except Exception:
                                    duration = 0.0
                                
                                # New fields for per-lane timecode configuration
                                source = str(m.get("source", "smpte"))  # Default to SMPTE for backward compatibility
                                device = str(m.get("device", "Auto"))
                                try:
                                    frame_rate = float(m.get("frame_rate", 30))
                                except Exception:
                                    frame_rate = 30.0
                                use_smpte_rate = bool(m.get("use_smpte_rate", False))
                                is_master = bool(m.get("is_master", False))
                                
                                lane = {
                                    "t": t,
                                    "name": name,
                                    "duration": duration,
                                    "source": source,
                                    "device": device,
                                    "frame_rate": frame_rate,
                                    "use_smpte_rate": use_smpte_rate,
                                    "is_master": is_master
                                }
                                normalized_smpte.append(lane)
                                
                                # Track master lane index
                                if is_master:
                                    self.timecode_master_lane = len(normalized_smpte) - 1
                            
                            self.smpte_markers = normalized_smpte
                        except Exception:
                            self.smpte_markers = getattr(self, "smpte_markers", [])
                        # Load TTS markers
                        try:
                            raw_tts = metadata.get("tts_markers", [])
                            normalized_tts = []
                            for m in raw_tts:
                                if not isinstance(m, dict):
                                    continue
                                try:
                                    t = float(m.get("t", 0.0))
                                except Exception:
                                    t = 0.0
                                text = str(m.get("text", ""))
                                device = m.get("device", "")
                                cached_file = m.get("cached_file")
                                normalized_tts.append({"t": t, "text": text, "device": device, "cached_file": cached_file})
                            self.tts_markers = normalized_tts
                        except Exception:
                            self.tts_markers = getattr(self, "tts_markers", [])
                        # TTS pre-caching disabled per request
                        # try:
                        #     self._prepare_tts_cache_async()
                        # except Exception:
                        #     pass
                        # Load recent OSC IPs list
                        try:
                            ips = metadata.get("recent_osc_ips", [])
                            if isinstance(ips, list):
                                self.recent_osc_ips = [str(ip) for ip in ips if isinstance(ip, (str, int, float))]
                        except Exception:
                            pass
                        # Load presets
                        try:
                            p_osc = metadata.get("osc_presets", {})
                            if isinstance(p_osc, dict):
                                self.osc_presets = p_osc
                        except Exception:
                            pass
                        try:
                            p_midi = metadata.get("midi_presets", {})
                            if isinstance(p_midi, dict):
                                self.midi_presets = p_midi
                        except Exception:
                            pass
                        try:
                            p_tts = metadata.get("tts_presets", [])
                            if isinstance(p_tts, list):
                                self.tts_presets = p_tts
                        except Exception:
                            pass
                        self.loop_enabled = metadata.get("loop_enabled", False)
                        self.loop_start = metadata.get("loop_start", 0.0)
                        self.loop_end = metadata.get("loop_end", 0.0)
                        # Load OSC network interface preference
                        try:
                            self.osc_network_interface = metadata.get("osc_network_interface", self.settings.get("osc_network_interface", "0.0.0.0"))
                        except Exception:
                            self.osc_network_interface = self.settings.get("osc_network_interface", "0.0.0.0")
                        # Load session lane assignments
                        try:
                            sla = metadata.get("session_lane_assignments", {})
                            if isinstance(sla, dict):
                                # Convert keys/values to int where possible
                                self.session_lane_assignments = {int(k): int(v) for k, v in sla.items() if str(k).isdigit()}
                            else:
                                self.session_lane_assignments = {}
                        except Exception:
                            self.session_lane_assignments = getattr(self, "session_lane_assignments", {})
                        # Load explicit lane index assignments
                        try:
                            slia = metadata.get("session_lane_index_assignments", {})
                            if isinstance(slia, dict):
                                self.session_lane_index_assignments = {int(k): int(v) for k, v in slia.items() if str(k).isdigit()}
                            else:
                                self.session_lane_index_assignments = {}
                        except Exception:
                            self.session_lane_index_assignments = getattr(self, "session_lane_index_assignments", {})
                        # Load created Art-Net lanes
                        try:
                            cal = metadata.get("created_artnet_lanes", [0, 1])
                            if isinstance(cal, list):
                                self.created_artnet_lanes = set(int(x) for x in cal if isinstance(x, (int, str)) and str(x).lstrip('-').isdigit())
                            else:
                                self.created_artnet_lanes = set([0, 1])
                        except Exception:
                            self.created_artnet_lanes = set([0, 1])
                        # Load lane names
                        try:
                            ln = metadata.get("lane_names", {})
                            if isinstance(ln, dict):
                                self.lane_names = {int(k): str(v) for k, v in ln.items() if str(k).lstrip('-').isdigit()}
                            else:
                                self.lane_names = {}
                        except Exception:
                            self.lane_names = {}
                        # Load session priority settings (optional)
                        try:
                            pr_enabled = metadata.get("session_priority_enabled", False)
                            pr_map = metadata.get("session_priorities", {})
                            # Convert keys back to int if saved as strings
                            if isinstance(pr_map, dict):
                                pr_map = {int(k): int(v) for k, v in pr_map.items() if str(k).isdigit()}
                            self.session_priority_enabled = bool(pr_enabled)
                            self.session_priorities = pr_map if isinstance(pr_map, dict) else {}
                            try:
                                debug_log(f"META LOAD: session_priority_enabled={self.session_priority_enabled} sessions={len(self.session_priorities)}")
                            except Exception:
                                pass
                            # Reflect in UI checkbox if available
                            try:
                                if hasattr(self, 'session_priority_var') and self.session_priority_var:
                                    self.session_priority_var.set(self.session_priority_enabled)
                            except Exception:
                                pass
                        except Exception:
                            pass
                        # Load last TTS device preference
                        try:
                            ltd = metadata.get("last_tts_device")
                            if ltd is not None:
                                self.last_tts_device = ltd
                                if isinstance(getattr(self, 'settings', None), dict):
                                    self.settings['last_tts_device'] = ltd
                                    self._save_settings()
                        except Exception:
                            pass
                    # Apply SMPTE settings from metadata (frame rate & device),
                    # but force-enable based on marker presence.
                    try:
                        self.smpte_input_device = str(metadata.get("smpte_input_device", self.settings.get("smpte_input_device", "Auto")))
                        fr = metadata.get("smpte_frame_rate", self.settings.get("smpte_frame_rate", "30"))
                        try:
                            self.smpte_frame_rate = float(str(fr).replace('DF','').strip())
                        except Exception:
                            self.smpte_frame_rate = 30.0
                    except Exception:
                        pass
                    # Auto-toggle SMPTE enabled flag strictly by marker presence (LEGACY - for files with no per-lane config)
                    # Do NOT auto-start global listeners if lanes exist - lanes manage their own listeners
                    try:
                        has_lanes = bool(getattr(self, 'smpte_markers', []))
                        if not has_lanes:
                            # No timecode lanes - use global listener settings
                            # Keep existing enabled state from settings
                            pass
                        else:
                            # Timecode lanes exist - per-lane mode
                            # Do NOT auto-enable global listeners
                            # Each lane will start its own listener via _start_timecode_lane_listener
                            debug_log(f"Timecode lanes found: {len(self.smpte_markers)} - using per-lane listeners")
                            # Start listeners for each lane
                            for i, lane in enumerate(self.smpte_markers):
                                try:
                                    if lane.get('is_master', False):
                                        debug_log(f"Starting listener for MASTER lane {i}: {lane.get('name', 'Unnamed')} [{lane.get('source', 'smpte').upper()}]")
                                    self._start_timecode_lane_listener(i)
                                except Exception as e:
                                    debug_log(f"Failed to start listener for lane {i}: {e}")
                    except Exception:
                        pass
                except Exception:
                    pass

            # If palette view is active, refresh to show shortcuts from the newly loaded metadata
            try:
                if getattr(self, 'monitor_mode', 'monitor') == 'palette' and hasattr(self, '_refresh_palette'):
                    self._refresh_palette()
            except Exception:
                pass

            self.waveform_cached = False
            try:
                # If audio is present, prune anything beyond audio length
                try:
                    if getattr(self, 'audio_file', None) and getattr(self, 'audio_duration', 0.0):
                        self._prune_content_beyond_audio()
                except Exception:
                    pass
                self._update_canvas_view()
            except Exception:
                # Silently ignore canvas update errors on load - data is already loaded
                pass
            # Request robust zoom-to-fit after open
            try:
                self._request_zoom_fit(150)
            except Exception:
                try:
                    self._zoom_fit()
                except Exception:
                    pass
            # Also fit again after the next canvas configure (final size)
            try:
                self._fit_on_next_configure = True
            except Exception:
                pass
            # Ensure a post-draw fit runs once the first full draw completes
            try:
                self._fit_pending_after_draw = True
            except Exception:
                pass
            # Final safety net: verify fit shortly after open
            try:
                self.root.after(600, lambda: self._ensure_open_fit(checks_remaining=2))
            except Exception:
                pass
            # Opening a file resets dirty state
            try:
                self.is_dirty = False
            except Exception:
                pass

            # Remember last opened file for auto-restore
            self.current_timeline_path = file_path
            self._update_window_title()
            if remember and isinstance(getattr(self, 'settings', None), dict):
                try:
                    self.settings["last_opened_timeline"] = file_path
                    self._save_settings()
                except Exception:
                    pass
            return True
        except Exception as e:
            try:
                debug_log(f"ERROR: File open failed for {file_path}: {e}")
            except Exception:
                pass
            if show_error and not self.timeline_data:
                try:
                    messagebox.showerror("Error", f"Failed to load timeline: {e}")
                except Exception:
                    pass
            return False

    def _prepare_tts_cache_async(self):
        """TTS pre-caching disabled."""
        return

    def _prepare_tts_cache(self):
        """TTS pre-caching disabled."""
        return

    def _save_timeline(self):
        """Save timeline (all captures) with audio file reference."""
        # Use full timeline_data if available, otherwise fall back to recorded_events
        data_to_save = self.timeline_data if self.timeline_data else self.recorded_events
        # Allow saving when there are MIDI/OSC/TTS/timecode markers even if no DMX events
        if (
            not data_to_save
            and not self.midi_markers
            and not self.markers
            and not getattr(self, "osc_markers", [])
            and not getattr(self, "tts_markers", [])
            and not getattr(self, "smpte_markers", [])
        ):
            messagebox.showwarning("Warning", "No events or markers to save")
            return

        def _set_mark_in(self):
            """Set loop start (Mark In) at current playhead."""
            try:
                self.loop_start = float(self.playhead_pos)
                if self.loop_enabled and self.loop_end > self.loop_start:
                    self.waveform_cached = False
                    self._update_canvas_view()
                # Update status label
                try:
                    self._show_status(f"Mark In: {self._format_time(self.loop_start)}")
                except Exception:
                    pass
            except Exception:
                pass

        def _set_mark_out(self):
            """Set loop end (Mark Out) at current playhead."""
            try:
                self.loop_end = float(self.playhead_pos)
                if self.loop_enabled and self.loop_end > self.loop_start:
                    self.waveform_cached = False
                    self._update_canvas_view()
                try:
                    self._show_status(f"Mark Out: {self._format_time(self.loop_end)}")
                except Exception:
                    pass
            except Exception:
                pass

        def _toggle_loop_enabled(self):
            """Toggle loop enabled/disabled and refresh UI/button text."""
            try:
                self.loop_enabled = not getattr(self, 'loop_enabled', False)
                # Update button text
                try:
                    if hasattr(self, 'loop_toggle_btn') and self.loop_toggle_btn:
                        self.loop_toggle_btn.config(text=("Loop Enabled" if self.loop_enabled else "Loop Disabled"))
                except Exception:
                    pass
                # Update view labels and loop region
                self.waveform_cached = False
                self._update_canvas_view()
                # Persist setting if settings dict exists
                try:
                    if isinstance(getattr(self, 'settings', None), dict):
                        self.settings['loop_enabled'] = self.loop_enabled
                        self._save_settings()
                except Exception:
                    pass
            except Exception:
                pass
        
        # Determine save path: prefer current timeline path; if missing, prompt user
        file_path = getattr(self, "current_timeline_path", None)
        if not file_path:
            try:
                from tkinter import filedialog
                file_path = filedialog.asksaveasfilename(
                    title="Save Timeline",
                    defaultextension=".timeline",
                    filetypes=[("Timeline files", "*.timeline"), ("All files", "*.*")]
                )
            except Exception:
                file_path = None
        if file_path:
            try:
                try:
                    debug_log(f"FILE SAVE: {file_path}")
                except Exception:
                    pass
                from timeline.format import save_timeline
                import json
                
                # Save timeline (DMX events may be empty if only markers/MIDI are present)
                save_timeline(data_to_save or [], file_path)
                
                # Save metadata with audio file path, session names, markers, and loop
                metadata = {
                    "audio_file": self.audio_file if self.audio_file else None,
                    "video_file": getattr(self, 'video_file', None),
                    "media_type": getattr(self, 'media_type', 'audio'),
                    "video_output_monitor": getattr(self, 'video_output_monitor', 0),
                    "video_fullscreen_on_play": getattr(self, 'video_fullscreen_on_play', False),
                    "timestamp": time.strftime("%Y-%m-%d %H:%M:%S"),
                    "events_count": len(data_to_save),
                    "session_names": self.session_names,
                    "markers": self.markers,
                    "midi_markers": self.midi_markers,
                    "osc_markers": self.osc_markers,
                    # Persist TTS markers
                    "tts_markers": getattr(self, "tts_markers", []),
                    # Persist SMPTE markers and settings
                    "smpte_markers": getattr(self, "smpte_markers", []),
                    "smpte_enabled": bool(getattr(self, "smpte_enabled", False)),
                    "smpte_input_device": str(getattr(self, "smpte_input_device", self.settings.get("smpte_input_device", "Auto"))),
                    "smpte_frame_rate": str(getattr(self, "smpte_frame_rate", self.settings.get("smpte_frame_rate", "30"))),
                    # Persist core runtime preferences so timelines reopen consistently
                    "network_interface": getattr(self, "network_interface", self.settings.get("network_interface", "0.0.0.0")),
                    "audio_device": getattr(self, "audio_device", self.settings.get("audio_device", None)),
                    "midi_output_port": getattr(self, "midi_output_port", self.settings.get("midi_output_port", None)),
                    # Persist list of recent OSC target IPs for dropdowns
                    "recent_osc_ips": getattr(self, "recent_osc_ips", []),
                    # Persist presets for OSC and MIDI so dropdowns populate on reopen
                    "osc_presets": getattr(self, "osc_presets", {}),
                    "midi_presets": getattr(self, "midi_presets", {}),
                    # Persist TTS presets used in palette
                    "tts_presets": getattr(self, "tts_presets", []),
                    "loop_enabled": self.loop_enabled,
                    "loop_start": self.loop_start,
                    "loop_end": self.loop_end,
                    # Persist session priority configuration (optional)
                    "session_priority_enabled": getattr(self, "session_priority_enabled", False),
                    # Ensure JSON-serializable keys (convert to strings)
                    "session_priorities": {str(k): int(v) for k, v in getattr(self, "session_priorities", {}).items()},
                    # Persist OSC network interface selection
                    "osc_network_interface": getattr(self, "osc_network_interface", self.settings.get("osc_network_interface", "0.0.0.0"))
                }
                # Persist session lane assignments mapping (session -> target session id)
                try:
                    sla = getattr(self, "session_lane_assignments", {}) or {}
                    metadata["session_lane_assignments"] = {str(k): int(v) for k, v in sla.items() if v is not None}
                except Exception:
                    metadata["session_lane_assignments"] = {}
                # Persist explicit lane index assignments
                try:
                    slia = getattr(self, "session_lane_index_assignments", {}) or {}
                    metadata["session_lane_index_assignments"] = {str(k): int(v) for k, v in slia.items()}
                except Exception:
                    metadata["session_lane_index_assignments"] = {}
                # Persist created Art-Net lanes
                try:
                    cal = getattr(self, "created_artnet_lanes", set([0, 1]))
                    metadata["created_artnet_lanes"] = sorted(list(cal))
                except Exception:
                    metadata["created_artnet_lanes"] = [0, 1]
                # Persist lane names
                try:
                    ln = getattr(self, "lane_names", {})
                    metadata["lane_names"] = {str(k): v for k, v in ln.items()}
                except Exception:
                    metadata["lane_names"] = {}
                # Persist last chosen TTS device for convenience
                try:
                    metadata["last_tts_device"] = getattr(self, "last_tts_device", self.settings.get("last_tts_device"))
                except Exception:
                    pass
                
                metadata_path = file_path + ".meta"
                with open(metadata_path, 'w') as f:
                    json.dump(metadata, f, indent=2)
                try:
                    debug_log(f"META SAVE: session_priority_enabled={metadata.get('session_priority_enabled', False)} sessions={len(metadata.get('session_priorities', {}))}")
                except Exception:
                    pass
                try:
                    self.current_timeline_path = file_path
                    self._update_window_title()
                    if isinstance(getattr(self, 'settings', None), dict):
                        self.settings["last_opened_timeline"] = file_path
                        self._save_settings()
                except Exception:
                    pass
                # Mark clean on successful save
                try:
                    self.is_dirty = False
                    self._update_window_title()
                except Exception:
                    pass
                
                # Silent success
            except Exception as e:
                try:
                    debug_log(f"ERROR: File save failed for {file_path}: {e}")
                except Exception:
                    pass
                messagebox.showerror("Error", f"Failed to save timeline: {e}")
    
    def _save_timeline_as(self):
        """Prompt for a path and save timeline to that file."""
        try:
            from tkinter import filedialog
        except Exception:
            filedialog = None
        data_to_save = self.timeline_data if self.timeline_data else self.recorded_events
        if (
            not data_to_save
            and not self.midi_markers
            and not self.markers
            and not getattr(self, "osc_markers", [])
            and not getattr(self, "tts_markers", [])
            and not getattr(self, "smpte_markers", [])
        ):
            messagebox.showwarning("Warning", "No events or markers to save")
            return
        file_path = None
        try:
            if filedialog:
                file_path = filedialog.asksaveasfilename(
                    title="Save Timeline As",
                    defaultextension=".timeline",
                    filetypes=[("Timeline files", "*.timeline"), ("All files", "*.*")]
                )
        except Exception:
            file_path = None
        if not file_path:
            return
        try:
            self.current_timeline_path = file_path
        except Exception:
            pass
        self._save_timeline()

    def _start_recording_quiet_menu(self):
        """Start recording with Art-Net output muted (Record → Record Quiet)."""
        try:
            self.artnet_output_muted = True
            debug_log("Art-Net output muted for quiet recording (menu)")
        except Exception:
            pass
        try:
            self._start_recording()
        except Exception:
            pass

    # ==========================================================================
    # ART-NET RECORDING - RAW PACKET CAPTURE (TESTED & WORKING - DO NOT MODIFY)
    # ==========================================================================
    # This method processes raw captured packets after recording stops.
    # Raw packets are stored as (time, universe, bytes) tuples during capture
    # and converted to timeline events here for maximum capture performance.
    # ==========================================================================
    def _convert_raw_captures_to_events(self, raw_events, session_id):
        """
        Convert raw captured Art-Net packets to timeline events.
        
        This is called AFTER recording stops to avoid any processing overhead
        during live capture. Raw packets are stored as minimal (t, universe, bytes)
        tuples during capture for maximum speed.
        
        Args:
            raw_events: List of (capture_time, universe, packet_bytes) tuples
            session_id: Session ID to tag events with
        
        Returns:
            List of timeline event dicts with base64-encoded payloads
        """
        events = []
        for capture_t, universe, data in raw_events:
            event = {
                "t": capture_t,
                "universe": universe,
                "opcode": 80,
                "payload": base64.b64encode(data).decode("ascii"),
                "session": session_id,
                "sparse": False
            }
            events.append(event)
        return events
    # ======================== END ART-NET RECORDING ===========================

    def _start_recording(self):
        """Start recording Art-Net packets."""
        if self.recording:
            return
        # Require either audio or SMPTE transport; otherwise warn
        if not self.audio_file and not bool(getattr(self, 'smpte_enabled', False)):
            try:
                messagebox.showwarning("Recording", "Load audio or enable SMPTE to record.")
            except Exception:
                pass
            return

        # Start a new capture session and keep prior captures on the timeline
        self.capture_session += 1
        self.current_session_id = self.capture_session
        # Default priority: newest session highest unless edited
        try:
            self.session_priorities[self.current_session_id] = self.current_session_id
        except Exception:
            pass
        # Auto-assign to a non-overlapping lane: find sessions at current playhead time and pick the next available lane
        try:
            if not hasattr(self, 'session_lane_index_assignments'):
                self.session_lane_index_assignments = {}
            
            # Find all sessions that overlap the current playhead position
            playhead_t = float(self.playhead_pos)
            occupied_lanes = set()
            if self.timeline_data:
                # Check which sessions have events near the playhead (within 0.5s tolerance)
                sessions_at_playhead = set()
                for evt in self.timeline_data:
                    if abs(evt.get('t', 0) - playhead_t) < 0.5:
                        sid = evt.get('session', 1)
                        sessions_at_playhead.add(sid)
                # Map those sessions to their lane indices
                for sid in sessions_at_playhead:
                    lane_idx = self.session_lane_index_assignments.get(sid)
                    if lane_idx is not None:
                        occupied_lanes.add(lane_idx)
            
            # If user set an active lane and it's free, use it; otherwise find next free lane
            target_lane = None
            if getattr(self, 'active_lane_index', None) is not None:
                if self.active_lane_index not in occupied_lanes:
                    target_lane = self.active_lane_index
            
            # If no explicit lane or it's occupied, find first free lane starting from 0
            if target_lane is None:
                lane_candidate = 0
                while lane_candidate in occupied_lanes:
                    lane_candidate += 1
                target_lane = lane_candidate
            
            self.session_lane_index_assignments[int(self.current_session_id)] = int(target_lane)
            try:
                debug_log(f"RECORD TO LANE: sid={self.current_session_id} lane_index={target_lane} (occupied={sorted(occupied_lanes)})")
            except Exception:
                pass
        except Exception:
            pass
        self.recording = True
        self.recorded_events = []
        force_log(f"RECORDING STARTED: session={self.current_session_id}")
        # Reset per-universe diffs so each session captures a fresh baseline
        try:
            self._capture_prev_frame = {}
        except Exception:
            pass
        # Reset hybrid ignore-on-capture state per universe for this recording
        try:
            self._ignore_full_sent = set()
        except Exception:
            pass
        # Initialize dynamic baseline for ignore-on-capture if enabled
        try:
            if getattr(self, 'ignored_on_capture_enabled', False):
                if not hasattr(self, 'ignored_baseline'):
                    self.ignored_baseline = {}
                # Initialize baseline from current monitor values for selected universe and filtered channels
                u = getattr(self, 'selected_universe', 0)
                values = getattr(self, 'dmx_values', {}).get(u, {})
                if values:
                    self.ignored_baseline.setdefault(u, {})
                    channels = None
                    if getattr(self, 'dmx_filter_enabled', False) and getattr(self, 'dmx_filter_channels', None):
                        try:
                            channels = [int(c)+1 for c in self.dmx_filter_channels if 0 <= int(c) < 512]
                        except Exception:
                            channels = None
                    # If no explicit filter, use learned set if present; else all 1..512
                    if not channels:
                        learned = getattr(self, 'ignored_on_capture', {}).get(u, set())
                        channels = list(learned) if learned else list(range(1, 513))
                    for ch in channels:
                        try:
                            self.ignored_baseline[u][ch] = int(values.get(ch, 0))
                        except Exception:
                            pass
        except Exception:
            pass
        
        # Determine transport: audio or SMPTE (fallback to timer if neither)
        use_audio = bool(self.audio_file)
        # Allow SMPTE to run regardless of audio presence; SMPTE can act as transport overlay
        use_smpte = bool(getattr(self, 'smpte_enabled', False))
        # Always start recording from current playhead position
        recording_start_offset = float(self.playhead_pos)
        if not self.is_playing:
            if use_audio:
                # Start audio playback from current playhead
                try:
                    self._play_audio()
                except Exception:
                    pass
            elif use_smpte:
                # Ensure SMPTE listener is running
                try:
                    self._ensure_smpte_listener_running()
                except Exception:
                    pass
        # If already playing, don't restart audio/SMPTE
        
        # Ensure normal playback runs so markers (MIDI/OSC/TTS) fire during recording
        was_already_playing = self.is_playing
        if not was_already_playing:
            try:
                self._play()
            except Exception:
                pass
        
        # Update capture indicator
        self._set_record_indicator(True)
        def recording_playhead_thread():
            start_time = time.perf_counter()
            last_update = 0
            # Precompute SMPTE extent if available for auto-stop
            smpte_end = 0.0
            try:
                if use_smpte and getattr(self, 'smpte_markers', None):
                    smpte_end = max([m.get('t', 0.0) + float(m.get('duration', 0.0)) for m in self.smpte_markers] or [0.0])
            except Exception:
                smpte_end = 0.0
            while self.recording and self.is_playing:
                # Playback thread updates playhead/UI; avoid overriding here to keep markers in sync
                time.sleep(0.05)
                
                # Auto-stop when transport reaches end (audio or SMPTE)
                if use_audio and self.playhead_pos >= self.audio_duration:
                    self.recording = False
                    self.is_playing = False
                    def _finalize_auto_stop():
                        try:
                            self._set_record_indicator(False)
                            # Reset Record toggle button visual state
                            try:
                                if hasattr(self, "record_btn") and self.record_btn:
                                    self.record_btn.configure(text="● Record", bg="#424242", fg="white", activebackground="#2c2c2c", activeforeground="white")
                            except Exception:
                                pass
                            # Append recorded events to timeline when auto-stopping at end of audio
                            if not self.timeline_data:
                                self.timeline_data = []
                            if getattr(self, 'recorded_events', None):
                                self.timeline_data.extend(self.recorded_events)
                            # Refresh view
                            self._update_canvas_view()
                        except Exception:
                            pass
                    self.root.after(0, _finalize_auto_stop)
                    break
                if use_smpte and smpte_end > 0 and self.playhead_pos >= smpte_end:
                    self.recording = False
                    self.is_playing = False
                    def _finalize_auto_stop():
                        try:
                            self._set_record_indicator(False)
                            # Reset Record toggle button visual state
                            try:
                                if hasattr(self, "record_btn") and self.record_btn:
                                    self.record_btn.configure(text="● Record", bg="#424242", fg="white", activebackground="#2c2c2c", activeforeground="white")
                            except Exception:
                                pass
                            # Append recorded events to timeline when auto-stopping at end of SMPTE extent
                            if not self.timeline_data:
                                self.timeline_data = []
                            if getattr(self, 'recorded_events', None):
                                self.timeline_data.extend(self.recorded_events)
                            # Refresh view
                            self._update_canvas_view()
                        except Exception:
                            pass
                    self.root.after(0, _finalize_auto_stop)
                    break
        
        threading.Thread(target=recording_playhead_thread, daemon=True).start()

    def _optimize_recorded_events(self, events):
        """Post-process recorded events to remove duplicates (keep only changes).
        
        Converts raw captures to proper format:
        - First frame per universe as full baseline
        - Subsequent frames only if DMX values changed (sparse)
        """
        if not events:
            return events
        
        optimized = []
        prev_frame = {}  # universe -> bytearray(512)
        
        for evt in events:
            universe = evt.get('universe', 0)
            
            # Handle both raw_data (new format) and payload (old format)
            raw_data = evt.get('raw_data')
            if raw_data:
                # New format: raw packet data
                if len(raw_data) < 18:
                    continue
                header = raw_data[:18]
                dmx_data = bytearray(raw_data[18:18+512])
            else:
                # Old format: base64 payload
                payload_b64 = evt.get('payload', '')
                try:
                    payload = base64.b64decode(payload_b64) if payload_b64 else b''
                except Exception:
                    payload = b''
                if len(payload) < 18:
                    continue
                header = payload[:18]
                dmx_data = bytearray(payload[18:18+512])
            
            if len(dmx_data) < 512:
                dmx_data.extend(b'\x00' * (512 - len(dmx_data)))
            
            prev = prev_frame.get(universe)
            
            if prev is None:
                # First frame for this universe - keep as full
                prev_frame[universe] = bytearray(dmx_data)
                # Convert to standard format with base64 payload
                full_evt = {
                    "t": evt.get('t', 0),
                    "universe": universe,
                    "opcode": 80,
                    "payload": base64.b64encode(header + bytes(dmx_data)).decode("ascii"),
                    "session": evt.get('session', 1)
                }
                optimized.append(full_evt)
            else:
                # Compare with previous frame
                has_changes = False
                for ch_i in range(512):
                    if dmx_data[ch_i] != prev[ch_i]:
                        has_changes = True
                        break
                
                if has_changes:
                    # Something changed - keep as full packet (not sparse) for simple playback
                    full_evt = {
                        "t": evt.get('t', 0),
                        "universe": universe,
                        "opcode": 80,
                        "payload": base64.b64encode(header + bytes(dmx_data)).decode("ascii"),
                        "session": evt.get('session', 1)
                    }
                    optimized.append(full_evt)
                    # Update prev frame
                    prev_frame[universe] = bytearray(dmx_data)
                # else: no changes, skip this frame
        
        return optimized

    def _toggle_recording(self):
        """Toggle Art-Net recording: start if idle, stop if currently recording."""
        try:
            if getattr(self, 'recording', False):
                self._stop_recording()
            else:
                self._start_recording()
        except Exception:
            pass
    
    def _stop_recording(self):
        """Stop recording."""
        if not self.recording:
            messagebox.showwarning("Warning", "Not recording")
            return
        
        self.recording = False
        self.is_playing = False
        self._stop_audio()
        
        # Convert raw captured data to proper event format
        # This is done AFTER recording to not slow down capture
        # Uses protected method _convert_raw_captures_to_events (DO NOT MODIFY)
        raw_events = getattr(self, '_capture_raw_events', [])
        force_log(f"CAPTURE COMPLETE: Converting {len(raw_events)} raw packets to events...")
        
        session_id = getattr(self, "current_session_id", 1)
        self.recorded_events = self._convert_raw_captures_to_events(raw_events, session_id)
        
        # Clear raw storage
        self._capture_raw_events = []
        
        # Log capture statistics
        try:
            recv_count = getattr(self, '_capture_recv_count', 0)
            recorded_count = len(self.recorded_events)
            start_time = getattr(self, '_capture_start_time', None)
            if start_time:
                elapsed = time.perf_counter() - start_time
                force_log(f"CAPTURE STATS: recv={recv_count} recorded={recorded_count} elapsed={elapsed:.2f}s rate={recorded_count/elapsed:.1f}/s")
            else:
                force_log(f"CAPTURE STATS: recv={recv_count} recorded={recorded_count}")
            # Reset counters
            self._capture_recv_count = 0
            self._capture_start_time = None
        except Exception as e:
            force_log(f"CAPTURE STATS error: {e}")
        
        # POST-PROCESS: Optionally reduce to changes-only
        if self.recorded_events and getattr(self, 'record_changes_only', False):
            force_log(f"POST-PROCESS: Converting {len(self.recorded_events)} events to changes-only format...")
            optimized_events = self._optimize_recorded_events(self.recorded_events)
            force_log(f"POST-PROCESS: Reduced to {len(optimized_events)} events ({len(self.recorded_events) - len(optimized_events)} duplicates removed)")
            self.recorded_events = optimized_events
        
        # Update Record toggle button UI state
        try:
            if hasattr(self, "record_btn") and self.record_btn:
                self.record_btn.configure(text="● Record", bg="#424242", fg="white", activebackground="#2c2c2c", activeforeground="white")
        except Exception:
            pass
        
        # Remove sampled events from current session and replace with ALL recorded events
        if not self.timeline_data:
            self.timeline_data = []
        # Remove all events from the current recording session (these were sampled during recording)
        current_session = getattr(self, 'current_session_id', None)
        if current_session is not None:
            self.timeline_data = [e for e in self.timeline_data if e.get('session', 1) != current_session]
        # Now add ALL recorded events for this session
        force_log(f"ADDING TO TIMELINE: {len(self.recorded_events)} events for session {current_session}")
        self.timeline_data.extend(self.recorded_events)
        force_log(f"TIMELINE NOW HAS: {len(self.timeline_data)} total events")
        self._update_canvas_view()
        
        # Update capture indicator
        self._set_record_indicator(False)
        
        # Reset any Art-Net mute state set by quiet recording
        try:
            if getattr(self, 'artnet_output_muted', False):
                self.artnet_output_muted = False
                debug_log("Art-Net output unmuted after recording stop")
            if hasattr(self, 'record_quiet_btn') and self.record_quiet_btn:
                self.record_quiet_btn.configure(text="● Record (Quiet)", bg="#424242", fg="white", activebackground="#2c2c2c", activeforeground="white")
        except Exception:
            pass

        messagebox.showinfo("Stopped", f"Recorded {len(self.recorded_events)} Art-Net events")
    
    def _rewind(self):
        """Rewind playhead to the beginning."""
        self._stop()  # Stop playback if playing
        self.playhead_pos = 0.0
        self.waveform_cached = False
        self._update_canvas_view()
        # Ensure timeline view moves to playhead (start)
        try:
            if hasattr(self, 'canvas') and self.canvas:
                self.canvas.xview_moveto(0)
        except Exception:
            pass
    
    def _start_midi_clock(self):
        """Start MIDI Clock output thread."""
        if not self.midi_clock_enabled:
            debug_log("MIDI Clock: Disabled in settings")
            return
        if self._midi_clock_running:
            debug_log("MIDI Clock: Already running")
            return
        
        # Check if we have a valid output device
        clock_device = self.midi_clock_device if self.midi_clock_device else self.midi_output_port
        if not clock_device or clock_device == "Disable MIDI Output":
            debug_log(f"MIDI Clock: No valid output device (clock_device={self.midi_clock_device}, midi_output={self.midi_output_port})")
            return
        
        try:
            debug_log(f"MIDI Clock: Starting at {self.midi_clock_bpm} BPM on device {clock_device}")
            self._midi_clock_running = True
            # Reset message counter for debug logging
            self._midi_clock_msg_count = 0
            
            def clock_sender():
                """Send MIDI Clock messages at 24 PPQ."""
                try:
                    # Calculate interval between clock pulses
                    # 24 pulses per quarter note, BPM = quarter notes per minute
                    pulses_per_second = (self.midi_clock_bpm / 60.0) * 24.0
                    interval = 1.0 / pulses_per_second if pulses_per_second > 0 else 0.02
                    
                    # Send Start message if transport enabled
                    if self.midi_clock_send_transport:
                        self._send_midi_clock_message(0xFA)  # MIDI Start
                    
                    while self._midi_clock_running:
                        # Send Clock pulse (0xF8)
                        self._send_midi_clock_message(0xF8)
                        time.sleep(interval)
                        
                except Exception as e:
                    debug_log(f"MIDI Clock thread error: {e}")
            
            self._midi_clock_thread = threading.Thread(target=clock_sender, daemon=True)
            self._midi_clock_thread.start()
            
            # Update status
            try:
                if hasattr(self, 'midi_clock_status_var'):
                    self.midi_clock_status_var.set(f"Status: Active ({self.midi_clock_bpm} BPM, 24 PPQ)")
            except Exception:
                pass
            
            # Update transport bar indicator
            try:
                if hasattr(self, 'midi_clock_indicator'):
                    dark = getattr(self, 'theme', 'dark') == 'dark'
                    self.midi_clock_indicator.configure(
                        fg="#00ff00" if dark else "#00aa00",  # Active green
                        text=f"⏱ Clock {int(self.midi_clock_bpm)} BPM"
                    )
            except Exception:
                pass
                
        except Exception as e:
            debug_log(f"Failed to start MIDI Clock: {e}")
            self._midi_clock_running = False
    
    def _stop_midi_clock(self):
        """Stop MIDI Clock output thread."""
        if not self._midi_clock_running:
            return
        
        try:
            self._midi_clock_running = False
            
            # Send Stop message if transport enabled
            if self.midi_clock_send_transport:
                self._send_midi_clock_message(0xFC)  # MIDI Stop
            
            # Wait for thread to finish
            if self._midi_clock_thread:
                self._midi_clock_thread.join(timeout=0.5)
                self._midi_clock_thread = None
            
            # Close clock device handle if separate from main MIDI
            if self._midi_clock_handle and HAS_WINDOWS_MIDI:
                try:
                    winmm = ctypes.windll.winmm
                    winmm.midiOutClose(self._midi_clock_handle)
                    self._midi_clock_handle = None
                except Exception:
                    pass
            
            # Update status
            try:
                if hasattr(self, 'midi_clock_status_var'):
                    self.midi_clock_status_var.set("Status: Inactive")
            except Exception:
                pass
            
            # Update transport bar indicator
            try:
                if hasattr(self, 'midi_clock_indicator'):
                    dark = getattr(self, 'theme', 'dark') == 'dark'
                    self.midi_clock_indicator.configure(
                        fg="#666666",  # Inactive gray
                        text="⏱ MIDI Clock"
                    )
            except Exception:
                pass
                
        except Exception as e:
            debug_log(f"Failed to stop MIDI Clock: {e}")
    
    # --- MIDI Timecode (MTC) output ---
    def _get_mtc_rate_code(self, fps):
        """Return MTC frame rate code for given fps.
        0=24, 1=25, 2=29.97 (DF), 3=30."""
        try:
            if abs(fps - 24.0) < 0.01:
                return 0
            if abs(fps - 25.0) < 0.01:
                return 1
            # Treat 29.97 as code 2; exact drop-frame math is not applied here
            if abs(fps - 29.97) < 0.05:
                return 2
            return 3
        except Exception:
            return 3

    def _send_mtc_quarter_frame(self, frame_type, value_nibble, device):
        """Send a single MTC Quarter Frame message (status 0xF1).
        frame_type: 0..7, value_nibble: 0..15."""
        try:
            if not device or device == "Disable MIDI Output":
                return
            status = 0xF1
            data = ((frame_type & 0x0F) << 4) | (value_nibble & 0x0F)
            if HAS_WINDOWS_MIDI:
                try:
                    # Use the pre-opened handle from _start_mtc_output
                    if self._mtc_handle:
                        winmm = ctypes.windll.winmm
                        # Quarter-frame is 2-byte short message
                        msg_word = status | (data << 8)
                        winmm.midiOutShortMsg(self._mtc_handle, msg_word)
                    else:
                        # Handle not open - this shouldn't happen if _start_mtc_output succeeded
                        pass
                except Exception as e:
                    debug_log(f"Windows MTC QF send error: {e}")
            elif HAS_MIDI_MIDO:
                try:
                    import mido
                    # If mido supports quarter_frame, prefer it; else fallback sending raw
                    try:
                        with mido.open_output(device) as port:
                            msg = mido.Message('quarter_frame', frame_type=int(frame_type), value=int(value_nibble))
                            port.send(msg)
                    except Exception:
                        with mido.open_output(device) as port:
                            port.send(mido.Message.from_bytes([status, data]))
                except Exception as e:
                    debug_log(f"Mido MTC QF send error: {e}")
        except Exception as e:
            debug_log(f"MTC QF send error: {e}")

    def _start_mtc_output(self):
        """Start sending MIDI Timecode (quarter-frame) synchronized to playhead."""
        try:
            print(f"[MTC] _start_mtc_output called: enabled={self.mtc_enabled}, running={self._mtc_running}")
            if not self.mtc_enabled:
                print("[MTC] MTC is disabled, not starting")
                return
            if self._mtc_running:
                print("[MTC] MTC already running, not starting")
                return

            # Resolve output device
            # None = use MIDI Note Output, "__midi_clock__" = use MIDI Clock device
            if self.mtc_device == "__midi_clock__":
                device = self.midi_clock_device if self.midi_clock_device else self.midi_output_port
                print(f"[MTC] Using MIDI Clock device: {device} (clock={self.midi_clock_device}, note={self.midi_output_port})")
            elif self.mtc_device:
                device = self.mtc_device
                print(f"[MTC] Using specific device: {device}")
            else:
                device = self.midi_output_port
                print(f"[MTC] Using MIDI Note Output device: {device}")
            
            if not device or device == "Disable MIDI Output":
                print(f"[MTC] No valid output device ({device}); not starting")
                return

            # Check if MTC Generator window is using the same device
            # The generator stores its handle in a dict within the window's closure
            # We can't easily access it, so just log a warning
            debug_log(f"MTC: Starting output on {device}")

            # Resolve frame rate (prefer SMPTE setting when available)
            fps = float(self.mtc_frame_rate)
            try:
                if self.mtc_use_smpte_rate and hasattr(self, 'smpte_frame_rate') and self.smpte_frame_rate:
                    fps = float(self.smpte_frame_rate)
            except Exception:
                pass
            fps_code = self._get_mtc_rate_code(fps)

            # Pre-open the device handle BEFORE starting the thread
            # This way we get immediate feedback if the device is busy
            mtc_handle = None
            use_shared_handle = False
            
            if HAS_WINDOWS_MIDI:
                print(f"[MTC] Using Windows MIDI API")
                try:
                    dev_id = self._parse_midi_device_id(device)
                    print(f"[MTC] Parsed device ID: {dev_id}")
                    if dev_id is not None:
                        # Check if we can share the existing MIDI handle (same device)
                        # Parse the MIDI note output device ID for comparison
                        note_dev_id = None
                        if self.midi_output_port:
                            try:
                                note_dev_id = self._parse_midi_device_id(self.midi_output_port)
                            except:
                                pass
                        
                        # If same device as MIDI notes, we need to share or create a shared handle
                        if note_dev_id == dev_id:
                            if self.windows_midi_handle:
                                # MIDI notes handle exists - share it
                                mtc_handle = self.windows_midi_handle
                                use_shared_handle = True
                                print(f"[MTC] Sharing existing handle with MIDI notes (device id={dev_id})")
                            else:
                                # Same device but no handle yet - open it and share with MIDI notes
                                winmm = ctypes.windll.winmm
                                handle = ctypes.c_void_p()
                                res = winmm.midiOutOpen(ctypes.byref(handle), dev_id, 0, 0, 0)
                                if res == 0:
                                    mtc_handle = handle
                                    # Also set it for MIDI notes to use
                                    self.windows_midi_handle = handle
                                    use_shared_handle = True
                                    print(f"[MTC] Opened shared handle for MTC and MIDI notes (device id={dev_id})")
                                else:
                                    print(f"[MTC] Failed to open Windows MIDI device {device} - error code {res}")
                                    return
                        else:
                            # Different device - open a separate handle
                            winmm = ctypes.windll.winmm
                            handle = ctypes.wintypes.HANDLE()
                            res = winmm.midiOutOpen(ctypes.byref(handle), dev_id, 0, 0, 0)
                            if res == 0:
                                mtc_handle = handle
                                print(f"[MTC] Opened separate MTC device {device} (id={dev_id})")
                            else:
                                print(f"[MTC] Failed to open Windows MIDI device {device} - error code {res}. Device may be in use.")
                                return
                    else:
                        print(f"[MTC] Could not parse device ID for {device}")
                        return
                except Exception as e:
                    print(f"[MTC] Error opening Windows MIDI: {e}")
                    return
            elif HAS_MIDI_MIDO:
                print(f"[MTC] Using mido - will open device per-message")
                # mido opens/closes per message, so we just verify the device exists
                try:
                    import mido
                    available = mido.get_output_names()
                    if device not in available:
                        print(f"[MTC] Device {device} not found in mido outputs: {available}")
                        return
                    print(f"[MTC] Device {device} found in mido outputs")
                except Exception as e:
                    print(f"[MTC] Error checking mido device: {e}")
                    return
            else:
                print("[MTC] No MIDI backend available (neither Windows MIDI nor mido)")
                return
            
            self._mtc_handle = mtc_handle
            self._mtc_use_shared_handle = use_shared_handle
            self._mtc_running = True

            def _mtc_thread_fn():
                try:
                    # Quarter-frame messages are sent 4 times per frame
                    interval = 1.0 / max(0.1, (fps * 4.0))
                    qf_index = 0
                    while self._mtc_running:
                        # Snapshot current playhead
                        t = max(0.0, float(self.playhead_pos))
                        total_frames = int(round(t * fps))
                        frames = total_frames % int(round(fps))
                        seconds_total = int(total_frames // int(round(fps)))
                        seconds = seconds_total % 60
                        minutes_total = seconds_total // 60
                        minutes = minutes_total % 60
                        hours = (minutes_total // 60) % 24

                        # Compose value nibble for current quarter-frame type
                        ft = qf_index & 0x07
                        if ft == 0:
                            val = frames & 0x0F
                        elif ft == 1:
                            val = (frames >> 4) & 0x01
                        elif ft == 2:
                            val = seconds & 0x0F
                        elif ft == 3:
                            val = (seconds >> 4) & 0x03
                        elif ft == 4:
                            val = minutes & 0x0F
                        elif ft == 5:
                            val = (minutes >> 4) & 0x03
                        elif ft == 6:
                            val = hours & 0x0F
                        else:
                            # Type 7: hours MSB and frame rate code
                            val = ((fps_code & 0x03) << 1) | ((hours >> 4) & 0x01)

                        self._send_mtc_quarter_frame(ft, val, device)

                        qf_index = (qf_index + 1) % 8
                        time.sleep(interval)
                except Exception as e:
                    debug_log(f"MTC thread error: {e}")
                finally:
                    # Ensure handle is closed on stop - but NOT if shared with MIDI notes
                    if self._mtc_handle and HAS_WINDOWS_MIDI and not getattr(self, '_mtc_use_shared_handle', False):
                        try:
                            winmm = ctypes.windll.winmm
                            winmm.midiOutClose(self._mtc_handle)
                        except Exception:
                            pass
                    self._mtc_handle = None

            self._mtc_thread = threading.Thread(target=_mtc_thread_fn, daemon=True)
            self._mtc_thread.start()
            try:
                debug_log(f"MTC: Started (fps={fps}, code={fps_code}) on {device}")
            except Exception:
                pass
        except Exception as e:
            debug_log(f"Failed to start MTC: {e}")

    def _stop_mtc_output(self):
        """Stop MIDI Timecode output."""
        try:
            if not self._mtc_running:
                return
            self._mtc_running = False
            if self._mtc_thread:
                try:
                    self._mtc_thread.join(timeout=0.5)
                except Exception:
                    pass
                self._mtc_thread = None
            # Close handle if open - but NOT if shared with MIDI notes
            if self._mtc_handle and HAS_WINDOWS_MIDI and not getattr(self, '_mtc_use_shared_handle', False):
                try:
                    winmm = ctypes.windll.winmm
                    winmm.midiOutClose(self._mtc_handle)
                except Exception:
                    pass
            self._mtc_handle = None
            self._mtc_use_shared_handle = False
            try:
                debug_log("MTC: Stopped")
            except Exception:
                pass
        except Exception as e:
            debug_log(f"Failed to stop MTC: {e}")

    def _send_midi_clock_message(self, status_byte):
        """Send a MIDI Clock system real-time message."""
        try:
            # Determine which device to use
            clock_device = self.midi_clock_device if self.midi_clock_device else self.midi_output_port
            
            if not clock_device or clock_device == "Disable MIDI Output":
                return
            
            # Log the first few messages for debugging
            if not hasattr(self, '_midi_clock_msg_count'):
                self._midi_clock_msg_count = 0
            self._midi_clock_msg_count += 1
            if self._midi_clock_msg_count <= 5 or status_byte != 0xF8:
                msg_names = {0xF8: 'Clock', 0xFA: 'Start', 0xFC: 'Stop', 0xFB: 'Continue'}
                debug_log(f"MIDI Clock: Sending {msg_names.get(status_byte, hex(status_byte))} to {clock_device}")
            
            if HAS_WINDOWS_MIDI:
                # Use Windows MIDI API to send system real-time message
                try:
                    # Open device if not already open
                    if self._midi_clock_handle is None:
                        dev_id = self._parse_midi_device_id(clock_device)
                        if dev_id is not None:
                            winmm = ctypes.windll.winmm
                            handle = ctypes.wintypes.HANDLE()
                            res = winmm.midiOutOpen(ctypes.byref(handle), dev_id, 0, 0, 0)
                            if res == 0:
                                self._midi_clock_handle = handle
                    
                    if self._midi_clock_handle:
                        winmm = ctypes.windll.winmm
                        # Send short message: system real-time messages are 1 byte
                        msg = status_byte
                        winmm.midiOutShortMsg(self._midi_clock_handle, msg)
                except Exception as e:
                    debug_log(f"Windows MIDI Clock send error: {e}")
            
            elif HAS_MIDI_MIDO:
                # Use mido to send system real-time message
                try:
                    import mido
                    # Map status bytes to mido message types
                    msg_map = {
                        0xF8: 'clock',
                        0xFA: 'start',
                        0xFC: 'stop',
                        0xFB: 'continue'
                    }
                    msg_type = msg_map.get(status_byte)
                    if msg_type:
                        with mido.open_output(clock_device) as port:
                            port.send(mido.Message(msg_type))
                except Exception as e:
                    debug_log(f"Mido MIDI Clock send error: {e}")
                    
        except Exception as e:
            debug_log(f"MIDI Clock message send error: {e}")
    
    def _parse_midi_device_id(self, device_str):
        """Parse device ID from '[N] Device Name' format."""
        try:
            if device_str and device_str.startswith('['):
                end = device_str.find(']')
                if end > 0:
                    return int(device_str[1:end])
        except Exception:
            pass
        return None

    # ==========================================================================
    # SESSION PRIORITY - PER-CHANNEL MERGING (TESTED & WORKING - DO NOT MODIFY)
    # ==========================================================================
    # This method implements per-channel session priority for Art-Net playback.
    # Channels are owned by the session that has CHANGES on them (not just data).
    # This prevents flickering when multiple sessions overlap on the same universe.
    # ==========================================================================
    def _prepare_packets_with_session_priority(self, sorted_events, session_priorities):
        """
        Prepare Art-Net packets with per-channel session priority merging.
        
        Algorithm:
        1. Pre-scan all events to find which channels CHANGE in each session
        2. Assign channel ownership to highest-priority session with changes
        3. Build merged frames where each channel comes from its owning session
        
        Args:
            sorted_events: List of timeline events sorted by time
            session_priorities: Dict mapping session_id -> priority (lower = higher priority)
        
        Returns:
            List of (time, universe, packet_bytes) tuples ready for playback
        """
        from collections import defaultdict
        import struct
        
        prepared_packets = []
        
        # ===== PHASE 1: Pre-scan to find which channels CHANGE in each session =====
        # channel_changes[universe][channel] = set of sessions that have changes on this channel
        channel_changes = defaultdict(lambda: defaultdict(set))
        # Track previous frame per session per universe to detect changes
        session_prev_frame = defaultdict(lambda: defaultdict(lambda: None))
        
        for evt in sorted_events:
            u = int(evt.get('universe', 0))
            s = int(evt.get('session', 1))
            payload_b64 = evt.get('payload', '')
            try:
                payload = base64.b64decode(payload_b64) if payload_b64 else b''
            except:
                continue
            if len(payload) < 18:
                continue
            dmx = payload[18:18+512]
            
            prev = session_prev_frame[s][u]
            if prev is not None:
                # Compare with previous frame for this session/universe
                for ch in range(min(len(dmx), len(prev), 512)):
                    if dmx[ch] != prev[ch]:
                        channel_changes[u][ch].add(s)
            session_prev_frame[s][u] = dmx
        
        # ===== PHASE 2: Assign channel ownership based on priority =====
        # channel_owner[universe][channel] = session_id (highest priority session with changes)
        channel_owner = defaultdict(dict)
        for u in channel_changes:
            for ch in channel_changes[u]:
                sessions_with_changes = channel_changes[u][ch]
                if sessions_with_changes:
                    # Pick highest priority (lowest number) session
                    owner = min(sessions_with_changes, key=lambda s: int(session_priorities.get(s, 9999)))
                    channel_owner[u][ch] = owner
        
        # Log channel ownership summary
        ownership_summary = {}
        for u in channel_owner:
            sessions_owning = set(channel_owner[u].values())
            ownership_summary[u] = {s: sum(1 for ch, o in channel_owner[u].items() if o == s) for s in sessions_owning}
        force_log(f"SESSION PRIORITY: Channel ownership by universe: {dict(ownership_summary)}")
        
        # ===== PHASE 3: Build merged frames at each time point =====
        # Group events by time window (5ms) and universe
        time_window_ms = 5  # 5ms windows
        time_groups = defaultdict(lambda: defaultdict(list))  # time_bucket -> universe -> [(session, dmx_data)]
        
        for evt in sorted_events:
            t = evt.get('t', 0)
            t_bucket = int(t * 1000 / time_window_ms) * time_window_ms
            u = int(evt.get('universe', 0))
            s = int(evt.get('session', 1))
            payload_b64 = evt.get('payload', '')
            try:
                payload = base64.b64decode(payload_b64) if payload_b64 else b''
            except:
                continue
            if len(payload) < 18:
                continue
            dmx = payload[18:18+512]
            time_groups[t_bucket][u].append((s, dmx))
        
        # Track last known value per session per universe per channel for filling gaps
        last_value_by_session = defaultdict(lambda: defaultdict(lambda: bytearray(512)))
        
        # Build merged packets
        for t_bucket in sorted(time_groups.keys()):
            t = t_bucket / 1000.0
            for u, session_data_list in time_groups[t_bucket].items():
                # Update last known values
                for s, dmx in session_data_list:
                    for ch in range(min(len(dmx), 512)):
                        last_value_by_session[s][u][ch] = dmx[ch]
                
                # Build merged frame using channel ownership
                merged = bytearray(512)
                for ch in range(512):
                    owner = channel_owner[u].get(ch)
                    if owner is not None:
                        # Use the owner session's last known value for this channel
                        merged[ch] = last_value_by_session[owner][u][ch]
                    else:
                        # No owner - use highest priority session that has data
                        for s, dmx in sorted(session_data_list, key=lambda x: int(session_priorities.get(x[0], 9999))):
                            if ch < len(dmx):
                                merged[ch] = dmx[ch]
                                break
                
                # Build Art-Net packet header
                seq_val = (t_bucket // time_window_ms) & 0xFF
                header = b"Art-Net\x00" + struct.pack('<H', 0x5000) + struct.pack('>H', 14) + bytes([seq_val, 0]) + struct.pack('<H', u) + struct.pack('>H', 512)
                packet = header + bytes(merged)
                prepared_packets.append((t, u, packet))
        
        force_log(f"SESSION PRIORITY: Prepared {len(prepared_packets)} merged packets from {len(sorted_events)} events")
        return prepared_packets
    # ======================== END SESSION PRIORITY ============================

    def _play(self):
        """Start playback."""
        if not self.timeline_data and not self.audio_file and not self.video_file and not self.midi_markers and not getattr(self, 'smpte_markers', []):
            messagebox.showwarning("Warning", "Load a timeline/media file or add MIDI/OSC/SMPTE markers first")
            return
        
        if self.is_playing:
            return
        
        # Stop any existing audio/video first to ensure clean start from new position
        # Don't deactivate fullscreen since we're about to activate it again
        self._stop_audio()
        self._stop_video(deactivate_fullscreen=False)
        
        self.is_playing = True
        self.waveform_cached = True  # Enable fast update mode
        speed = float(self.speed_var.get())
        target = self.target_var.get()
        
        # IMPORTANT: Set up video on main thread BEFORE starting playback thread
        # Tkinter operations must happen on the main thread
        if self.video_file and self._video_player:
            self._setup_video_for_playback()
        
        # Start MIDI Clock if enabled
        try:
            self._start_midi_clock()
        except Exception as e:
            print(f"[MIDI Clock] Start error: {e}")
        # Start MIDI Timecode if enabled
        try:
            print(f"[MTC] Attempting to start MTC output (enabled={self.mtc_enabled}, device={self.mtc_device})")
            self._start_mtc_output()
        except Exception as e:
            print(f"[MTC] Start error: {e}")
        
        try:
            force_log(f"PLAY START: t={self.playhead_pos:.3f}, speed={speed}, target={target}, events={len(self.timeline_data) if self.timeline_data else 0}")
            debug_log(f"PLAY START: t={self.playhead_pos:.3f}, speed={speed}, target={target}, events={len(self.timeline_data) if self.timeline_data else 0}, midi={len(self.midi_markers)}, osc={len(self.osc_markers) if hasattr(self,'osc_markers') else 0}, audio={'yes' if self.audio_file else 'no'}")
        except Exception:
            pass
        # Ensure settings contain the playback protection flag to persist across runs
        try:
            if 'protect_playback_from_markers' not in self.settings:
                self.settings['protect_playback_from_markers'] = True
                self._save_settings()
            # Add a toggle for verbose Art-Net logging
            if 'verbose_artnet_logging' not in self.settings:
                self.settings['verbose_artnet_logging'] = False
                self._save_settings()
        except Exception:
            pass

        def playback_thread():
            try:
                sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
                sock.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
                sock.setblocking(False)  # Non-blocking for fast sends
                # Bind to selected interface to control egress
                try:
                    if self.network_interface:
                        sock.bind((self.network_interface, 0))
                except Exception:
                    pass
                
                # Capture start time FIRST, then start audio
                start_time = time.perf_counter()
                playback_start = self.playhead_pos
                
                # Start audio or video from current playhead position
                if self.video_file and self._video_player:
                    self._play_video()
                elif self.audio_file:
                    self._play_audio()
                
                # Calculate max duration from audio/video, timeline data, MIDI, or SMPTE markers
                if self.audio_file or self.video_file:
                    max_duration = self.audio_duration
                else:
                    max_duration = 0.0
                    if self.timeline_data:
                        try:
                            max_duration = max(max_duration, max([e.get('t', 0.0) for e in self.timeline_data], default=0.0))
                        except Exception:
                            pass
                    if self.midi_markers:
                        try:
                            max_duration = max(max_duration, max([m.get('t', 0.0) + float(m.get('duration', 0.1)) for m in self.midi_markers], default=0.0))
                        except Exception:
                            pass
                    if getattr(self, 'smpte_markers', None):
                        try:
                            max_duration = max(max_duration, max([m.get('t', 0.0) + float(m.get('duration', 0.0)) for m in self.smpte_markers], default=0.0))
                        except Exception:
                            pass
                    if max_duration <= 0.0:
                        max_duration = 10.0  # Fallback default
                try:
                    if self.settings.get('verbose_artnet_logging', False):
                        debug_log(f"ARTNET: playback thread start target={target} interface={getattr(self,'network_interface',None)} max_duration={max_duration:.3f}")
                except Exception:
                    pass
                
                # Prepare events - PRE-DECODE all payloads for fast playback
                sorted_events = sorted(self.timeline_data, key=lambda e: e.get('t', 0)) if self.timeline_data else []
                
                # Pre-decode all base64 payloads into ready-to-send packets
                prepared_packets = []
                
                # SESSION PRIORITY: Use dedicated method for per-channel merging
                if getattr(self, 'session_priority_enabled', False) and getattr(self, 'session_priorities', {}):
                    force_log(f"SESSION PRIORITY: Enabled, priorities={self.session_priorities}")
                    prepared_packets = self._prepare_packets_with_session_priority(sorted_events, self.session_priorities)
                else:
                    # No priority - just decode all packets
                    for evt in sorted_events:
                        t = evt.get('t', 0)
                        u = int(evt.get('universe', 0))
                        payload_b64 = evt.get('payload', '')
                        try:
                            packet = base64.b64decode(payload_b64) if payload_b64 else b''
                        except Exception:
                            packet = b''
                        if len(packet) >= 18:
                            prepared_packets.append((t, u, packet))
                
                event_index = 0
                self._playback_packet_count = 0  # Reset packet counter
                
                # ===== DEDICATED DMX SENDER THREAD =====
                # This thread ONLY sends DMX - no UI, no MIDI, no logging
                dmx_stop_event = threading.Event()
                dmx_loop_event = threading.Event()  # Signal to restart from loop_start
                dmx_start_time = [None]  # Use list to allow modification from inner function
                dmx_loop_params = [None, None]  # [loop_start, new_base_time] set by main thread
                
                def dmx_sender():
                    """Ultra-minimal DMX sender - runs in its own thread with no other work."""
                    try:
                        dmx_sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
                        dmx_sock.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
                        if self.network_interface:
                            try:
                                dmx_sock.bind((self.network_interface, 0))
                            except:
                                pass
                        
                        current_playback_start = playback_start
                        idx = 0
                        # Skip to starting position
                        while idx < len(prepared_packets) and prepared_packets[idx][0] < current_playback_start:
                            idx += 1
                        
                        # Wait for main thread to signal start
                        while dmx_start_time[0] is None and not dmx_stop_event.is_set():
                            time.sleep(0.0001)
                        
                        if dmx_stop_event.is_set():
                            dmx_sock.close()
                            return
                        
                        base_time = dmx_start_time[0]
                        muted = getattr(self, 'artnet_output_muted', False)
                        
                        # Media latency compensation - send DMX earlier to sync with audio/video
                        # Higher value = send DMX earlier (to compensate for buffer delay)
                        # Use video latency when video is playing, audio latency otherwise
                        if self.video_file and self._video_player:
                            media_latency = self.settings.get('dmx_video_sync_offset', 0.05)  # 50ms default for video
                            force_log(f"DMX SENDER: video_latency={media_latency*1000:.0f}ms packets={len(prepared_packets)}")
                        else:
                            media_latency = self.settings.get('dmx_audio_sync_offset', 0.05)  # 50ms default for audio
                            force_log(f"DMX SENDER: audio_latency={media_latency*1000:.0f}ms packets={len(prepared_packets)}")
                        
                        # Main send loop - minimal overhead, with loop support
                        while not dmx_stop_event.is_set():
                            # Check for loop restart signal
                            if dmx_loop_event.is_set():
                                dmx_loop_event.clear()
                                # Get new loop parameters
                                loop_start_pos, new_base = dmx_loop_params
                                if loop_start_pos is not None:
                                    current_playback_start = loop_start_pos
                                    base_time = new_base
                                    # Reset index to loop start
                                    idx = 0
                                    while idx < len(prepared_packets) and prepared_packets[idx][0] < current_playback_start - 0.1:
                                        idx += 1
                                    force_log(f"DMX SENDER: Loop restart at {current_playback_start:.2f}s, idx={idx}")
                            
                            # Check if we've sent all packets
                            if idx >= len(prepared_packets):
                                # Wait for loop signal or stop
                                time.sleep(0.01)
                                continue
                            
                            t, u, packet = prepared_packets[idx]
                            
                            # Calculate when to send this packet
                            # Subtract latency from base_time to send packets EARLIER
                            send_at = (base_time - media_latency) + (t - current_playback_start) / speed
                            
                            # Busy-wait until send time (sub-ms precision)
                            while time.perf_counter() < send_at:
                                if dmx_stop_event.is_set() or dmx_loop_event.is_set():
                                    break
                                # Tiny sleep if we have time, otherwise spin
                                remaining = send_at - time.perf_counter()
                                if remaining > 0.002:
                                    time.sleep(0.001)
                            
                            if dmx_stop_event.is_set():
                                break
                            if dmx_loop_event.is_set():
                                continue  # Handle loop at top of main loop
                            
                            # Send immediately
                            if not muted:
                                try:
                                    dmx_sock.sendto(packet, (target, 6454))
                                    self._playback_packet_count += 1
                                except:
                                    pass
                            idx += 1
                        
                        dmx_sock.close()
                    except Exception as e:
                        pass
                
                # Start DMX sender thread
                dmx_thread = threading.Thread(target=dmx_sender, daemon=True)
                dmx_thread.start()
                
                # Signal DMX thread to start (sync with audio/playback start)
                dmx_start_time[0] = start_time
                
                # Skip to events near the starting playhead position
                while event_index < len(prepared_packets) and prepared_packets[event_index][0] < playback_start - 0.1:
                    event_index += 1
                
                # Playhead animation loop
                
                # Sort MIDI markers by time for efficient playback
                sorted_midi = sorted(self.midi_markers, key=lambda m: m['t']) if self.midi_markers else []
                debug_log(f"DEBUG: Prepared {len(prepared_packets)} DMX packets, {len(sorted_midi)} MIDI markers")
                midi_index = 0
                
                # Skip to MIDI markers near the starting playhead position
                while midi_index < len(sorted_midi) and sorted_midi[midi_index]['t'] < playback_start - 0.1:
                    midi_index += 1
                # Sort OSC markers by time
                sorted_osc = sorted(self.osc_markers, key=lambda m: m['t']) if self.osc_markers else []
                osc_index = 0
                while osc_index < len(sorted_osc) and sorted_osc[osc_index]['t'] < playback_start - 0.1:
                    osc_index += 1
                # Sort TTS markers by time
                sorted_tts = sorted(self.tts_markers, key=lambda m: m['t']) if getattr(self, 'tts_markers', None) else []
                tts_index = 0
                while tts_index < len(sorted_tts) and sorted_tts[tts_index]['t'] < playback_start - 0.1:
                    tts_index += 1
                
                # Kick off UI heartbeat to keep playhead visible
                try:
                    self._ensure_playhead_heartbeat()
                except Exception:
                    pass
                try:
                    # Light the Play button while running
                    self.root.after(0, lambda: self._set_transport_lights('play'))
                except Exception:
                    pass
                while self.is_playing:
                    # Use timer-based playhead (reliable, no audio callback race conditions)
                    elapsed = (time.perf_counter() - start_time) * speed
                    self.playhead_pos = playback_start + elapsed
                    
                    # Log playhead update during recording (first 10 updates only, verbose only)
                    if self.recording and self.verbose_logging:
                        if not hasattr(self, '_record_playhead_log_count'):
                            self._record_playhead_log_count = 0
                        self._record_playhead_log_count += 1
                        if self._record_playhead_log_count <= 10:
                            debug_log(f"REC PLAYHEAD: t={self.playhead_pos:.4f} elapsed={elapsed:.4f}")
                    
                    # Handle loop region
                    if self.loop_enabled and self.loop_end > self.loop_start:
                        if self.playhead_pos >= self.loop_end:
                            # Loop back to start
                            self.playhead_pos = self.loop_start
                            playback_start = self.loop_start
                            start_time = time.perf_counter()
                            
                            # Reset event index to loop start
                            event_index = 0
                            while event_index < len(sorted_events) and sorted_events[event_index].get('t', 0) < self.loop_start - 0.1:
                                event_index += 1
                            last_sent_time = self.loop_start - 1.0
                            
                            # Reset MIDI marker index to loop start
                            midi_index = 0
                            while midi_index < len(sorted_midi) and sorted_midi[midi_index]['t'] < self.loop_start - 0.1:
                                midi_index += 1
                            self.last_sent_midi = {}
                            # Reset OSC marker index to loop start
                            osc_index = 0
                            while osc_index < len(sorted_osc) and sorted_osc[osc_index]['t'] < self.loop_start - 0.1:
                                osc_index += 1
                            try:
                                self.last_sent_osc = {}
                            except Exception:
                                pass
                            # Reset TTS marker index to loop start
                            tts_index = 0
                            while tts_index < len(sorted_tts) and sorted_tts[tts_index]['t'] < self.loop_start - 0.1:
                                tts_index += 1
                            try:
                                self.last_sent_tts = {}
                            except Exception:
                                pass
                            
                            # Restart audio/video at loop start so media loops with playhead
                            if self.video_file and self._video_player:
                                try:
                                    # Seek video to loop start position
                                    self._video_player.seek(self.loop_start)
                                except Exception:
                                    pass
                            elif self.audio_file:
                                try:
                                    self._stop_audio()
                                except Exception:
                                    pass
                                try:
                                    # _play_audio starts from current self.playhead_pos
                                    self._play_audio()
                                except Exception:
                                    pass
                            
                            # Signal DMX sender thread to restart from loop position
                            try:
                                dmx_loop_params[0] = self.loop_start
                                dmx_loop_params[1] = start_time  # New base time
                                dmx_loop_event.set()
                            except Exception:
                                pass
                    
                    # Update canvas via main thread; guard against shutdown
                    # Throttle to ~30fps to not slow down playback loop
                    if not hasattr(self, '_last_canvas_update'):
                        self._last_canvas_update = 0
                    now = time.perf_counter()
                    if now - self._last_canvas_update > 0.033:  # ~30fps
                        self._last_canvas_update = now
                        try:
                            self.root.after(0, self._update_canvas_view)
                        except Exception:
                            pass
                    
                    # Stop when audio ends (unless looping)
                    if not self.loop_enabled and self.playhead_pos >= max_duration:
                        try:
                            if self.settings.get('verbose_artnet_logging', False):
                                debug_log(f"ARTNET: playback end playhead={self.playhead_pos:.3f} max_duration={max_duration:.3f}")
                        except Exception:
                            pass
                        break
                    
                    # DMX is handled by dedicated sender thread - no DMX code here
                    
                    # Send MIDI markers for current time window
                    if sorted_midi:
                        while midi_index < len(sorted_midi):
                            midi_marker = sorted_midi[midi_index]
                            midi_time = midi_marker['t']
                            
                            # If MIDI marker is beyond current playhead, wait for next frame
                            if midi_time > self.playhead_pos + 0.05:
                                break
                            
                            # Send MIDI note if we haven't sent this one yet
                            marker_id = id(midi_marker)
                            if marker_id not in self.last_sent_midi or self.last_sent_midi[marker_id] < midi_time:
                                try:
                                    debug_log(f"DEBUG: Triggering MIDI at t={self.playhead_pos:.3f} for marker t={midi_time:.3f}")
                                    note = midi_marker.get('note', 60)
                                    velocity = midi_marker.get('velocity', 100)
                                    channel = midi_marker.get('channel', 1)
                                    duration = midi_marker.get('duration', 0.1)
                                    debug_log(f"DEBUG: MIDI params note={note} velocity={velocity} channel={channel} duration={duration} port={self.midi_output_port}")
                                    self._send_midi_note(note, velocity, channel, duration)
                                    self.last_sent_midi[marker_id] = midi_time
                                except Exception as e:
                                    debug_log(f"MIDI playback error: {e}")
                            
                            midi_index += 1

                    # Send OSC markers for current time window
                    if sorted_osc:
                        while osc_index < len(sorted_osc):
                            osc_marker = sorted_osc[osc_index]
                            osc_time = osc_marker.get('t', 0.0)
                            if osc_time > self.playhead_pos + 0.05:
                                break
                            marker_id = id(osc_marker)
                            if marker_id not in self.last_sent_osc or self.last_sent_osc[marker_id] < osc_time:
                                try:
                                    ip = str(osc_marker.get('ip', '127.0.0.1'))
                                    port = int(osc_marker.get('port', 8000))
                                    address = str(osc_marker.get('address', '/'))
                                    args = osc_marker.get('args', [])
                                    self._send_osc(ip, port, address, args)
                                    self.last_sent_osc[marker_id] = osc_time
                                except Exception as e:
                                    debug_log(f"OSC playback error: {e}")
                            osc_index += 1

                    # Send TTS markers for current time window
                    if sorted_tts:
                        while tts_index < len(sorted_tts):
                            tts_marker = sorted_tts[tts_index]
                            tts_time = tts_marker.get('t', 0.0)
                            if tts_time > self.playhead_pos + 0.05:
                                break
                            marker_id = id(tts_marker)
                            if marker_id not in self.last_sent_tts or self.last_sent_tts[marker_id] < tts_time:
                                try:
                                    # Log marker hit details for diagnostics
                                    try:
                                        dev = tts_marker.get('device')
                                        cf = tts_marker.get('cached_file')
                                        dur = tts_marker.get('duration')
                                        ap = len(getattr(self, '_tts_pending', []))
                                        ac = len(getattr(self, '_tts_streams', []))
                                        debug_log(f"TTS HIT: now={self.playhead_pos:.3f} marker_t={tts_time:.3f} device={dev} cached={bool(cf)} duration={dur} pending={ap} active={ac}")
                                    except Exception:
                                        pass
                                    # Play/synthesize in playback thread (non-blocking playback via sounddevice)
                                    try:
                                        before_active = len(getattr(self, '_tts_streams', []))
                                        before_pending = len(getattr(self, '_tts_pending', []))
                                        self._play_tts(tts_marker)
                                        self.last_sent_tts[marker_id] = tts_time
                                        after_active = len(getattr(self, '_tts_streams', []))
                                        after_pending = len(getattr(self, '_tts_pending', []))
                                        try:
                                            debug_log(f"TTS RESULT: active {before_active}->{after_active} pending {before_pending}->{after_pending}")
                                        except Exception:
                                            pass
                                    except Exception as e:
                                        debug_log(f"TTS trigger failed: {e}")
                                except Exception as e:
                                    debug_log(f"TTS playback error: {e}")
                            tts_index += 1
                    
                    # Minimal sleep - only if no packets are imminent
                    if prepared_packets and event_index < len(prepared_packets):
                        next_t = prepared_packets[event_index][0]
                        now_elapsed = (time.perf_counter() - start_time) * speed + playback_start
                        if next_t - now_elapsed > 0.005:  # More than 5ms until next packet
                            time.sleep(0.0005)  # 0.5ms sleep
                    else:
                        time.sleep(0.001)
                
                sock.close()
            except Exception as e:
                try:
                    debug_log(f"ERROR: Playback exception: {e}")
                except Exception:
                    pass
                try:
                    # Show the error on the Tk main thread to avoid crashes
                    self.root.after(0, lambda: messagebox.showerror("Playback Error", str(e)))
                except Exception:
                    pass
            finally:
                # Stop DMX sender thread
                dmx_stop_event.set()
                
                self.is_playing = False
                self.waveform_cached = False
                self._stop_audio()
                self.last_sent_osc = {}
                self.last_sent_tts = {}
                try:
                    pkt_count = getattr(self, '_playback_packet_count', 0)
                    force_log(f"PLAY END: t={self.playhead_pos:.3f} packets_sent={pkt_count} events_total={len(prepared_packets)}")
                except Exception:
                    pass
        
        threading.Thread(target=playback_thread, daemon=True).start()
    
    def _play_audio(self):
        """Play audio file using best available method."""
        if not self.audio_file:
            return
        
        try:
            # Use OutputStream for controlled start/stop to avoid crashes on stop
            import soundfile as sf
            import sounddevice as sd
            import numpy as _np
            data, samplerate = sf.read(self.audio_file, always_2d=True)
            # Normalize dtype to float32
            try:
                if data.dtype != _np.float32:
                    data = data.astype(_np.float32, copy=False)
            except Exception:
                pass
            # Start from current playhead position
            start_sample = int(self.playhead_pos * samplerate)
            if start_sample >= len(data):
                return
            buf = data[start_sample:]
            channels = buf.shape[1] if buf.ndim > 1 else 1
            # Stop any previous main audio stream
            try:
                if getattr(self, '_main_audio_stream', None):
                    try:
                        debug_log("MAIN AUDIO: pre-stop existing stream")
                    except Exception:
                        pass
                    self._main_audio_stream.stop(); self._main_audio_stream.close()
            except Exception:
                pass
            idx = 0
            total = buf.shape[0]
            # Track true audio playback position for accurate capture timestamps
            self._audio_playback_sample_idx = start_sample
            self._audio_playback_samplerate = samplerate
            self._audio_playback_start_pos = self.playhead_pos
            def _callback(outdata, frames, time_info, status):
                nonlocal idx
                try:
                    end = min(idx + frames, total)
                    chunk = buf[idx:end]
                    if end - idx < frames:
                        pad = _np.zeros((frames - (end - idx), channels), dtype=_np.float32)
                        out = _np.vstack([chunk, pad])
                    else:
                        out = chunk
                    outdata[:,:] = out
                    idx = end
                    # Update true audio position for capture synchronization
                    self._audio_playback_sample_idx = start_sample + idx
                except Exception:
                    try:
                        outdata[:,:] = _np.zeros((frames, channels), dtype=_np.float32)
                    except Exception:
                        pass
            def _finished():
                try:
                    try:
                        debug_log("MAIN AUDIO: finished callback")
                    except Exception:
                        pass
                    # Mark finished; avoid double-closing if stop is in progress
                    try:
                        self._main_audio_finished = True
                    except Exception:
                        pass
                    if getattr(self, '_main_audio_stream', None) and not getattr(self, '_main_audio_stopping', False):
                        try:
                            self._main_audio_stream.stop(); self._main_audio_stream.close()
                        except Exception:
                            pass
                        self._main_audio_stream = None
                except Exception:
                    pass
            st = sd.OutputStream(samplerate=samplerate, channels=channels, device=getattr(self, 'audio_device', None), dtype='float32', callback=_callback, finished_callback=_finished)
            self._main_audio_stream = st
            st.start()
            try:
                debug_log(f"MAIN AUDIO: started samplerate={samplerate} channels={channels} start_sample={start_sample}")
            except Exception:
                pass
            return
        except Exception as e:
            try:
                debug_log(f"MAIN AUDIO ERROR: {e}")
            except Exception:
                pass

    def _setup_video_for_playback(self):
        """Set up video player for playback. MUST be called on main thread (Tkinter operations)."""
        if not self.video_file or not self._video_player:
            return
        
        try:
            # IMPORTANT: Preview player ALWAYS plays (it provides audio)
            # Only the HWND/window visibility is controlled by video_show_preview
            self._video_player.set_preview_enabled(True)  # Always enable for audio
            
            print(f"[Video Setup] video_show_preview={self.video_show_preview}, preview_window={self._video_preview_window is not None}")
            
            # ALWAYS create preview window if we have video - we need it for HWND even if hidden
            # The preview player provides audio, and needs HWND to avoid VLC popup
            if not self._video_preview_window or not self._video_preview_window.winfo_exists():
                print(f"[Video Setup] Creating preview window for HWND")
                self._show_video_preview()
            elif hasattr(self, '_video_preview_frame') and self._video_preview_frame:
                # Window exists - make sure it has the current player
                if self._video_preview_frame._player is not self._video_player:
                    print(f"[Video Setup] Updating preview frame player reference")
                    self._video_preview_frame.set_player(self._video_player)
            
            # Force preview window HWND setup
            if self._video_preview_window:
                try:
                    self._video_preview_window.update()  # Force window mapping - Tkinter call
                    if hasattr(self, '_video_preview_frame') and self._video_preview_frame:
                        self._video_preview_frame._update_hwnd()
                        self._video_preview_frame.enable_preview()
                        print(f"[Video Setup] Preview HWND setup complete, HWND={self._video_preview_frame._hwnd}")
                except Exception as e:
                    print(f"[Video Setup] Preview HWND setup error: {e}")
            
            # Hide preview window if user doesn't want to see it (but keep it for HWND)
            if not self.video_show_preview and self._video_preview_window:
                self._video_preview_window.withdraw()
                self._video_preview_visible = False
            
            # Show fullscreen on target monitor if enabled - do this BEFORE seeking
            # because seek() may trigger VLC to render a frame
            if self.video_fullscreen_on_play and self.video_output_monitor >= 0:
                # With dual-player setup, we can show both preview AND fullscreen
                # Show preview window only if video_show_preview is enabled
                if self.video_show_preview and self._video_preview_window and not self._video_preview_visible:
                    self._video_preview_window.deiconify()  # Tkinter call
                    self._video_preview_visible = True
                
                # Ensure persistent fullscreen window exists and activate output
                if not self._video_player.has_fullscreen_window():
                    self._video_player.create_persistent_fullscreen()
                self._video_player.activate_fullscreen_output()
            else:
                # Not fullscreen - show preview window only if video_show_preview is enabled
                if self.video_show_preview:
                    print("[Video Setup] Using preview window (fullscreen disabled)")
                    if self._video_preview_window:
                        self._video_preview_window.deiconify()  # Tkinter call
                        self._video_preview_window.lift()  # Tkinter call
                        self._video_preview_visible = True
                        # Return focus to main window so hotkeys work
                        self.root.after(50, lambda: self.root.focus_force())  # Tkinter call
            
            print(f"[Video Setup] Setup complete, ready for playback")
        except Exception as e:
            print(f"[Video Setup] ERROR: {e}")
            import traceback
            traceback.print_exc()

    def _play_video(self):
        """Start video playback. Can be called from any thread (no Tkinter operations)."""
        if not self.video_file or not self._video_player:
            return
        
        try:
            # Seek to current playhead position
            self._video_player.seek(self.playhead_pos)
            
            # Start playback (VLC is thread-safe)
            print(f"[Video Play] Starting playback from {self.playhead_pos:.2f}s")
            self._video_player.play()
            debug_log(f"VIDEO: Started playback from {self.playhead_pos:.2f}s")
        except Exception as e:
            print(f"[Video Play] ERROR: {e}")
            import traceback
            traceback.print_exc()
            debug_log(f"VIDEO ERROR: {e}")
    
    def _stop_video(self, deactivate_fullscreen=True):
        """Stop video playback.
        
        Args:
            deactivate_fullscreen: If True, stop fullscreen player output.
                                   Set to False when stopping before immediately playing again.
        """
        if not self._video_player:
            return
        
        try:
            # Stop video player (stops both preview and fullscreen players)
            self._video_player.stop()
            # Deactivate fullscreen output (keeps window but shows black)
            if deactivate_fullscreen and self.video_fullscreen_on_play and self._video_player.has_fullscreen_window():
                self._video_player.deactivate_fullscreen_output()
            debug_log("VIDEO: Stopped playback")
        except Exception as e:
            debug_log(f"VIDEO STOP ERROR: {e}")
    
    def _pause_video(self):
        """Pause video playback."""
        if not self._video_player:
            return
        
        try:
            self._video_player.pause()
            debug_log("VIDEO: Paused")
        except Exception as e:
            debug_log(f"VIDEO PAUSE ERROR: {e}")
    
    def _seek_video(self, seconds: float):
        """Seek video to position."""
        if not self._video_player:
            return
        
        try:
            self._video_player.seek(seconds)
            debug_log(f"VIDEO: Seek to {seconds:.2f}s")
        except Exception as e:
            debug_log(f"VIDEO SEEK ERROR: {e}")

    # --- SMPTE / LTC listener and decoding ---
    def _ensure_timecode_listener_running(self):
        """Start selected timecode listener (SMPTE or MTC) if enabled."""
        try:
            src = str(getattr(self, 'timecode_source', 'smpte'))
            # If per-lane timecode is active for THIS source, don't start global listener
            if getattr(self, 'smpte_markers', []):
                # Check if there are any lanes matching the current source
                lanes = getattr(self, 'smpte_markers', [])
                has_matching_lane = any(
                    lane.get('source', 'smpte') == src 
                    for lane in lanes 
                    if isinstance(lane, dict)
                )
                if has_matching_lane:
                    # Per-lane mode for this source: each lane manages its own listener
                    debug_log(f"Skipping global {src} listener - per-lane mode active")
                    return
            
            if src == 'smpte':
                if getattr(self, 'smpte_enabled', False):
                    self._ensure_smpte_listener_running()
            else:
                if getattr(self, 'mtc_input_enabled', False):
                    self._ensure_mtc_input_running()
        except Exception:
            pass

    def _stop_timecode_listener(self):
        """Stop whichever timecode listener is active."""
        try:
            src = str(getattr(self, 'timecode_source', 'smpte'))
            if src == 'smpte':
                self._stop_smpte_listener()
            else:
                self._stop_mtc_input_listener()
        except Exception:
            pass
    def _ensure_smpte_listener_running(self):
        """Start SMPTE/LTC input listener if enabled; noop if already running."""
        try:
            # If per-lane SMPTE is active, don't start global SMPTE listener
            if getattr(self, 'smpte_markers', []):
                lanes = getattr(self, 'smpte_markers', [])
                has_smpte_lane = any(
                    lane.get('source', 'smpte') == 'smpte' 
                    for lane in lanes 
                    if isinstance(lane, dict)
                )
                if has_smpte_lane:
                    debug_log("Skipping global SMPTE listener - per-lane SMPTE active")
                    return
            
            if getattr(self, '_smpte_listener_running', False):
                return
            if not getattr(self, 'smpte_enabled', False):
                return
            # Resolve input device index if specified like "[12] Device Name"
            dev_idx = None
            try:
                val = str(getattr(self, 'smpte_input_device', 'Auto'))
                if val.startswith('['):
                    end = val.find(']')
                    dev_idx = int(val[1:end])
            except Exception:
                dev_idx = None
            self._start_smpte_listener(device_index=dev_idx)
            # If auto-configure is enabled, run a quick scan once to refine settings
            try:
                auto_on_start = bool(self.settings.get('smpte_autoconfig_on_start', False))
                if auto_on_start and not getattr(self, '_smpte_autoconfig_done', False):
                    self._smpte_autoconfig_done = True
                    try:
                        self._auto_detect_smpte_async()
                    except Exception:
                        pass
            except Exception:
                pass
        except Exception:
            pass

    # --- MTC (MIDI Timecode) input ---
    def _ensure_mtc_input_running(self):
        try:
            if getattr(self, '_mtc_in_running', False):
                return
            if not getattr(self, 'mtc_input_enabled', False):
                return
            self._start_mtc_input_listener()
        except Exception:
            pass

    def _start_mtc_input_listener(self):
        """Begin listening for MIDI Timecode and update playhead from quarter-frame/SysEx."""
        try:
            self._mtc_in_running = True
            self._mtc_qf = {i: None for i in range(8)}
            self._mtc_last_qf_time = 0.0
            fps = float(self.mtc_input_frame_rate)
            try:
                if self.mtc_input_use_smpte_rate and hasattr(self, 'smpte_frame_rate') and self.smpte_frame_rate:
                    fps = float(self.smpte_frame_rate)
            except Exception:
                pass

            if HAS_WINDOWS_MIDI:
                try:
                    winmm = ctypes.windll.winmm
                    DWORD_PTR = ctypes.c_size_t
                    CALLBACK = ctypes.WINFUNCTYPE(None, ctypes.wintypes.HANDLE, ctypes.wintypes.UINT, DWORD_PTR, DWORD_PTR, DWORD_PTR)
                    MIM_DATA = 0x3C3
                    MIM_LONGDATA = 0x3C4
                    def midi_in_cb(hMidiIn, wMsg, dwInstance, dwParam1, dwParam2):
                        try:
                            if wMsg == MIM_DATA:
                                msg = dwParam1 & 0xFFFFFFFF
                                status = msg & 0xFF
                                d1 = (msg >> 8) & 0xFF
                                d2 = (msg >> 16) & 0xFF
                                # Debug: log ALL MIDI messages
                                try:
                                    debug_log(f"MIDI IN: status=0x{status:02X} d1=0x{d1:02X} d2=0x{d2:02X}")
                                except:
                                    pass
                                if status == 0xF1:
                                    ft = (d1 >> 4) & 0x07
                                    val = d1 & 0x0F
                                    self._mtc_qf[ft] = val
                                    self._mtc_last_qf_time = time.time()
                                    # Debug: log quarter frame
                                    try:
                                        debug_log(f"MTC QF: type={ft} val={val} parts={self._mtc_qf}")
                                    except:
                                        pass
                                    # When we have all parts, compute time
                                    if all(v is not None for v in self._mtc_qf.values()):
                                        fr_lo = self._mtc_qf[0] & 0x0F
                                        fr_hi = self._mtc_qf[1] & 0x01
                                        frames = (fr_hi << 4) | fr_lo
                                        sec_lo = self._mtc_qf[2] & 0x0F
                                        sec_hi = self._mtc_qf[3] & 0x03
                                        seconds = (sec_hi << 4) | sec_lo
                                        min_lo = self._mtc_qf[4] & 0x0F
                                        min_hi = self._mtc_qf[5] & 0x03
                                        minutes = (min_hi << 4) | min_lo
                                        hr_lo = self._mtc_qf[6] & 0x0F
                                        hr_hi_rate = self._mtc_qf[7] & 0x0F
                                        hours = ((hr_hi_rate & 0x01) << 4) | hr_lo
                                        # Optional: rate code in (hr_hi_rate >> 1) & 0x03
                                        tc_seconds = (hours * 3600) + (minutes * 60) + seconds + (frames / max(1.0, fps))
                                        # Format timecode for display
                                        tc_str = f"{hours:02d}:{minutes:02d}:{seconds:02d}:{frames:02d}"
                                        debug_log(f"MTC decoded: {tc_str} ({tc_seconds:.2f}s) fps={fps}")
                                        def _apply():
                                            try:
                                                self.playhead_pos = float(tc_seconds)
                                                self.mtc_in_status_var.set("Timecode (MTC): locked")
                                                if self.mtc_received_tc_var is not None:
                                                    self.mtc_received_tc_var.set(tc_str)
                                                # Update toolbar MTC indicator
                                                if hasattr(self, 'mtc_input_indicator'):
                                                    self.mtc_input_indicator.configure(
                                                        text=f"MTC: {tc_str}",
                                                        fg="#00ff00"  # Green = active
                                                    )
                                                self._update_canvas_view()
                                            except Exception:
                                                pass
                                        try:
                                            self.root.after(0, _apply)
                                        except Exception:
                                            _apply()
                            elif wMsg == MIM_LONGDATA:
                                # SysEx full-frame support (optional)
                                try:
                                    # dwParam1 is pointer to MIDIHDR; skipping full parsing for now
                                    pass
                                except Exception:
                                    pass
                        except Exception:
                            pass
                    cb = CALLBACK(midi_in_cb)
                    self._mtc_in_cb = cb
                    # Open device: Auto not supported via winmm; require explicit id like "[N] Name"
                    dev_id = None
                    try:
                        val = str(self.mtc_input_device)
                        debug_log(f"MTC input device string: '{val}'")
                        if val.startswith('['):
                            end = val.find(']')
                            dev_id = int(val[1:end])
                            debug_log(f"Parsed device ID: {dev_id}")
                    except Exception as e:
                        debug_log(f"Failed to parse device ID from '{self.mtc_input_device}': {e}")
                        dev_id = None
                    if dev_id is None:
                        msg = f"Timecode (MTC): select input device (got '{self.mtc_input_device}')"
                        self.mtc_in_status_var.set(msg)
                        self._mtc_in_running = False
                        debug_log(msg)
                        return
                    hIn = ctypes.c_void_p()
                    res_open = winmm.midiInOpen(ctypes.byref(hIn), dev_id, cb, 0, 0x00030000)
                    if res_open != 0:
                        self.mtc_in_status_var.set(f"Timecode (MTC): open failed code={res_open}")
                        self._mtc_in_running = False
                        debug_log(f"MTC input open failed: device={dev_id} code={res_open}")
                        return
                    self._mtc_in_handle = hIn
                    winmm.midiInStart(hIn)
                    self.mtc_in_status_var.set("Timecode (MTC): listening")
                    debug_log(f"MTC input started: device={dev_id} ({self.mtc_input_device})")
                except Exception as e:
                    try:
                        debug_log(f"MTC input start error: {e}")
                    except Exception:
                        pass
                    self._mtc_in_running = False
                    return
            elif HAS_MIDI_MIDO:
                try:
                    import mido
                    dev = self.mtc_input_device if self.mtc_input_device and self.mtc_input_device != 'Auto' else None
                    port = mido.open_input(dev) if dev else mido.open_input()
                    self._mtc_mido_port = port
                    self.mtc_in_status_var.set("Timecode (MTC): listening")
                    def _mido_worker():
                        try:
                            for msg in port:
                                try:
                                    if msg.type == 'quarter_frame':
                                        ft = int(getattr(msg, 'frame_type', 0)) & 0x07
                                        val = int(getattr(msg, 'value', 0)) & 0x0F
                                        self._mtc_qf[ft] = val
                                        if all(v is not None for v in self._mtc_qf.values()):
                                            fr_lo = self._mtc_qf[0] & 0x0F
                                            fr_hi = self._mtc_qf[1] & 0x01
                                            frames = (fr_hi << 4) | fr_lo
                                            sec_lo = self._mtc_qf[2] & 0x0F
                                            sec_hi = self._mtc_qf[3] & 0x03
                                            seconds = (sec_hi << 4) | sec_lo
                                            min_lo = self._mtc_qf[4] & 0x0F
                                            min_hi = self._mtc_qf[5] & 0x03
                                            minutes = (min_hi << 4) | min_lo
                                            hr_lo = self._mtc_qf[6] & 0x0F
                                            hr_hi_rate = self._mtc_qf[7] & 0x0F
                                            hours = ((hr_hi_rate & 0x01) << 4) | hr_lo
                                            tc_seconds = (hours * 3600) + (minutes * 60) + seconds + (frames / max(1.0, fps))
                                            def _apply():
                                                try:
                                                    self.playhead_pos = float(tc_seconds)
                                                    self.mtc_in_status_var.set("Timecode (MTC): locked")
                                                    self._update_canvas_view()
                                                except Exception:
                                                    pass
                                            try:
                                                self.root.after(0, _apply)
                                            except Exception:
                                                _apply()
                                except Exception:
                                    pass
                        finally:
                            try:
                                port.close()
                            except Exception:
                                pass
                    self._mtc_in_thread = threading.Thread(target=_mido_worker, daemon=True)
                    self._mtc_in_thread.start()
                except Exception as e:
                    try:
                        debug_log(f"MTC input (mido) start error: {e}")
                    except Exception:
                        pass
                    self._mtc_in_running = False
                    return
            else:
                self.mtc_in_status_var.set("Timecode (MTC): MIDI backend unavailable")
                self._mtc_in_running = False
                return
        except Exception as e:
            try:
                debug_log(f"MTC input start failed: {e}")
            except Exception:
                pass
            self._mtc_in_running = False

    def _stop_mtc_input_listener(self):
        try:
            self._mtc_in_running = False
            if HAS_WINDOWS_MIDI and getattr(self, '_mtc_in_handle', None):
                try:
                    winmm = ctypes.windll.winmm
                    winmm.midiInStop(self._mtc_in_handle)
                    winmm.midiInReset(self._mtc_in_handle)
                    winmm.midiInClose(self._mtc_in_handle)
                except Exception:
                    pass
                self._mtc_in_handle = None
            if hasattr(self, '_mtc_mido_port') and self._mtc_mido_port:
                try:
                    self._mtc_mido_port.close()
                except Exception:
                    pass
                self._mtc_mido_port = None
            self.mtc_in_status_var.set("Timecode (MTC): idle")
        except Exception:
            pass

    def _open_mtc_generator_window(self):
        """Open MTC Generator window (for testing MTC input via loopback)."""
        try:
            win = tk.Toplevel(self.root)
            win.title("MTC Generator (Test Tool)")
            win.geometry("480x340")
            try:
                win.configure(bg=getattr(self, "_c_panel_bg", "#ffffff"))
            except Exception:
                pass
            # Make window stay on top
            win.attributes('-topmost', True)
            # Don't use transient/grab so it can stay open independently
            
            frame = ttk.Frame(win, padding=12, style="Panel.TFrame")
            frame.pack(fill=tk.BOTH, expand=True)
            
            # Description
            desc_text = "This tool generates MTC output for testing. Use with a virtual MIDI loopback\n(e.g., loopMIDI) to test MTC input. For playback MTC output, see Settings → MIDI Output."
            ttk.Label(frame, text=desc_text, foreground="#666666", font=("Arial", 8), wraplength=450).grid(row=0, column=0, columnspan=2, sticky="w", pady=(0,12))
            
            # Start timecode
            ttk.Label(frame, text="Start Timecode (HH:MM:SS:FF):").grid(row=1, column=0, sticky="w", pady=(0,8))
            tc_frame = ttk.Frame(frame, style="Panel.TFrame")
            tc_frame.grid(row=1, column=1, sticky="w", pady=(0,8))
            hh_var = tk.IntVar(value=0)
            mm_var = tk.IntVar(value=0)
            ss_var = tk.IntVar(value=0)
            ff_var = tk.IntVar(value=0)
            ttk.Spinbox(tc_frame, from_=0, to=23, textvariable=hh_var, width=4).pack(side=tk.LEFT, padx=2)
            ttk.Label(tc_frame, text=":").pack(side=tk.LEFT)
            ttk.Spinbox(tc_frame, from_=0, to=59, textvariable=mm_var, width=4).pack(side=tk.LEFT, padx=2)
            ttk.Label(tc_frame, text=":").pack(side=tk.LEFT)
            ttk.Spinbox(tc_frame, from_=0, to=59, textvariable=ss_var, width=4).pack(side=tk.LEFT, padx=2)
            ttk.Label(tc_frame, text=":").pack(side=tk.LEFT)
            ttk.Spinbox(tc_frame, from_=0, to=29, textvariable=ff_var, width=4).pack(side=tk.LEFT, padx=2)
            
            # Frame rate
            ttk.Label(frame, text="Frame Rate:").grid(row=2, column=0, sticky="w", pady=(0,8))
            fps_var = tk.StringVar(value="30")
            ttk.Combobox(frame, textvariable=fps_var, values=["24","25","29.97","30"], state="readonly", width=10).grid(row=2, column=1, sticky="w", pady=(0,8))
            
            # Output device
            ttk.Label(frame, text="MIDI Output Device:").grid(row=3, column=0, sticky="w", pady=(0,8))
            out_devices = []
            if HAS_WINDOWS_MIDI:
                try:
                    out_devices = self._get_windows_midi_devices()
                except Exception:
                    out_devices = []
            elif HAS_MIDI_MIDO:
                try:
                    out_devices = self._get_mido_midi_devices()
                except Exception:
                    out_devices = []
            # Load saved device or default to first
            saved_gen_device = self.settings.get("mtc_generator_device", out_devices[0] if out_devices else "No device")
            if saved_gen_device not in out_devices and out_devices:
                saved_gen_device = out_devices[0]
            out_dev_var = tk.StringVar(value=saved_gen_device)
            out_dev_combo = ttk.Combobox(frame, textvariable=out_dev_var, values=out_devices, state="readonly", width=40)
            out_dev_combo.grid(row=3, column=1, sticky="w", pady=(0,8))
            
            # Save device selection when changed
            def _on_device_change(*args):
                try:
                    self.settings["mtc_generator_device"] = str(out_dev_var.get())
                    self._save_settings()
                except Exception:
                    pass
            out_dev_var.trace_add('write', _on_device_change)
            
            # Status
            status_var = tk.StringVar(value="Idle")
            ttk.Label(frame, textvariable=status_var, foreground="gray").grid(row=4, column=0, columnspan=2, sticky="w", pady=(8,0))
            
            # Current timecode display
            current_tc_var = tk.StringVar(value="00:00:00:00")
            ttk.Label(frame, textvariable=current_tc_var, font=("Courier", 16, "bold")).grid(row=5, column=0, columnspan=2, pady=(12,12))
            
            # Play/Stop controls
            btn_frame = ttk.Frame(frame, style="Panel.TFrame")
            btn_frame.grid(row=6, column=0, columnspan=2, pady=(8,0))
            
            gen_running = {"flag": False, "thread": None, "handle": None}
            
            def _start_gen():
                try:
                    if gen_running["flag"]:
                        return
                    gen_running["flag"] = True
                    status_var.set("Sending MTC...")
                    
                    fps = 29.97 if fps_var.get() == "29.97" else float(fps_var.get())
                    fps_code = self._get_mtc_rate_code(fps)
                    device = str(out_dev_var.get())
                    
                    # Open device handle
                    if HAS_WINDOWS_MIDI:
                        try:
                            dev_id = self._parse_midi_device_id(device)
                            if dev_id is not None:
                                winmm = ctypes.windll.winmm
                                handle = ctypes.wintypes.HANDLE()
                                res = winmm.midiOutOpen(ctypes.byref(handle), dev_id, 0, 0, 0)
                                if res == 0:
                                    gen_running["handle"] = handle
                        except Exception as e:
                            status_var.set(f"Device open failed: {e}")
                            gen_running["flag"] = False
                            return
                    
                    def _sender():
                        try:
                            interval = 1.0 / max(0.1, (fps * 4.0))
                            qf_index = 0
                            start_hh = int(hh_var.get())
                            start_mm = int(mm_var.get())
                            start_ss = int(ss_var.get())
                            start_ff = int(ff_var.get())
                            frame_count = int((start_hh * 3600 + start_mm * 60 + start_ss) * fps + start_ff)
                            
                            while gen_running["flag"]:
                                # Calculate current timecode from frame count
                                frames = int(frame_count % int(round(fps)))
                                seconds_total = int(frame_count // int(round(fps)))
                                seconds = seconds_total % 60
                                minutes_total = seconds_total // 60
                                minutes = minutes_total % 60
                                hours = (minutes_total // 60) % 24
                                
                                # Update display
                                try:
                                    current_tc_var.set(f"{hours:02}:{minutes:02}:{seconds:02}:{frames:02}")
                                except Exception:
                                    pass
                                
                                # Send quarter-frame
                                ft = qf_index & 0x07
                                if ft == 0:
                                    val = frames & 0x0F
                                elif ft == 1:
                                    val = (frames >> 4) & 0x01
                                elif ft == 2:
                                    val = seconds & 0x0F
                                elif ft == 3:
                                    val = (seconds >> 4) & 0x03
                                elif ft == 4:
                                    val = minutes & 0x0F
                                elif ft == 5:
                                    val = (minutes >> 4) & 0x03
                                elif ft == 6:
                                    val = hours & 0x0F
                                else:
                                    val = ((fps_code & 0x03) << 1) | ((hours >> 4) & 0x01)
                                
                                # Send via appropriate backend
                                if HAS_WINDOWS_MIDI and gen_running["handle"]:
                                    try:
                                        winmm = ctypes.windll.winmm
                                        status = 0xF1
                                        data = ((ft & 0x0F) << 4) | (val & 0x0F)
                                        msg_word = status | (data << 8)
                                        winmm.midiOutShortMsg(gen_running["handle"], msg_word)
                                    except Exception:
                                        pass
                                elif HAS_MIDI_MIDO:
                                    try:
                                        import mido
                                        with mido.open_output(device) as port:
                                            port.send(mido.Message('quarter_frame', frame_type=int(ft), value=int(val)))
                                    except Exception:
                                        pass
                                
                                qf_index = (qf_index + 1) % 8
                                # Advance frame every 8 quarter-frames (2 frames worth)
                                if qf_index == 0:
                                    frame_count += 2
                                
                                time.sleep(interval)
                        except Exception as e:
                            try:
                                status_var.set(f"Error: {e}")
                            except Exception:
                                pass
                        finally:
                            if HAS_WINDOWS_MIDI and gen_running["handle"]:
                                try:
                                    winmm = ctypes.windll.winmm
                                    winmm.midiOutClose(gen_running["handle"])
                                except Exception:
                                    pass
                                gen_running["handle"] = None
                    
                    gen_running["thread"] = threading.Thread(target=_sender, daemon=True)
                    gen_running["thread"].start()
                except Exception as e:
                    status_var.set(f"Start failed: {e}")
                    gen_running["flag"] = False
            
            def _stop_gen():
                try:
                    gen_running["flag"] = False
                    if gen_running["thread"]:
                        gen_running["thread"].join(timeout=0.5)
                        gen_running["thread"] = None
                    status_var.set("Stopped")
                    current_tc_var.set("00:00:00:00")
                except Exception:
                    pass
            
            def _on_close():
                try:
                    _stop_gen()
                except Exception:
                    pass
                try:
                    win.destroy()
                except Exception:
                    pass
            
            win.protocol("WM_DELETE_WINDOW", _on_close)
            
            ttk.Button(btn_frame, text="Play", command=_start_gen).pack(side=tk.LEFT, padx=4)
            ttk.Button(btn_frame, text="Stop", command=_stop_gen).pack(side=tk.LEFT, padx=4)
            ttk.Button(btn_frame, text="Close", command=_on_close).pack(side=tk.LEFT, padx=4)
            
        except Exception as e:
            try:
                messagebox.showerror("MTC Generator", f"Failed to open window: {e}")
            except Exception:
                pass

    # Per-lane timecode listener management
    def _trigger_markers_for_timecode(self, old_pos, new_pos):
        """Trigger markers when playhead moves due to timecode (not normal playback)."""
        try:
            # Only trigger if moving forward
            if new_pos <= old_pos:
                return
            
            # Initialize last sent tracking if needed
            if not hasattr(self, 'last_sent_midi'):
                self.last_sent_midi = {}
            if not hasattr(self, 'last_sent_osc'):
                self.last_sent_osc = {}
            if not hasattr(self, 'last_sent_tts'):
                self.last_sent_tts = {}
            
            # Check MIDI markers
            for marker in getattr(self, 'midi_markers', []):
                marker_time = marker.get('t', 0.0)
                # If marker is in the range we just crossed
                if old_pos < marker_time <= new_pos:
                    marker_id = id(marker)
                    # Send if not recently sent
                    if marker_id not in self.last_sent_midi or self.last_sent_midi[marker_id] < marker_time - 0.5:
                        try:
                            note = marker.get('note', 60)
                            velocity = marker.get('velocity', 100)
                            channel = marker.get('channel', 1)
                            duration = marker.get('duration', 0.1)
                            self._send_midi_note(note, velocity, channel, duration)
                            self.last_sent_midi[marker_id] = marker_time
                            debug_log(f"Triggered MIDI marker at {marker_time:.2f}s (timecode)")
                        except Exception as e:
                            debug_log(f"Failed to trigger MIDI marker: {e}")
            
            # Check OSC markers
            for marker in getattr(self, 'osc_markers', []):
                marker_time = marker.get('t', 0.0)
                if old_pos < marker_time <= new_pos:
                    marker_id = id(marker)
                    if marker_id not in self.last_sent_osc or self.last_sent_osc[marker_id] < marker_time - 0.5:
                        try:
                            ip = str(marker.get('ip', '127.0.0.1'))
                            port = int(marker.get('port', 8000))
                            address = str(marker.get('address', '/'))
                            args = marker.get('args', [])
                            self._send_osc(ip, port, address, args)
                            self.last_sent_osc[marker_id] = marker_time
                            debug_log(f"Triggered OSC marker at {marker_time:.2f}s (timecode)")
                        except Exception as e:
                            debug_log(f"Failed to trigger OSC marker: {e}")
            
            # Check TTS markers
            for marker in getattr(self, 'tts_markers', []):
                marker_time = marker.get('t', 0.0)
                if old_pos < marker_time <= new_pos:
                    marker_id = id(marker)
                    if marker_id not in self.last_sent_tts or self.last_sent_tts[marker_id] < marker_time - 0.5:
                        try:
                            text = marker.get('text', '')
                            device = marker.get('device')
                            self._play_tts_marker(marker)
                            self.last_sent_tts[marker_id] = marker_time
                            debug_log(f"Triggered TTS marker at {marker_time:.2f}s (timecode)")
                        except Exception as e:
                            debug_log(f"Failed to trigger TTS marker: {e}")
        except Exception as e:
            debug_log(f"Error in _trigger_markers_for_timecode: {e}")
    
    def _start_timecode_lane_listener(self, lane_idx):
        """Start a dedicated listener for a specific timecode lane."""
        if lane_idx < 0 or lane_idx >= len(self.smpte_markers):
            return
        
        lane = self.smpte_markers[lane_idx]
        source = lane.get("source", "smpte")
        
        # Stop any existing listener for this lane
        self._stop_timecode_lane_listener(lane_idx)
        
        if source == "smpte":
            # Start SMPTE/LTC listener for this lane
            self._start_smpte_lane_listener(lane_idx)
        elif source == "mtc":
            # Start MTC listener for this lane
            self._start_mtc_lane_listener(lane_idx)
    
    def _start_smpte_lane_listener(self, lane_idx):
        """Start SMPTE/LTC listener for a specific lane."""
        try:
            import sounddevice as sd
        except:
            return
        
        if lane_idx < 0 or lane_idx >= len(self.smpte_markers):
            return
        
        lane = self.smpte_markers[lane_idx]
        device_str = lane.get("device", "Auto")
        device_index = None
        
        if device_str != "Auto":
            try:
                device_index = int(device_str.split(":")[0])
            except:
                device_index = None
        
        # Store listener state
        listener = {
            "running": True,
            "stream": None,
            "thread": None,
            "lane_idx": lane_idx,
            "last_times": [],
            "smooth_n": 0
        }
        
        self.timecode_lane_listeners[lane_idx] = listener
        
        # Simplified SMPTE listener (similar to existing _start_smpte_listener but per-lane)
        # For now, just log that we're starting it - full implementation would mirror main listener
        try:
            debug_log(f"Starting SMPTE listener for lane {lane_idx}: device={device_str}")
        except:
            pass
    
    def _start_mtc_lane_listener(self, lane_idx):
        """Start MTC listener for a specific lane."""
        if lane_idx < 0 or lane_idx >= len(self.smpte_markers):
            return
        
        lane = self.smpte_markers[lane_idx]
        device_str = lane.get("device", "Auto")
        frame_rate = float(lane.get("frame_rate", 30.0))
        is_master = lane.get("is_master", False)
        
        # Stop any existing listener for this lane first
        try:
            self._stop_timecode_lane_listener(lane_idx)
        except:
            pass
        
        # Store listener state
        listener = {
            "running": True,
            "handle": None,
            "mido_port": None,
            "thread": None,
            "lane_idx": lane_idx,
            "quarter_frame_parts": [0] * 8,
            "last_frame_time": 0,
            "frame_rate": frame_rate,
            "is_master": is_master
        }
        
        self.timecode_lane_listeners[lane_idx] = listener
        
        try:
            debug_log(f"Starting MTC listener for lane {lane_idx}: device={device_str}, master={is_master}")
        except:
            pass
        
        # Parse device index from device string format "[N] DeviceName"
        device_index = None
        if device_str != "Auto":
            try:
                if device_str.startswith('['):
                    end = device_str.find(']')
                    device_index = int(device_str[1:end])
                    debug_log(f"Parsed MTC lane device ID: {device_index} from '{device_str}'")
            except Exception as e:
                debug_log(f"Failed to parse device ID from '{device_str}': {e}")
        
        # Try Windows MIDI first
        if HAS_WINDOWS_MIDI:
            try:
                debug_log(f"MTC lane {lane_idx}: Attempting Windows MIDI, device_index={device_index}")
                import ctypes
                from ctypes import wintypes
                winmm = ctypes.windll.winmm
                
                # Get device count
                num_devs = winmm.midiInGetNumDevs()
                debug_log(f"MTC lane {lane_idx}: Found {num_devs} MIDI input devices")
                if device_index is None:
                    device_index = 0  # Auto = first device
                
                if device_index >= num_devs:
                    debug_log(f"MTC lane {lane_idx}: Device {device_index} >= {num_devs}, using device 0")
                    device_index = 0
                
                # MTC callback
                CALLBACK = ctypes.CFUNCTYPE(None, wintypes.HANDLE, wintypes.UINT, wintypes.LPARAM, wintypes.LPARAM, wintypes.LPARAM)
                def mtc_callback(hMidiIn, wMsg, dwInstance, dwParam1, dwParam2):
                    try:
                        if not listener["running"]:
                            return
                        if wMsg == 0x3C3:  # MIM_DATA
                            status = dwParam1 & 0xFF
                            data1 = (dwParam1 >> 8) & 0xFF
                            # Debug: log all MIDI messages for this lane
                            try:
                                debug_log(f"MTC Lane {lane_idx}: status=0x{status:02X} d1=0x{data1:02X}")
                            except:
                                pass
                            if status == 0xF1:  # Quarter frame
                                data = (dwParam1 >> 8) & 0xFF
                                frame_type = (data >> 4) & 0x07
                                value = data & 0x0F
                                
                                try:
                                    debug_log(f"MTC Lane {lane_idx} QF: type={frame_type} val={value}")
                                except:
                                    pass
                                
                                if 0 <= frame_type <= 7:
                                    listener["quarter_frame_parts"][frame_type] = value
                                    
                                    # After receiving all 8 parts, decode timecode
                                    if frame_type == 7:
                                        parts = listener["quarter_frame_parts"]
                                        frame = (parts[0] & 0x0F) | ((parts[1] & 0x01) << 4)
                                        second = (parts[2] & 0x0F) | ((parts[3] & 0x03) << 4)
                                        minute = (parts[4] & 0x0F) | ((parts[5] & 0x03) << 4)
                                        hour = (parts[6] & 0x0F) | ((parts[7] & 0x01) << 4)
                                        
                                        # Convert to seconds
                                        fps = listener["frame_rate"]
                                        tc_seconds = hour * 3600 + minute * 60 + second + (frame / fps)
                                        
                                        # Format timecode for display
                                        tc_str = f"{hour:02d}:{minute:02d}:{second:02d}:{frame:02d}"
                                        
                                        try:
                                            debug_log(f"MTC Lane {lane_idx} decoded: {tc_str} ({tc_seconds:.2f}s) master={listener['is_master']}")
                                        except:
                                            pass
                                        
                                        # Update diagnostic display (if preferences window is open)
                                        try:
                                            if self.mtc_received_tc_var is not None:
                                                self.root.after(0, lambda t=tc_str: self.mtc_received_tc_var.set(t))
                                        except:
                                            pass
                                        
                                        # Update toolbar MTC indicator
                                        try:
                                            def _update_toolbar_mtc():
                                                if hasattr(self, 'mtc_input_indicator'):
                                                    self.mtc_input_indicator.configure(
                                                        text=f"MTC: {tc_str}",
                                                        fg="#00ff00"  # Green = active
                                                    )
                                            self.root.after(0, _update_toolbar_mtc)
                                        except:
                                            pass
                                        
                                        # Update playhead if this is master lane
                                        if listener["is_master"]:
                                            try:
                                                old_pos = getattr(self, 'playhead_pos', 0.0)
                                                def _update_from_mtc():
                                                    try:
                                                        self.playhead_pos = tc_seconds
                                                        # Trigger markers that fall in the range since last update
                                                        self._trigger_markers_for_timecode(old_pos, tc_seconds)
                                                        self._update_canvas_view()
                                                    except:
                                                        pass
                                                self.root.after(0, _update_from_mtc)
                                                if self.mtc_received_tc_var is not None:
                                                    self.root.after(0, lambda t=tc_str: self.mtc_received_tc_var.set(t))
                                            except:
                                                pass
                    except Exception as e:
                        pass
                
                listener["callback"] = CALLBACK(mtc_callback)
                
                # Open MIDI input
                debug_log(f"MTC lane {lane_idx}: Opening MIDI input device {device_index}")
                h_midi_in = wintypes.HANDLE()
                result = winmm.midiInOpen(ctypes.byref(h_midi_in), device_index, 
                                         ctypes.cast(listener["callback"], ctypes.c_void_p), 0, 0x00030000)
                debug_log(f"MTC lane {lane_idx}: midiInOpen result={result}")
                if result == 0:
                    listener["handle"] = h_midi_in.value
                    winmm.midiInStart(h_midi_in)
                    debug_log(f"MTC lane {lane_idx} listener started (winmm device {device_index})")
                    return
                elif result == 7:
                    debug_log(f"MTC lane {lane_idx}: Device {device_index} is already in use by another application. Edit lane and select a different device.")
                else:
                    debug_log(f"MTC lane {lane_idx}: midiInOpen failed with code {result}")
            except Exception as e:
                debug_log(f"Failed to start MTC lane listener (winmm): {e}")
        
        # Fallback to mido
        if HAS_MIDI_MIDO:
            try:
                import mido
                port_name = device_str if device_str != "Auto" else None
                if port_name and ":" in port_name:
                    port_name = port_name.split(":", 1)[1].strip()
                
                port = mido.open_input(port_name) if port_name else mido.open_input()
                listener["mido_port"] = port
                
                def mido_thread():
                    try:
                        for msg in port:
                            if not listener["running"]:
                                break
                            if msg.type == 'quarter_frame':
                                frame_type = msg.frame_type
                                value = msg.frame_value
                                
                                if 0 <= frame_type <= 7:
                                    listener["quarter_frame_parts"][frame_type] = value
                                    
                                    if frame_type == 7:
                                        parts = listener["quarter_frame_parts"]
                                        frame = (parts[0] & 0x0F) | ((parts[1] & 0x01) << 4)
                                        second = (parts[2] & 0x0F) | ((parts[3] & 0x03) << 4)
                                        minute = (parts[4] & 0x0F) | ((parts[5] & 0x03) << 4)
                                        hour = (parts[6] & 0x0F) | ((parts[7] & 0x01) << 4)
                                        
                                        fps = listener["frame_rate"]
                                        tc_seconds = hour * 3600 + minute * 60 + second + (frame / fps)
                                        
                                        # Format timecode for display
                                        tc_str = f"{hour:02d}:{minute:02d}:{second:02d}:{frame:02d}"
                                        
                                        # Update toolbar MTC indicator
                                        try:
                                            def _update_mtc_toolbar():
                                                if hasattr(self, 'mtc_input_indicator'):
                                                    self.mtc_input_indicator.configure(
                                                        text=f"MTC: {tc_str}",
                                                        fg="#00ff00"  # Green = active
                                                    )
                                            self.root.after(0, _update_mtc_toolbar)
                                        except:
                                            pass
                                        
                                        if listener["is_master"]:
                                            try:
                                                self.root.after(0, lambda s=tc_seconds: setattr(self, 'playhead_pos', s))
                                                if self.mtc_received_tc_var is not None:
                                                    self.root.after(0, lambda t=tc_str: self.mtc_received_tc_var.set(t))
                                                self.root.after(0, self._update_canvas_view)
                                            except:
                                                pass
                    except Exception:
                        pass
                
                listener["thread"] = threading.Thread(target=mido_thread, daemon=True)
                listener["thread"].start()
                debug_log(f"MTC lane {lane_idx} listener started (mido)")
            except Exception as e:
                debug_log(f"Failed to start MTC lane listener (mido): {e}")
    
    def _stop_timecode_lane_listener(self, lane_idx):
        """Stop the listener for a specific lane."""
        if lane_idx not in self.timecode_lane_listeners:
            return
        
        listener = self.timecode_lane_listeners[lane_idx]
        listener["running"] = False
        
        # Stop SMPTE stream if present
        if listener.get("stream"):
            try:
                listener["stream"].stop()
                listener["stream"].close()
            except:
                pass
        
        # Stop MTC handle if present
        if listener.get("handle"):
            try:
                winmm = ctypes.windll.winmm
                winmm.midiInStop(listener["handle"])
                winmm.midiInReset(listener["handle"])
                winmm.midiInClose(listener["handle"])
            except:
                pass
        
        # Stop mido port if present
        if listener.get("mido_port"):
            try:
                listener["mido_port"].close()
            except:
                pass
        
        # Wait for thread to finish
        if listener.get("thread"):
            try:
                listener["thread"].join(timeout=0.5)
            except:
                pass
        
        del self.timecode_lane_listeners[lane_idx]
    
    def _stop_all_timecode_lane_listeners(self):
        """Stop all per-lane listeners."""
        lane_indices = list(self.timecode_lane_listeners.keys())
        for idx in lane_indices:
            self._stop_timecode_lane_listener(idx)

    def _start_smpte_listener(self, device_index=None):
        """Begin audio capture from selected device and decode LTC into playhead updates."""
        try:
            import sounddevice as sd
        except Exception:
            self._show_status("SMPTE: sounddevice not available")
            return
        # Prepare decoder holder; will initialize after stream starts using actual samplerate
        decoder = None
        decoder_type = None

        self._smpte_listener_running = True
        # Simple jitter smoothing: keep last N decoded times
        try:
            self._smpte_last_times = []
            # Honor configured smoothing value (fallback to 0 - no smoothing by default)
            n = 0
            try:
                n = int(self.settings.get("smpte_smoothing", 0))
            except Exception:
                n = 0
            self._smpte_smooth_n = max(0, min(30, n))
        except Exception:
            pass

        # UI updates are driven by the SMPTE worker via root.after; no extra periodic tick needed
        self._smpte_stream = None
        # Track decoded frames count for debugging/timecode display expectations
        try:
            self._smpte_frames_count = 0
        except Exception:
            pass

        def _audio_callback(indata, frames, time_info, status):
            try:
                if status:
                    pass
                # Mono mix
                import numpy as np
                # Apply channel selection (mono/left/right)
                sig = indata
                if sig.ndim > 1:
                    try:
                        mode = str(getattr(self, 'smpte_decode_channel_var', None).get()) if hasattr(self, 'smpte_decode_channel_var') else str(self.settings.get('smpte_decode_channel','stereo'))
                    except Exception:
                        mode = str(self.settings.get('smpte_decode_channel','stereo'))
                    if mode == 'left':
                        sig = sig[:,0]
                    elif mode == 'right' and sig.shape[1] > 1:
                        sig = sig[:,1]
                    else:
                        # stereo: average both channels
                        sig = np.mean(sig, axis=1)
                # Compute RMS level in dBFS for indicator
                try:
                    # Normalize to float32 for level calc
                    sig_f32 = sig.astype(np.float32)
                    if sig.dtype in (np.int8, np.int16, np.int32):
                        maxv = 127.0 if sig.dtype == np.int8 else (32767.0 if sig.dtype == np.int16 else 2147483647.0)
                        sig_f32 = sig_f32 / maxv
                    # Compute level on normalized, pre-processed signal to reflect gain accurately
                    rms = float(np.sqrt(np.mean(sig_f32**2)))
                    peak = float(np.max(np.abs(sig_f32))) if len(sig_f32) else 0.0
                    db = -120.0 if rms <= 1e-9 else 20.0 * float(np.log10(rms))
                    db_peak = -120.0 if peak <= 1e-9 else 20.0 * float(np.log10(peak))
                except Exception:
                    db = None
                    db_peak = None
                # Update input level label and color even if timecode isn't decoded
                try:
                    if db is not None and hasattr(self, 'smpte_level_var') and self.smpte_level_var:
                        lvl_txt = f"Level: {db:.1f} dB" if db is not None else "Level: -- dB"
                        if db_peak is not None:
                            lvl_txt += f" (peak {db_peak:.1f} dB)"
                        self.smpte_level_var.set(lvl_txt)
                        if hasattr(self, 'smpte_level_label') and self.smpte_level_label:
                            color = "red"
                            if db > -40:
                                color = "yellow"
                            if db > -20:
                                color = "green"
                            if db > -3:
                                color = "orange"
                            def _set_level_color(c=color):
                                try:
                                    if getattr(self, 'smpte_level_label', None) and self.smpte_level_label.winfo_exists():
                                        self.smpte_level_label.configure(foreground=c)
                                except Exception:
                                    pass
                            try:
                                # UI thread-safe update
                                self.root.after(0, _set_level_color)
                            except Exception:
                                _set_level_color()
                except Exception:
                    pass
                # Prepare decoder input: optional preprocess after level calc
                try:
                    do_pp = bool(getattr(self, 'smpte_preprocess_var', None).get()) if hasattr(self, 'smpte_preprocess_var') else bool(self.settings.get('smpte_preprocess', True))
                except Exception:
                    do_pp = bool(self.settings.get('smpte_preprocess', True))
                sig_proc = sig_f32
                if do_pp:
                    try:
                        sr_loc = float(getattr(self, 'smpte_sample_rate', self.settings.get('smpte_sample_rate', 48000)))
                        cutoff = 100.0
                        rc = 1.0 / (2.0 * 3.14159265 * cutoff)
                        dt = 1.0 / max(1.0, sr_loc)
                        a = rc / (rc + dt)
                        y_prev = 0.0
                        x_prev = 0.0
                        for i in range(len(sig_proc)):
                            x = sig_proc[i]
                            y_prev = a * (y_prev + x - x_prev)
                            sig_proc[i] = y_prev
                            x_prev = x
                        sig_proc = np.clip(sig_proc, -0.9, 0.9)
                    except Exception:
                        sig_proc = sig_f32
                # Enqueue audio for decoder worker (avoid heavy work in callback)
                try:
                    if not hasattr(self, '_smpte_buf'):
                        from collections import deque
                        self._smpte_buf = deque(maxlen=64)
                    # Store processed mono float32 chunk
                    self._smpte_buf.append(sig_proc.copy())
                    # Track queue depth for diagnostics
                    self._smpte_q_depth = len(self._smpte_buf)
                except Exception:
                    pass
            except Exception:
                pass

        try:
            sr = int(getattr(self, 'smpte_sample_rate', self.settings.get('smpte_sample_rate', 48000)))
            bd = str(getattr(self, 'smpte_bit_depth', self.settings.get('smpte_bit_depth', '16-bit')))
            # Map bit depth to sounddevice dtype; 24-bit uses int32 backend, fallback to float32 if open fails
            preferred_dtype = 'int16'
            try:
                if bd == '8-bit':
                    preferred_dtype = 'int8'
                elif bd == '16-bit':
                    preferred_dtype = 'int16'
                elif bd == '24-bit':
                    preferred_dtype = 'int32'
            except Exception:
                preferred_dtype = 'int16'
            # Decide channels: 2 for stereo/left/right, but retry with 1 if device rejects 2
            try:
                decode_mode = str(getattr(self, 'smpte_decode_channel_var', None).get()) if hasattr(self, 'smpte_decode_channel_var') else str(self.settings.get('smpte_decode_channel','stereo'))
            except Exception:
                decode_mode = str(self.settings.get('smpte_decode_channel','stereo'))
            desired_channels = 2
            # Attempt open with preferred dtype and desired channels; fallback strategies if it fails
            last_err = None
            for ch_count in (desired_channels, 1):
                for dtype in (preferred_dtype, 'float32'):
                    try:
                        self._smpte_stream = sd.InputStream(
                            device=device_index if device_index is not None else None,
                            channels=ch_count,
                            samplerate=sr,
                            dtype=dtype,
                            callback=_audio_callback
                        )
                        self._smpte_stream.start()
                        last_err = None
                        break
                    except Exception as e:
                        last_err = e
                        self._smpte_stream = None
                if self._smpte_stream:
                        break
            if self._smpte_stream is None and last_err is not None:
                # If invalid device, retry once with default device (None)
                try:
                    msg = str(last_err)
                except Exception:
                    msg = ""
                debug_log(f"SMPTE: stream open failed: {last_err}")
                if ("Invalid device" in msg) or ("PaErrorCode -9996" in msg):
                    try:
                        for ch_count in (desired_channels, 1):
                            for dtype in (preferred_dtype, 'float32'):
                                try:
                                    self._smpte_stream = sd.InputStream(
                                        device=None,
                                        channels=ch_count,
                                        samplerate=sr,
                                        dtype=dtype,
                                        callback=_audio_callback
                                    )
                                    self._smpte_stream.start()
                                    last_err = None
                                    break
                                except Exception as e2:
                                    last_err = e2
                                    self._smpte_stream = None
                            if self._smpte_stream:
                                break
                    except Exception:
                        pass
                if self._smpte_stream is None:
                    raise last_err
            # Initialize decoder now with the actual stream samplerate if available
            try:
                actual_sr = None
                try:
                    actual_sr = int(getattr(self._smpte_stream, 'samplerate', sr))
                except Exception:
                    actual_sr = int(sr)
                # Use smart decoder (attempts frame decoding with fallback)
                helper_proc = None
                helper_stdin = None
                helper_stdout = None
                debug_log(f"SMPTE: initializing decoder with sr={actual_sr}")
                decoder = None
                decoder_type = None
                fps_setting = getattr(self, 'smpte_frame_rate', self.settings.get('smpte_frame_rate', 30.0))
                try:
                    fps_value = float(str(fps_setting).replace('DF', '').strip())
                    if fps_value <= 0:
                        fps_value = 30.0
                except Exception:
                    fps_value = 30.0
                # Ensure decoder tunable defaults are present in settings
                try:
                    if 'smpte_alignment_scan_pct' not in self.settings:
                        self.settings['smpte_alignment_scan_pct'] = 0.15
                    if 'smpte_min_frame_conf_accept' not in self.settings:
                        self.settings['smpte_min_frame_conf_accept'] = 0.30
                    if 'smpte_min_env_lock_conf' not in self.settings:
                        self.settings['smpte_min_env_lock_conf'] = 0.5
                    if 'smpte_threshold_mode' not in self.settings:
                        self.settings['smpte_threshold_mode'] = 'median'
                    # Persist defaults immediately
                    if hasattr(self, '_save_settings'):
                        self._save_settings()
                except Exception:
                    pass
                strict_mode = bool(getattr(self, 'smpte_strict', self.settings.get('smpte_strict', True)))
                if strict_mode:
                    try:
                        from . import ltc_decoder_smart as _ct_ltc_smart
                        carrier_freq = int(self.settings.get("smpte_carrier_freq", 2400))
                        bit_rate = int(self.settings.get("smpte_bitrate", 2400))
                        debug_log(f"SMPTE: strict mode enabled; using smart decoder (no fallback)")
                        # Decoder tunables from settings
                        min_conf = float(self.settings.get('smpte_min_frame_conf_accept', 0.35))
                        min_env = float(self.settings.get('smpte_min_env_lock_conf', 0.5))
                        align_pct = float(self.settings.get('smpte_alignment_scan_pct', 0.10))
                        thresh_mode = str(self.settings.get('smpte_threshold_mode', 'median'))
                        decoder = _ct_ltc_smart.SmartLTCDecoder(
                            sample_rate=actual_sr,
                            carrier_freq=carrier_freq,
                            bit_rate=bit_rate,
                            fps=fps_value,
                            strict=True,
                            min_frame_conf_accept=min_conf,
                            min_env_lock_conf=min_env,
                            alignment_scan_pct=align_pct,
                            threshold_mode=thresh_mode,
                        )
                        decoder_type = 'ltc-smart-strict'
                        debug_log(f"SMPTE: smart decoder created (carrier={carrier_freq}Hz, bitrate={bit_rate}bps, fps={fps_value}, strict=True)")
                    except Exception as e_strict:
                        debug_log(f"SMPTE: strict smart decoder failed: {e_strict}")
                    if decoder is None:
                        try:
                            from . import ltc_decoder_python as _ct_ltc_python
                            debug_log(f"SMPTE: strict fallback to python decoder")
                            fps_int = max(1, int(round(fps_value)))
                            decoder = _ct_ltc_python.Decoder(sample_rate=actual_sr, fps=fps_int)
                            decoder_type = 'ltc-python'
                            debug_log(f"SMPTE: python decoder created (fps={fps_int})")
                        except Exception as e_py:
                            debug_log(f"SMPTE: python decoder failed: {e_py}")
                else:
                    try:
                        from . import ltc_decoder_smart as _ct_ltc_smart
                        debug_log(f"SMPTE: using smart decoder (frame decode with fallback)")
                        carrier_freq = int(self.settings.get("smpte_carrier_freq", 2400))
                        bit_rate = int(self.settings.get("smpte_bitrate", 2400))
                        # Decoder tunables from settings
                        min_conf = float(self.settings.get('smpte_min_frame_conf_accept', 0.35))
                        min_env = float(self.settings.get('smpte_min_env_lock_conf', 0.5))
                        align_pct = float(self.settings.get('smpte_alignment_scan_pct', 0.10))
                        thresh_mode = str(self.settings.get('smpte_threshold_mode', 'median'))
                        decoder = _ct_ltc_smart.SmartLTCDecoder(
                            sample_rate=actual_sr,
                            carrier_freq=carrier_freq,
                            bit_rate=bit_rate,
                            fps=fps_value,
                            strict=False,
                            min_frame_conf_accept=min_conf,
                            min_env_lock_conf=min_env,
                            alignment_scan_pct=align_pct,
                            threshold_mode=thresh_mode,
                        )
                        decoder_type = 'ltc-smart'
                        debug_log(f"SMPTE: smart decoder created (carrier={carrier_freq}Hz, bitrate={bit_rate}bps, fps={fps_value})")
                    except Exception as e1:
                        debug_log(f"SMPTE: smart decoder failed: {e1}")

                # If not strict and smart failed, fallback to Python DSP
                if decoder is None and not strict_mode:
                    try:
                        from . import ltc_decoder_python as _ct_ltc_python
                        debug_log(f"SMPTE: falling back to python decoder")
                        fps_int = max(1, int(round(fps_value)))
                        decoder = _ct_ltc_python.Decoder(sample_rate=actual_sr, fps=fps_int)
                        decoder_type = 'ltc-python'
                        debug_log(f"SMPTE: python decoder created (fps={fps_int})")
                    except Exception as e_py:
                        debug_log(f"SMPTE: python decoder failed: {e_py}")
                
                # In strict mode, do NOT fallback to hybrid (time-based)
                if decoder is None and not bool(self.settings.get('smpte_strict', True)):
                    try:
                        from . import ltc_decoder_hybrid as _ct_ltc_hybrid
                        debug_log(f"SMPTE: falling back to hybrid decoder")
                        decoder = _ct_ltc_hybrid.HybridLTCDecoder(sample_rate=actual_sr)
                        decoder_type = 'ltc-hybrid'
                        debug_log(f"SMPTE: hybrid decoder created")
                    except Exception as e2:
                        debug_log(f"SMPTE: fallback decoder also failed: {e2}")
                
                # Store helper handles (empty for now)
                self._smpte_helper = helper_proc
                self._smpte_helper_in = helper_stdin
                self._smpte_helper_out = helper_stdout
            except Exception as e:
                debug_log(f"SMPTE: decoder initialization exception: {e}")
                import traceback
                debug_log(f"SMPTE: decoder init traceback:\n{traceback.format_exc()}")
                decoder = None
            # Start or restart decoder worker thread
            try:
                if hasattr(self, '_smpte_worker') and self._smpte_worker and self._smpte_worker.is_alive():
                    pass
                else:
                    def _worker():
                        import numpy as np
                        import time as _t
                        while getattr(self, '_smpte_listener_running', False):
                            try:
                                if not hasattr(self, '_smpte_buf') or len(self._smpte_buf) == 0:
                                    time.sleep(0.01)
                                    continue
                                # Concatenate small chunks to reasonable size before decode
                                chunks = []
                                total_len = 0
                                while len(self._smpte_buf) and len(chunks) < 4:
                                    blk = self._smpte_buf.popleft()
                                    if blk is None or len(blk) == 0:
                                        continue
                                    chunks.append(blk)
                                    total_len += len(blk)
                                sig_block = np.concatenate(chunks) if chunks else None
                                # Require minimum samples (~half-frame at 48k/2400bps is ~800 samples)
                                if sig_block is None or total_len < 800:
                                    # Skip decode on undersized or empty blocks to avoid false low-confidence spam
                                    _t.sleep(0.005)
                                    continue
                                tc = None
                                # Diagnostics: measure signal level each block
                                try:
                                    _sig_rms = float(np.sqrt(np.mean(sig_block.astype(np.float32) ** 2))) if len(sig_block) else 0.0
                                except Exception:
                                    _sig_rms = 0.0
                                # Route to helper if active
                                if getattr(self, '_smpte_helper', None) and self._smpte_helper_in and self._smpte_helper_out:
                                    try:
                                        t0 = _t.time()
                                        payload = sig_block.astype(np.float32).tobytes()
                                        b64 = base64.b64encode(payload).decode('ascii')
                                        self._smpte_helper_in.write((b64 + "\n").encode('ascii'))
                                        self._smpte_helper_in.flush()
                                        # Read one line response
                                        line = self._smpte_helper_out.readline()
                                        t1 = _t.time()
                                        if line:
                                            txt = line.decode('ascii', errors='ignore').strip()
                                            if txt.startswith('TC '):
                                                try:
                                                    _, tc_str_raw, conf_str = txt.split()
                                                    hh, mm, ss, ff = [int(x) for x in tc_str_raw.split(':')]
                                                    conf = float(conf_str)
                                                    class _TCObj:
                                                        def __init__(self):
                                                            self.hh=hh; self.mm=mm; self.ss=ss; self.ff=ff; self.confidence=conf
                                                    tc = _TCObj()
                                                    # Log helper timing snapshot
                                                    try:
                                                        with open(os.path.join(os.getcwd(), 'app_output.txt'), 'a', encoding='ascii', errors='replace', newline='\r\n') as f:
                                                            f.write(f"helper: rx {tc_str_raw} conf={conf:.2f} dt={(t1-t0)*1000:.1f}ms q={getattr(self,'_smpte_q_depth',0)}\r\n")
                                                    except Exception:
                                                        pass
                                                except Exception:
                                                    tc = None
                                            else:
                                                # Log non-TC helper line
                                                try:
                                                    with open(os.path.join(os.getcwd(), 'app_output.txt'), 'a', encoding='ascii', errors='replace', newline='\r\n') as f:
                                                        f.write(f"helper: {txt}\r\n")
                                                except Exception:
                                                    pass
                                    except Exception:
                                        tc = None
                                else:
                                    # Decode locally
                                    try:
                                        if decoder is not None:
                                            if hasattr(decoder, 'process'):
                                                tc = decoder.process(sig_block)
                                            elif hasattr(decoder, 'decode'):
                                                tc = decoder.decode(sig_block)
                                    except Exception:
                                        tc = None
                                # In strict mode, ignore non-decoded frames
                                if not tc:
                                    # Periodic log when no frame decoded
                                    try:
                                        now_s = _t.time()
                                        if not hasattr(self, '_smpte_no_frame_last') or (now_s - getattr(self, '_smpte_no_frame_last', 0)) > 1.0:
                                            self._smpte_no_frame_last = now_s
                                            with open(os.path.join(os.getcwd(), 'app_output.txt'), 'a', encoding='ascii', errors='replace', newline='\r\n') as f:
                                                f.write(f"SMPTE NO FRAME: RMS={_sig_rms:.4f} Backend={decoder_type} Q={getattr(self,'_smpte_q_depth',0)}\r\n")
                                                # Strict diagnostics: hint if carrier likely present
                                                try:
                                                    env_hint = 'carrier maybe present' if _sig_rms > 0.05 else 'no carrier detected'
                                                    f.write(f"SMPTE STRICT DIAG: {env_hint}\r\n")
                                                except Exception:
                                                    pass
                                    except Exception:
                                        pass
                                    # Also update confidence display to 0
                                    try:
                                        self._smpte_last_conf_txt = "0.00"
                                        self.smpte_conf_var.set("0 %")
                                    except Exception:
                                        pass
                                    continue
                                # Extract tc
                                fps = float(getattr(self, 'smpte_frame_rate', 30.0) or 30.0)
                                try:
                                    hh = int(getattr(tc, 'hh', getattr(tc, 'hours', 0)))
                                    mm = int(getattr(tc, 'mm', getattr(tc, 'minutes', 0)))
                                    ss = int(getattr(tc, 'ss', getattr(tc, 'seconds', 0)))
                                    ff = int(getattr(tc, 'ff', getattr(tc, 'frames', 0)))
                                    conf = float(getattr(tc, 'confidence', 1.0))
                                except Exception:
                                    hh, mm, ss, ff, conf = 0, 0, 0, 0, 1.0
                                # Require decent confidence in strict mode
                                if bool(self.settings.get('smpte_strict', True)) and conf < 0.5:
                                    # Log low-confidence decode and skip
                                    try:
                                        with open(os.path.join(os.getcwd(), 'app_output.txt'), 'a', encoding='ascii', errors='replace', newline='\r\n') as f:
                                            f.write(f"SMPTE LOW CONF: {tc_str} conf={conf:.2f} RMS={_sig_rms:.4f} Backend={decoder_type}\r\n")
                                    except Exception:
                                        pass
                                    try:
                                        self._smpte_last_conf_txt = f"{conf:.2f}"
                                        self.smpte_conf_var.set(f"{int(conf*100)} %")
                                    except Exception:
                                        pass
                                    continue
                                tc_seconds = (hh * 3600) + (mm * 60) + ss + (ff / max(1.0, fps))
                                tc_str = f"{hh:02}:{mm:02}:{ss:02}:{ff:02}"
                                try:
                                    self._smpte_frames_count += 1
                                except Exception:
                                    pass
                                # Jitter filter: suppress small oscillations unless confidence is very high
                                try:
                                    last_ff_shown = int(getattr(self, '_smpte_last_ff_shown', -1))
                                    last_hh = int(getattr(self, '_smpte_last_hh_shown', -1))
                                    last_mm = int(getattr(self, '_smpte_last_mm_shown', -1))
                                except Exception:
                                    last_ff_shown = -1
                                    last_hh = -1
                                    last_mm = -1
                                allow_update = True
                                try:
                                    if last_ff_shown >= 0:
                                        ff_diff = ff - last_ff_shown
                                        if ff_diff < 0:
                                            ff_diff += int(max(1, int(round(fps))))
                                        # If jump exceeds 1 frame and confidence is moderate, suppress the update
                                        if ff_diff > 1 and float(conf) < 0.95:
                                            allow_update = False
                                    # Sanity gate: suppress implausible hour/minute jumps unless confidence is very high
                                    if allow_update and last_hh >= 0 and last_mm >= 0:
                                        if (hh != last_hh or mm != last_mm) and float(conf) < 0.95:
                                            # Allow minute increment only when frames roll over naturally
                                            if not (mm == (last_mm + 1) % 60 or (mm == last_mm and hh == last_hh)):
                                                allow_update = False
                                except Exception:
                                    allow_update = True
                                if allow_update:
                                    try:
                                        self._smpte_last_ff_shown = int(ff)
                                        self._smpte_last_hh_shown = int(hh)
                                        self._smpte_last_mm_shown = int(mm)
                                    except Exception:
                                        pass
                                # Periodic SMPTE snapshot every ~1s
                                try:
                                    now_s = _t.time()
                                    if not hasattr(self, '_smpte_last_snap') or (now_s - getattr(self, '_smpte_last_snap', 0)) > 1.0:
                                        self._smpte_last_snap = now_s
                                        dev_text = str(getattr(self, 'smpte_input_device', self.settings.get('smpte_input_device','Auto')))
                                        sr_val = int(getattr(self, 'smpte_sample_rate', self.settings.get('smpte_sample_rate',48000)))
                                        bd_val = str(getattr(self, 'smpte_bit_depth', self.settings.get('smpte_bit_depth','16-bit')))
                                        mode = str(getattr(self, 'smpte_decode_channel_var', None).get()) if hasattr(self, 'smpte_decode_channel_var') else str(self.settings.get('smpte_decode_channel','stereo'))
                                        backend = decoder_type or 'unknown'
                                        qd = int(getattr(self, '_smpte_q_depth', 0))
                                        with open(os.path.join(os.getcwd(), 'app_output.txt'), 'a', encoding='ascii', errors='replace', newline='\r\n') as f:
                                            f.write(f"SMPTE SNAP: Dev={dev_text} SR={sr_val} Bit={bd_val} Mode={mode} Backend={backend} Q={qd} Last={tc_str} Conf={conf:.2f}\r\n")
                                except Exception:
                                    pass
                                # UI update on main thread
                                def _update():
                                    try:
                                        try:
                                            if allow_update:
                                                self._smpte_last_times.append(float(tc_seconds))
                                                if len(self._smpte_last_times) > self._smpte_smooth_n:
                                                    self._smpte_last_times.pop(0)
                                            smoothed = sum(self._smpte_last_times) / len(self._smpte_last_times) if self._smpte_last_times else float(tc_seconds)
                                        except Exception:
                                            smoothed = float(tc_seconds)
                                        threshold = float(self.settings.get('smpte_lock_threshold', 0.6))
                                        self._smpte_last_conf_txt = f"{conf:.2f}"
                                        # Update confidence score label
                                        try:
                                            conf_percent = int(conf * 100)
                                            self.smpte_conf_var.set(f"{conf_percent} %")
                                        except Exception:
                                            pass
                                        if (decoder is not None) and conf >= threshold:
                                            self.playhead_pos = float(smoothed)
                                            self.smpte_status_var.set("SMPTE: locked")
                                            self.smpte_status_label.configure(foreground="green")
                                        else:
                                            self.smpte_status_var.set("SMPTE: searching")
                                            self.smpte_status_label.configure(foreground="orange")
                                        self._update_canvas_view()
                                        self.smpte_tc_var.set(tc_str)
                                        self._smpte_last_tc_str = tc_str
                                        try:
                                            _update_smpte_diag(conf_text=f"{conf:.2f}")
                                        except Exception:
                                            pass
                                    except Exception:
                                        pass
                                try:
                                    self.root.after(0, _update)
                                except Exception:
                                    _update()
                            except Exception:
                                time.sleep(0.02)
                                continue
                    self._smpte_worker = threading.Thread(target=_worker, daemon=True)
                    self._smpte_worker.start()
            except Exception:
                pass
            self._show_status("SMPTE listener started")
            try:
                self.smpte_status_var.set("SMPTE: listening")
                try:
                    _update_smpte_diag()
                except Exception:
                    pass
            except Exception:
                pass
        except Exception as e:
            try:
                import traceback
                tb_str = traceback.format_exc()
                debug_log(f"SMPTE start failed with exception:\n{tb_str}")
                self._show_status(f"SMPTE start failed: {e}")
                # Provide hint in diagnostics label if available
                try:
                    _update_smpte_diag(conf_text='err')
                except Exception:
                    pass
            except Exception as inner_e:
                debug_log(f"SMPTE error handler itself failed: {inner_e}")

    def _stop_smpte_listener(self):
        """Stop SMPTE/LTC input listener if running."""
        try:
            # Signal worker thread to stop
            self._smpte_listener_running = False
            
            # Close stream to unblock any pending read() call
            if getattr(self, '_smpte_stream', None):
                try:
                    self._smpte_stream.stop()
                    self._smpte_stream.close()
                except Exception:
                    pass
            
            # Wait for worker thread to exit with timeout (max 2 seconds)
            try:
                worker = getattr(self, '_smpte_worker', None)
                if worker and worker.is_alive():
                    worker.join(timeout=2.0)
            except Exception:
                pass
            
            self._show_status("SMPTE listener stopped")
            try:
                self.smpte_status_var.set("SMPTE: idle")
                try:
                    _update_smpte_diag()
                except Exception:
                    pass
            except Exception:
                pass
        except Exception:
            pass

    def _auto_detect_smpte_async(self):
        """Run auto-detect in a background thread (safe to call from UI)."""
        import threading
        def worker():
            try:
                import sounddevice as sd
                import numpy as np
                try:
                    import pyltc
                except Exception:
                    try:
                        debug_log("Auto Detect: pyltc not installed; skipping SMPTE auto-detect.")
                    except Exception:
                        pass
                    return
                # Build list of input-capable device indices to scan.
                # If a specific device is selected, scan only that; if Auto, scan all inputs.
                dev_indices = []
                try:
                    sel = str(getattr(self, 'smpte_input_device', self.settings.get('smpte_input_device', 'Auto')))
                    if sel.startswith('['):
                        end = sel.find(']')
                        dev_indices = [int(sel[1:end])]
                    else:
                        # Auto: enumerate all input devices
                        for i, d in enumerate(sd.query_devices()):
                            if int(d.get('max_input_channels', 0)) > 0:
                                dev_indices.append(i)
                except Exception:
                    dev_indices = [None]
                # Use current or common sample rates
                sr_candidates = []
                try:
                    sr_cur = int(getattr(self, 'smpte_sample_rate', self.settings.get('smpte_sample_rate', 48000)))
                    sr_candidates.append(sr_cur)
                except Exception:
                    pass
                for s in [48000, 44100]:
                    if s not in sr_candidates:
                        sr_candidates.append(s)
                # Capture ~1.2s for analysis
                best = {'score': -1.0, 'sr': None, 'mode': None, 'fps': None, 'dev': None}
                for dev_idx in dev_indices:
                    for sr in sr_candidates:
                        try:
                            data = sd.rec(int(1.2 * sr), samplerate=sr, channels=2, dtype='float32', device=dev_idx)
                            sd.wait()
                        except Exception:
                            continue
                        # Evaluate three modes: left, right, stereo
                        channel_sets = {
                            'left': data[:,0],
                            'right': data[:,1] if data.shape[1] > 1 else data[:,0],
                            'stereo': np.mean(data, axis=1)
                        }
                        for mode, sig in channel_sets.items():
                            try:
                                dec = pyltc.Decoder(sample_rate=sr)
                            except Exception:
                                dec = pyltc.Decoder()
                            avg_conf = 0.0
                            conf_cnt = 0
                            frames_seen = []
                            chunk = 1024
                            for i in range(0, len(sig), chunk):
                                sl = sig[i:i+chunk]
                                try:
                                    tc = dec.process(sl)
                                except Exception:
                                    tc = None
                                if tc:
                                    try:
                                        conf = float(getattr(tc, 'confidence', 1.0))
                                        avg_conf += conf
                                        conf_cnt += 1
                                        ff = int(getattr(tc, 'ff', getattr(tc, 'frames', 0)))
                                        frames_seen.append(ff)
                                    except Exception:
                                        pass
                            score = (avg_conf / conf_cnt) if conf_cnt > 0 else 0.0
                            inferred_fps = None
                            try:
                                if len(frames_seen) > 10:
                                    diffs = []
                                    last = frames_seen[0]
                                    for f in frames_seen[1:]:
                                        d = f - last
                                        if not tc:
                                            d = (f + 30) - last
                                        diffs.append(d)
                                        last = f
                                    avg_step = float(np.mean([d for d in diffs if d >= 0])) if diffs else 0.0
                                    candidates = [23.976, 24.0, 25.0, 29.97, 30.0]
                                inferred_fps = None
                            except Exception:
                                inferred_fps = None
                            if score > best['score']:
                                best.update({'score': score, 'sr': sr, 'mode': mode, 'fps': inferred_fps, 'dev': dev_idx})
                # Apply best findings
                if best['score'] <= 0.0 or best['sr'] is None or best['mode'] is None:
                    try:
                        self.root.after(0, lambda: messagebox.showinfo('Auto Detect', 'No valid LTC detected during scan.'))
                    except Exception:
                        pass
                    return
                try:
                    self.settings['smpte_sample_rate'] = int(best['sr'])
                    self.smpte_sample_rate = int(best['sr'])
                    self.settings['smpte_decode_channel'] = str(best['mode'])
                    if hasattr(self, 'smpte_decode_channel_var'):
                        self.smpte_decode_channel_var.set(str(best['mode']))
                    # Persist detected device if available
                    try:
                        if best.get('dev') is not None:
                            # Format like "[idx] name"
                            name = None
                            try:
                                devs = sd.query_devices()
                                name = devs[best['dev']]['name'] if 0 <= best['dev'] < len(devs) else None
                            except Exception:
                                name = None
                            val = f"[{best['dev']}] {name or 'Device'}"
                            self.settings['smpte_input_device'] = val
                            self.smpte_input_device = val
                    except Exception:
                        pass
                    if best.get('fps'):
                        self.settings['smpte_frame_rate'] = str(best['fps'])
                        self.smpte_frame_rate = float(best['fps'])
                    self._save_settings()
                    # Restart listener with new config
                    try:
                        self._stop_smpte_listener()
                    except Exception:
                        pass
                    dev_idx2 = best.get('dev', None)
                    try:
                        if getattr(self, 'smpte_enabled', False) and getattr(self, 'smpte_markers', []):
                            self._start_smpte_listener(device_index=dev_idx2)
                            self.smpte_status_var.set('SMPTE: listening')
                    except Exception:
                        pass
                    try:
                        conf_txt = getattr(self, '_smpte_last_conf_txt', '--')
                        dev_text = str(getattr(self, 'smpte_input_device', self.settings.get('smpte_input_device','Auto')))
                        bd_val = str(getattr(self, 'smpte_bit_depth', self.settings.get('smpte_bit_depth','16-bit')))
                        sr_val = int(best['sr'])
                        # Reflect current decoder availability consistently
                        try:
                            import importlib
                            _has_ctypes_ltc = False
                            try:
                                from . import ltc_decoder as _ct
                                _has_ctypes_ltc = True
                            except Exception:
                                _has_ctypes_ltc = False
                            _has_pylibltc = importlib.util.find_spec('pylibltc') is not None
                            _has_pyltc = importlib.util.find_spec('pyltc') is not None
                        except Exception:
                            _has_ctypes_ltc = False
                            _has_pylibltc = False
                            _has_pyltc = False
                        _dec_txt = 'libltc OK' if _has_ctypes_ltc else ('pylibltc OK' if _has_pylibltc else ('pyltc OK' if _has_pyltc else 'decoder missing'))
                        self.root.after(0, lambda: self.smpte_diag_var.set(f'Decoder: {_dec_txt} | Device: {dev_text} | SR: {sr_val} | Bit: {bd_val} | Conf: {conf_txt}'))
                        self.root.after(0, lambda: self._show_status(f"Auto-detected: {best['mode']} @ {sr_val} Hz, fps≈{best.get('fps','?')}") )
                    except Exception:
                        pass
                except Exception:
                    try:
                        self.root.after(0, lambda: messagebox.showerror('Auto Detect', 'Auto-detect failed.'))
                    except Exception:
                        pass
            except Exception:
                pass
        threading.Thread(target=worker, daemon=True).start()

    def _begin_timecode_edit(self, event=None):
        """Replace the timecode label with an entry for inline editing."""
        try:
            # Prevent multiple editors
            if hasattr(self, "_timecode_entry") and self._timecode_entry:
                return
            # Create entry with current time text
            cur_text = self._format_time(self.playhead_pos)
            entry = tk.Entry(self.monitor_timecode_container if hasattr(self, "monitor_timecode_container") else self.monitor_frame,
                              bg="#ffffff", fg="#000000", font=("Segoe UI", 18, "bold"), justify="center")
            # Allow digits, ':' for HH:MM:SS and a single '.' for fractions
            def _validate_timecode(newval: str):
                try:
                    if newval == "":
                        return True
                    # Only digits, colon and dot
                    for ch in newval:
                        if not (ch.isdigit() or ch in ":."):
                            return False
                    # At most two colons (HH:MM:SS) and one dot
                    if newval.count(':') > 2:
                        return False
                    if newval.count('.') > 1:
                        return False
                    # Try parse: either float seconds or HH:MM:SS[.mmm]
                    try:
                        float(newval)
                    except Exception:
                        parts = newval.split(':')
                        if not (1 <= len(parts) <= 3):
                            return False
                        parts = [p.strip() for p in parts]
                        while len(parts) < 3:
                            parts.insert(0, '0')
                        h, m, s = parts
                        # h,m must be ints; s can be float
                        int(h); int(m); float(s)
                    return True
                except Exception:
                    return False
            try:
                vcmd = (self.root.register(_validate_timecode), '%P')
                entry.config(validate='key', validatecommand=vcmd)
            except Exception:
                pass
            entry.insert(0, cur_text)
            # Place entry where the label is
            try:
                # Temporarily hide the label
                self.monitor_timecode_label.pack_forget()
            except Exception:
                pass
            # Use pack for stable placement, avoid place() drift issues
            entry.pack(fill="x")
            self._timecode_entry = entry

            def _cancel(e=None):
                try:
                    # Restore label
                    if hasattr(self, "_timecode_entry") and self._timecode_entry:
                        try:
                            self._timecode_entry.pack_forget()
                        except Exception:
                            pass
                        self._timecode_entry.destroy()
                        self._timecode_entry = None
                    self.monitor_timecode_label.pack(fill="x")
                except Exception:
                    pass

            def _apply(e=None):
                try:
                    val = entry.get().strip()
                    # Accept formats like HH:MM:SS.mmm or seconds (float)
                    new_pos = None
                    try:
                        # Try seconds float
                        new_pos = float(val)
                    except Exception:
                        # Try HH:MM:SS[.mmm]
                        parts = val.split(":")
                        if 1 <= len(parts) <= 3:
                            parts = [p.strip() for p in parts]
                            while len(parts) < 3:
                                parts.insert(0, "0")
                            h, m, s = parts
                            try:
                                h = int(h)
                                m = int(m)
                                s = float(s)
                                new_pos = max(0.0, h*3600 + m*60 + s)
                            except Exception:
                                pass
                    if new_pos is None:
                        # Invalid input: keep current and just cancel
                        _cancel()
                        return
                    # Update playhead safely
                    self.playhead_pos = float(new_pos)
                    # Refresh visuals on main thread
                    try:
                        self.root.after(0, self._update_canvas_view)
                    except Exception:
                        pass
                    # Restore label with new text
                    try:
                        self.monitor_timecode_label.config(text=self._format_time(self.playhead_pos))
                    except Exception:
                        pass
                    _cancel()
                except Exception:
                    _cancel()

            # Keep entry aligned on parent resize
            # Remove reposition handler; pack keeps it stable

            # Bind Enter to apply, Escape to cancel, focus the entry
            try:
                entry.bind("<Return>", _apply)
                entry.bind("<Escape>", _cancel)
                entry.focus_set()
                entry.selection_range(0, tk.END)
            except Exception:
                pass
        except Exception:
            pass
        
        try:
            # Fallback to winsound for WAV files
            if self.audio_file.lower().endswith('.wav'):
                import winsound
                winsound.PlaySound(self.audio_file, winsound.SND_FILENAME | winsound.SND_ASYNC)
                return
        except Exception:
            pass
    
    def _stop_audio(self):
        """Stop audio playback - non-blocking for UI responsiveness."""
        # Clear audio position tracking immediately
        try:
            self._audio_playback_sample_idx = None
            self._audio_playback_samplerate = None
            self._audio_playback_start_pos = None
        except Exception:
            pass
        
        # Capture stream reference and clear it immediately (non-blocking)
        stream_to_close = getattr(self, '_main_audio_stream', None)
        self._main_audio_stream = None
        self._main_audio_stopping = True
        self._main_audio_finished = False
        
        # Close stream in background thread to avoid blocking UI
        def _async_audio_cleanup():
            try:
                if stream_to_close is not None:
                    try:
                        stream_to_close.stop()
                    except Exception:
                        pass
                    try:
                        stream_to_close.close()
                    except Exception:
                        pass
            except Exception:
                pass
            try:
                import sounddevice as sd
                sd.stop()
            except Exception:
                pass
            # Signal cleanup complete
            try:
                self._main_audio_stopping = False
            except Exception:
                pass
        
        # Run cleanup in background - UI returns immediately
        threading.Thread(target=_async_audio_cleanup, daemon=True).start()
        # Purge winsound if used elsewhere
        try:
            import winsound
            winsound.PlaySound(None, winsound.SND_PURGE)
        except Exception:
            pass
    
    def _pause(self):
        """Pause playback."""
        # Stop MIDI Clock on pause
        try:
            self._stop_midi_clock()
        except Exception:
            pass
        
        try:
            debug_log("PLAY PAUSE: entered _pause")
        except Exception:
            pass
        # Debounce rapid pause calls
        try:
            import time as _t
            now = _t.time()
            last = getattr(self, '_last_pause_time', 0.0)
            if now - last < 0.1:
                return
            self._last_pause_time = now
        except Exception:
            pass
        # Guard against unintended external pauses during active audio playback
        try:
            protect = bool(self.settings.get('protect_playback_from_markers', True))
        except Exception:
            protect = True
        try:
            user_ok = bool(getattr(self, '_user_initiated_pause', False))
        except Exception:
            user_ok = False
        # If protection is enabled and pause not user-initiated, ignore when audio is still playing significantly
        if protect and not user_ok:
            try:
                # Consider audio active if main stream exists and remaining audio is > 0.5s
                has_stream = getattr(self, '_main_audio_stream', None) is not None and not getattr(self, '_main_audio_finished', False)
                remaining = 0.0
                try:
                    if self.audio_file and self.audio_duration:
                        remaining = float(self.audio_duration) - float(self.playhead_pos)
                except Exception:
                    remaining = 0.0
                try:
                    debug_log(f"PLAY PAUSE GUARD: protect={protect} user_ok={user_ok} has_stream={has_stream} remaining={remaining:.3f} pos={self.playhead_pos:.3f}")
                except Exception:
                    pass
                if has_stream and remaining > 0.5:
                    # Ignore external pause request
                    try:
                        debug_log(f"PLAY PAUSE GUARD: ignored external pause at t={self.playhead_pos:.3f} remaining={remaining:.3f}")
                    except Exception:
                        pass
                    return
            except Exception:
                pass
        # Clear user-initiated flag after honoring it
        try:
            self._user_initiated_pause = False
        except Exception:
            pass
        self.is_playing = False
        # Stop UI heartbeat first to avoid callbacks racing during audio stop
        try:
            self._stop_playhead_heartbeat()
        except Exception:
            pass
        try:
            debug_log("PLAY PAUSE: stopping audio stream")
        except Exception:
            pass
        self._stop_audio()
        # Pause video if loaded
        try:
            if getattr(self, 'video_file', None):
                self._pause_video()
        except Exception:
            pass
        try:
            debug_log(f"PLAY PAUSE: t={self.playhead_pos:.3f}")
        except Exception:
            pass
        try:
            self.root.after(0, lambda: self._set_transport_lights('pause'))
        except Exception:
            pass
    
    def _stop(self):
        """Stop playback/recording and reset."""
        # Debounce rapid stop calls
        try:
            import time as _t
            now = _t.time()
            last = getattr(self, '_last_stop_time', 0.0)
            if now - last < 0.1:
                return
            self._last_stop_time = now
        except Exception:
            pass
        self.is_playing = False
        
        # Stop MIDI Clock
        try:
            self._stop_midi_clock()
        except Exception:
            pass
        # Stop MIDI Timecode (MTC)
        try:
            self._stop_mtc_output()
        except Exception:
            pass
        # Stop Timecode listeners
        try:
            self._stop_timecode_listener()
        except Exception:
            pass
        
        # Stop recording using standard flow to append events and update UI
        if self.recording:
            try:
                self._stop_recording()
            except Exception:
                # Fallback: ensure flag off
                self.recording = False
        # Stop UI heartbeat first to avoid callbacks racing during audio stop
        try:
            self._stop_playhead_heartbeat()
        except Exception:
            pass
        try:
            debug_log("PLAY STOP: stopping audio stream")
        except Exception:
            pass
        self._stop_audio()
        # Stop video if loaded
        try:
            if getattr(self, 'video_file', None):
                self._stop_video()
        except Exception:
            pass
        try:
            debug_log(f"PLAY STOP: t={self.playhead_pos:.3f}")
        except Exception:
            pass
        self.playhead_pos = 0.0
        self.last_sent_midi = {}  # Reset MIDI tracking
        self.last_sent_osc = {}   # Reset OSC tracking
        self.last_sent_tts = {}   # Reset TTS tracking
        # Clear MIDI/OSC monitor indicators
        try:
            if hasattr(self, 'monitor_midi_last_label') and self.monitor_midi_last_label:
                self.monitor_midi_last_label.config(text="—")
            if hasattr(self, 'monitor_osc_last_label') and self.monitor_osc_last_label:
                self.monitor_osc_last_label.config(text="—")
        except Exception:
            pass
        try:
            self.root.after(0, self._update_canvas_view)
        except Exception:
            pass
        try:
            self.root.after(0, lambda: self._set_transport_lights('stop'))
        except Exception:
            pass
    
    def _add_artnet_lane(self):
        """Add a new empty Art-Net lane."""
        try:
            # Find the highest lane index currently in use
            if not hasattr(self, 'session_lane_index_assignments'):
                self.session_lane_index_assignments = {}
            
            # Get all lane indices from session assignments and index bands
            used_indices = set(self.session_lane_index_assignments.values())
            if hasattr(self, 'index_lane_bands'):
                used_indices.update(self.index_lane_bands.keys())
            
            # Find next available index
            new_lane_index = 0
            if used_indices:
                new_lane_index = max(used_indices) + 1
            
            # Set as active lane
            self.active_lane_index = new_lane_index
            
            # Add to persistent lane tracking
            if not hasattr(self, 'created_artnet_lanes'):
                self.created_artnet_lanes = set([0, 1])
            self.created_artnet_lanes.add(new_lane_index)
            
            try:
                debug_log(f"ADD ARTNET LANE: new_index={new_lane_index}")
            except Exception:
                pass
            
            # Update display
            self.waveform_cached = False
            self._update_canvas_view()
            self._show_status(f"Added Art-Net Lane {new_lane_index + 1}")
            
        except Exception as e:
            try:
                messagebox.showerror("Add Lane Error", f"Failed to add lane: {e}")
            except Exception:
                pass
    
    def _remove_artnet_lane(self):
        """Remove the currently active Art-Net lane if it has no recordings."""
        try:
            if not hasattr(self, 'active_lane_index') or self.active_lane_index is None:
                try:
                    messagebox.showwarning("Remove Lane", "No lane is currently selected. Click on a lane to select it first.")
                except Exception:
                    pass
                return
            
            lane_to_remove = self.active_lane_index
            
            # Check if any sessions are assigned to this lane
            if hasattr(self, 'session_lane_index_assignments'):
                sessions_in_lane = [sid for sid, idx in self.session_lane_index_assignments.items() 
                                   if idx == lane_to_remove]
                
                if sessions_in_lane:
                    # Check if these sessions have any events
                    has_events = False
                    for sid in sessions_in_lane:
                        if any(e.get('session', 1) == sid for e in self.timeline_data):
                            has_events = True
                            break
                    
                    if has_events:
                        try:
                            messagebox.showwarning(
                                "Cannot Remove Lane",
                                f"Art-Net Lane {lane_to_remove + 1} contains recordings. \n\n"
                                f"Please delete all Art-Net sessions in this lane before removing it."
                            )
                        except Exception:
                            pass
                        return
                    
                    # Remove empty session assignments from this lane
                    for sid in sessions_in_lane:
                        del self.session_lane_index_assignments[sid]
            
            # Confirm removal
            try:
                result = messagebox.askyesno(
                    "Remove Lane",
                    f"Remove Art-Net Lane {lane_to_remove + 1}?\n\nThis action cannot be undone."
                )
                if not result:
                    return
            except Exception:
                pass
            
            # Shift down all lanes above this one
            if hasattr(self, 'session_lane_index_assignments'):
                updated_assignments = {}
                for sid, idx in self.session_lane_index_assignments.items():
                    if idx > lane_to_remove:
                        updated_assignments[sid] = idx - 1
                    elif idx < lane_to_remove:
                        updated_assignments[sid] = idx
                    # Skip idx == lane_to_remove (it's being removed)
                self.session_lane_index_assignments = updated_assignments
            
            # Remove from persistent lane tracking and shift down higher lanes
            if hasattr(self, 'created_artnet_lanes'):
                updated_lanes = set()
                for lane_idx in self.created_artnet_lanes:
                    if lane_idx > lane_to_remove:
                        updated_lanes.add(lane_idx - 1)
                    elif lane_idx < lane_to_remove:
                        updated_lanes.add(lane_idx)
                    # Skip lane_idx == lane_to_remove (it's being removed)
                self.created_artnet_lanes = updated_lanes
            
            # Update active lane to a valid one
            if hasattr(self, 'session_lane_index_assignments') and self.session_lane_index_assignments:
                self.active_lane_index = min(self.session_lane_index_assignments.values())
            else:
                self.active_lane_index = 0
            
            try:
                debug_log(f"REMOVE ARTNET LANE: removed_index={lane_to_remove} new_active={self.active_lane_index}")
            except Exception:
                pass
            
            # Update display
            self.waveform_cached = False
            self._update_canvas_view()
            self._show_status(f"Removed Art-Net Lane {lane_to_remove + 1}")
            
        except Exception as e:
            try:
                messagebox.showerror("Remove Lane Error", f"Failed to remove lane: {e}")
            except Exception:
                pass
    
    def _zoom(self, delta):
        """Adjust zoom level centered on playhead position."""
        canvas_width = self.canvas.winfo_width()
        
        # Calculate playhead position in canvas before zoom
        playhead_x_before = self.playhead_pos * self.zoom_level
        
        # Update zoom level - minimum of 1 to allow full zoom out
        old_zoom = self.zoom_level
        self.zoom_level = max(1, self.zoom_level + delta)
        
        # Calculate new playhead position in canvas after zoom
        playhead_x_after = self.playhead_pos * self.zoom_level
        
        # Calculate max_time including ALL marker types BEFORE redraw
        max_time = 0.0
        try:
            # Audio duration
            if getattr(self, 'audio_file', None):
                max_time = max(max_time, float(getattr(self, 'audio_duration', 0.0)))
            # Timeline events
            if self.timeline_data:
                max_time = max(max_time, max((evt.get("t", 0) for evt in self.timeline_data), default=0))
            # SMPTE markers
            if getattr(self, 'smpte_markers', []):
                max_time = max(max_time, max((m.get('t', 0.0) + float(m.get('duration', 0.0)) for m in self.smpte_markers), default=0.0))
            # MIDI markers
            if getattr(self, 'midi_markers', []):
                max_time = max(max_time, max((m.get('t', 0.0) + float(m.get('duration', 0.1)) for m in self.midi_markers), default=0.0))
            # OSC markers
            if getattr(self, 'osc_markers', []):
                max_time = max(max_time, max((m.get('t', 0.0) + float(m.get('duration', 0.1)) for m in self.osc_markers), default=0.0))
            # TTS markers
            if getattr(self, 'tts_markers', []):
                max_time = max(max_time, max((m.get('t', 0.0) + float(m.get('duration', 0.5)) for m in self.tts_markers), default=0.0))
        except Exception:
            pass
        
        pad = 0 if (getattr(self, 'audio_file', None) and float(getattr(self, 'audio_duration', 0.0)) > 0.0) else 100
        total_width = int(max_time * self.zoom_level) + pad if max_time > 0 else canvas_width
        
        # Adjust scroll position BEFORE redraw so content is drawn in the right place
        if total_width > canvas_width:
            # Center view on playhead
            target_x = playhead_x_after - canvas_width / 2
            target_scroll = max(0, min(1.0, target_x / (total_width - canvas_width)))
            self.canvas.xview_moveto(target_scroll)
        else:
            # Content fits in view - reset scroll to start
            self.canvas.xview_moveto(0)
        
        # Now force canvas redraw with correct scroll position
        self.waveform_cached = False
        self._update_canvas_view()

    def _show_keyboard_shortcuts(self):
        """Show a popup overlay with tabs for Keyboard Shortcuts and OSC Commands."""
        try:
            top = tk.Toplevel(self.root)
            top.title("Shortcuts & OSC Help")
            top.transient(self.root)
            # Avoid grab to prevent app lock if focus isn't on overlay
            # Show as a standard, centered window to avoid focus/overlay issues
            try:
                self.root.update_idletasks()
                rx = int(self.root.winfo_rootx())
                ry = int(self.root.winfo_rooty())
                rw = max(1, int(self.root.winfo_width()))
                rh = max(1, int(self.root.winfo_height()))
                ww, wh = 900, 600
                cx = rx + max(0, (rw - ww) // 2)
                cy = ry + max(0, (rh - wh) // 2)
                top.geometry(f"{ww}x{wh}+{cx}+{cy}")
                # Close on Escape
                top.bind('<Escape>', lambda e: top.destroy())
                try:
                    top.lift()
                    top.focus_force()
                except Exception:
                    pass
            except Exception:
                try:
                    top.geometry("900x600")
                except Exception:
                    pass
            try:
                top.resizable(False, False)
            except Exception:
                pass
            try:
                top.configure(bg=getattr(self, "_c_panel_bg", "#ffffff"))
            except Exception:
                pass

            container = ttk.Frame(top, padding=12, style="Panel.TFrame")
            container.pack(fill=tk.BOTH, expand=True)

            nb = ttk.Notebook(container)
            nb.pack(fill=tk.BOTH, expand=True)

            # Shortcuts tab
            shortcuts_tab = ttk.Frame(nb, style="Panel.TFrame")
            nb.add(shortcuts_tab, text="Shortcuts")
            ttk.Label(shortcuts_tab, text="Keyboard Shortcuts", font=("Segoe UI", 12, "bold"),
                      foreground=getattr(self, "_c_fg", "#000000")).pack(anchor="w", pady=(8,8), padx=8)
            shortcuts = [
                ("Play/Pause", "Space"),
                ("Undo", "Ctrl+Z"),
                ("Redo", "Ctrl+Y"),
                ("Toggle DMX Monitor", "Ctrl+M"),
                ("Loop In", "Ctrl+I"),
                ("Loop Out", "Ctrl+O"),
                ("Toggle Loop", "L"),
                ("Add MIDI Marker", "M"),
                ("Add OSC Marker", "O"),
                ("Nudge Playhead", "Left / Right"),
                ("Delete Selected", "Delete"),
                ("Zoom In", "+ / Keypad +"),
                ("Zoom Out", "- / Keypad -"),
                ("Zoom Fit Timeline", "F"),
                ("Edit Timecode", "Double-click timecode; Enter/Escape to apply/cancel"),
                ("Trigger Marker (MIDI/OSC/TTS)", "Ctrl+Click marker"),
                ("Save Add/Edit Marker Dialog", "Enter"),
            ]
            grid1 = ttk.Frame(shortcuts_tab, style="Panel.TFrame")
            grid1.pack(fill=tk.BOTH, expand=True, padx=8, pady=(0,8))
            for r, (name, accel) in enumerate(shortcuts):
                ttk.Label(grid1, text=name, width=32, anchor="w", foreground=getattr(self, "_c_fg", "#000000")).grid(row=r, column=0, sticky="w", padx=(0,12), pady=2)
                ttk.Label(grid1, text=accel, foreground=getattr(self, "_c_fg", "#000000")).grid(row=r, column=1, sticky="w", pady=2)

            # OSC Commands tab
            osc_tab = ttk.Frame(nb, style="Panel.TFrame")
            nb.add(osc_tab, text="OSC Commands")
            ttk.Label(osc_tab, text="OSC Commands", font=("Segoe UI", 12, "bold"),
                      foreground=getattr(self, "_c_fg", "#000000")).pack(anchor="w", pady=(8,4), padx=8)
            desc = ttk.Label(osc_tab,
                             text="Enable the OSC Listener in Settings → OSC. Default port: 8000.\n"
                                  "Use the commands below to control transport and seek. Paths accept absolute or relative filenames.",
                             foreground=getattr(self, "_c_fg", "#000000"))
            desc.pack(anchor="w", padx=8, pady=(0,8))

            commands = [
                ("/timeline/player/play", "Start playback."),
                ("/timeline/player/stop", "Stop playback and rewind to 0."),
                ("/timeline/player/pause", "Pause playback at the current position."),
                ("/timeline/player/rewind", "Stop and set playhead to 0."),
                ("/timeline/playhead/set <t>", "Seek to time <t>. Accepts seconds or HH:MM:SS[.mmm]. While playing, audio resyncs."),
                ("/timeline/player/seek_play <t>", "Seek to <t> and play immediately (or resync if already playing)."),
                ("/timeline/player/load <file>", "Load a timeline file (no autoplay). Tries cwd, last-opened folder, then app folder; adds .timeline if missing."),
                ("/timeline/player/autoplay <file>", "Load a timeline file and start playback."),
            ]
            grid2 = ttk.Frame(osc_tab, style="Panel.TFrame")
            grid2.pack(fill=tk.BOTH, expand=True, padx=8, pady=(0,8))
            try:
                grid2.columnconfigure(0, weight=1)
                grid2.columnconfigure(1, weight=0)
            except Exception:
                pass
            # Right-click Copy context menu for entries
            entry_menu = tk.Menu(grid2, tearoff=0)
            def _copy_selection_or_all(entry_widget: tk.Entry):
                try:
                    sel = entry_widget.selection_get()
                except Exception:
                    sel = entry_widget.get()
                try:
                    top.clipboard_clear(); top.clipboard_append(sel)
                    try:
                        top.update()
                    except Exception:
                        pass
                except Exception:
                    pass
            def _popup_menu(event, entry_widget):
                try:
                    entry_menu.delete(0, tk.END)
                    entry_menu.add_command(label="Copy", command=lambda ew=entry_widget: _copy_selection_or_all(ew))
                    entry_menu.tk_popup(event.x_root, event.y_root)
                finally:
                    try:
                        entry_menu.grab_release()
                    except Exception:
                        pass

            for r, (cmd, text) in enumerate(commands):
                # Command textbox (read-only entry) to allow highlight + right-click Copy
                e = ttk.Entry(grid2, width=48)
                try:
                    e.insert(0, cmd)
                    e.state(["readonly"])  # ttk read-only state
                except Exception:
                    try:
                        e.configure(state="readonly")
                    except Exception:
                        pass
                e.grid(row=r, column=0, sticky="we", padx=(0,12), pady=2)
                try:
                    e.bind("<Button-3>", lambda ev, ew=e: _popup_menu(ev, ew))
                except Exception:
                    pass
                ttk.Label(grid2, text=text, anchor="w", foreground=getattr(self, "_c_fg", "#000000")).grid(row=r, column=1, sticky="w", pady=2)

            btns = ttk.Frame(container)
            btns.pack(fill=tk.X, pady=(8,0))
            ttk.Button(btns, text="Close", command=top.destroy).pack(side=tk.RIGHT)
        except Exception:
            # Fallback to messagebox if layout fails
            try:
                import tkinter.messagebox as mb
                mb.showinfo("Keyboard Shortcuts", "Space: Play/Pause\nCtrl+Z: Undo\nCtrl+Y: Redo\nCtrl+M: Toggle DMX Monitor\nCtrl+I: Loop In\nCtrl+O: Loop Out\nL: Toggle Loop\nM: Add MIDI Marker\nO: Add OSC Marker\nLeft/Right: Nudge Playhead\nDelete: Delete Selected\n+: Zoom In\n-: Zoom Out\nF: Zoom Fit Timeline\nDouble-click timecode: Edit (Enter/Escape to apply/cancel)\nCtrl+Click marker: Trigger MIDI/OSC/TTS\nEnter: Save Add/Edit Marker Dialog")
            except Exception:
                pass

    def _show_test_filter(self):
        """Diagnostic dialog: capture two DMX snapshots and show channel differences.

        - Universe selector (combobox) based on available universes in self.dmx_values
        - Snapshot A and Snapshot B lists show channel:value
        - Buttons to capture A/B from current DMX values
        - Diff list shows channels where A != B with A->B
        """
        try:
            top = tk.Toplevel(self.root)
            top.title("Test Filter")
            top.transient(self.root)
            top.grab_set()
            try:
                top.resizable(True, True)
            except Exception:
                pass

            try:
                top.configure(bg=getattr(self, "_c_panel_bg", "#ffffff"))
            except Exception:
                pass

            container = ttk.Frame(top, padding=12, style="Panel.TFrame")
            container.pack(fill=tk.BOTH, expand=True)

            # Universe selector
            header = ttk.Frame(container, style="Panel.TFrame")
            header.pack(fill=tk.X, pady=(0, 8))
            ttk.Label(header, text="Universe:").pack(side=tk.LEFT)

            universes = []
            try:
                if isinstance(getattr(self, "dmx_values", None), dict):
                    universes = sorted(int(u) for u in self.dmx_values.keys())
            except Exception:
                universes = []
            if not universes:
                universes = [0]

            uni_var = tk.IntVar(value=universes[0])
            uni_combo = ttk.Combobox(header, values=[str(u) for u in universes], state="readonly", width=8)
            uni_combo.set(str(uni_var.get()))
            uni_combo.pack(side=tk.LEFT, padx=(6, 0))

            def _on_universe_change(event=None):
                try:
                    val = int(uni_combo.get())
                    uni_var.set(val)
                except Exception:
                    pass
            uni_combo.bind("<<ComboboxSelected>>", _on_universe_change)

            # Three columns: A, B, Diff
            cols = ttk.Frame(container, style="Panel.TFrame")
            cols.pack(fill=tk.BOTH, expand=True)

            def _new_list(parent, title):
                frame = ttk.Frame(parent, style="Panel.TFrame")
                ttk.Label(frame, text=title, font=("Segoe UI", 10, "bold")).pack(anchor="w")
                lb = tk.Listbox(frame, height=16, width=36, bg=getattr(self, "_c_panel_dark", "#e0e0e0"), fg=getattr(self, "_c_fg", "#000000"))
                lb.pack(fill=tk.BOTH, expand=True, pady=(4, 0))
                return frame, lb

            left_frame, list_a = _new_list(cols, "Snapshot A")
            mid_frame, list_b = _new_list(cols, "Snapshot B")
            right_frame, list_diff = _new_list(cols, "Differences (A → B)")
            left_frame.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=(0, 8))
            mid_frame.pack(side=tk.LEFT, fill=tk.BOTH, expand=True, padx=(0, 8))
            right_frame.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)

            # Snapshot buffers
            snap_a = None
            snap_b = None

            def _get_current_frame(universe):
                try:
                    frame = None
                    # Use same source as Ignore-on-Capture Learn: self.dmx_values as {universe: {channel: value}}
                    values_map = None
                    if isinstance(getattr(self, "dmx_values", None), dict):
                        candidate = self.dmx_values.get(universe)
                        if isinstance(candidate, dict):
                            values_map = candidate
                    if values_map is None:
                        # Fall back to last sent cache if monitor not running
                        raw = getattr(self, "last_sent_by_universe", {}).get(universe) or getattr(self, "_last_sent_by_universe", {}).get(universe)
                        if isinstance(raw, (bytes, bytearray)):
                            frame = list(raw[:512]) + ([0] * max(0, 512 - len(raw)))
                            return frame[:512]
                        elif isinstance(raw, (list, tuple)):
                            vals = list(raw)
                            return vals[:512] + [0] * max(0, 512 - len(vals))
                        else:
                            return None
                    # Build 512-channel frame from map
                    frame = [0] * 512
                    try:
                        for ch, val in values_map.items():
                            idx = int(ch) - 1 if int(ch) > 0 else 0
                            if 0 <= idx < 512:
                                frame[idx] = int(val)
                    except Exception:
                        pass
                    return frame
                except Exception:
                    return None

            def _populate_list(lb, frame):
                lb.delete(0, tk.END)
                if not frame:
                    lb.insert(tk.END, "(no data)")
                    return
                try:
                    # Show channels 1..512 with values
                    for ch in range(1, 513):
                        val = frame[ch - 1]
                        lb.insert(tk.END, f"{ch:03d}: {val}")
                except Exception:
                    lb.insert(tk.END, "(error rendering)")

            def _capture_a():
                nonlocal snap_a
                frame = _get_current_frame(uni_var.get())
                snap_a = frame
                _populate_list(list_a, frame)
                _update_diff()

            def _capture_b():
                nonlocal snap_b
                frame = _get_current_frame(uni_var.get())
                snap_b = frame
                _populate_list(list_b, frame)
                _update_diff()

            def _update_diff():
                list_diff.delete(0, tk.END)
                if not snap_a or not snap_b:
                    list_diff.insert(tk.END, "Capture A and B to see differences")
                    return
                try:
                    diffs = []
                    for ch in range(1, 513):
                        va = snap_a[ch - 1]
                        vb = snap_b[ch - 1]
                        if va != vb:
                            diffs.append((ch, va, vb))
                    if not diffs:
                        list_diff.insert(tk.END, "No differences")
                    else:
                        for ch, va, vb in diffs:
                            list_diff.insert(tk.END, f"{ch:03d}: {va} → {vb}")
                except Exception as e:
                    try:
                        debug_log(f"ERROR: Test Filter diff compute failed: {e}")
                    except Exception:
                        pass
                    list_diff.insert(tk.END, "(error computing differences)")

            # Buttons
            btns = ttk.Frame(container, style="Panel.TFrame")
            btns.pack(fill=tk.X, pady=(8, 0))
            ttk.Button(btns, text="Capture A", command=_capture_a).pack(side=tk.LEFT)
            ttk.Button(btns, text="Capture B", command=_capture_b).pack(side=tk.LEFT, padx=(8, 0))
            # Provide a quick way to start the DMX monitor if needed
            def _start_monitor():
                try:
                    self._toggle_monitor()
                except Exception:
                    try:
                        self._start_dmx_monitor()
                    except Exception:
                        pass
            ttk.Button(btns, text="Start Monitor", command=_start_monitor).pack(side=tk.LEFT, padx=(8, 0))
            ttk.Button(btns, text="Close", command=top.destroy).pack(side=tk.RIGHT)

        except Exception as e:
            try:
                debug_log(f"ERROR: Test Filter dialog failed: {e}")
            except Exception:
                pass
            try:
                import tkinter.messagebox as mb
                mb.showerror("Test Filter", str(e))
            except Exception:
                pass

    def _show_log_viewer(self):
        """Open a themed dialog to load and view application logs."""
        try:
            top = tk.Toplevel(self.root)
            top.title("Log")
            top.transient(self.root)
            try:
                top.grab_set()
            except Exception:
                pass
            try:
                top.resizable(True, True)
            except Exception:
                pass

            try:
                top.configure(bg=getattr(self, "_c_panel_bg", "#ffffff"))
            except Exception:
                pass

            container = ttk.Frame(top, padding=12, style="Panel.TFrame")
            container.pack(fill=tk.BOTH, expand=True)

            nb = ttk.Notebook(container)
            nb.pack(fill=tk.BOTH, expand=True)

            def _make_view(parent, title):
                frame = ttk.Frame(parent, style="Panel.TFrame")
                # Header
                hdr = ttk.Frame(frame, style="Panel.TFrame")
                hdr.pack(fill=tk.X, pady=(0,6))
                ttk.Label(hdr, text=title, font=("Segoe UI", 10, "bold")).pack(side=tk.LEFT)
                # Scrolled text
                text_frame = ttk.Frame(frame, style="Panel.TFrame")
                text_frame.pack(fill=tk.BOTH, expand=True)
                fg = getattr(self, "_c_fg", "#000000")
                bg = getattr(self, "_c_panel_dark", "#e0e0e0")
                txt = tk.Text(text_frame, wrap="none", height=28, bg=bg, fg=fg, insertbackground=fg)
                vs = ttk.Scrollbar(text_frame, orient=tk.VERTICAL, command=txt.yview)
                txt.configure(yscrollcommand=lambda *args: vs.set(*args))
                txt.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
                vs.pack(side=tk.RIGHT, fill=tk.Y)

                # Mouse wheel should scroll only this text and not propagate
                def _on_wheel(event, t=txt):
                    try:
                        if sys.platform == "darwin":
                            step = -1 if event.delta > 0 else 1
                        else:
                            delta = int(event.delta)
                            step = -int(delta/120) if delta else 0
                        if step:
                            t.yview_scroll(step, "units")
                        return "break"
                    except Exception:
                        return "break"
                txt.bind("<MouseWheel>", _on_wheel, add=True)
                # X11 scroll events
                txt.bind('<Button-4>', lambda e, t=txt: (t.yview_scroll(-1, 'units'), 'break'), add=True)
                txt.bind('<Button-5>', lambda e, t=txt: (t.yview_scroll(1, 'units'), 'break'), add=True)

                return frame, txt

            app_tab, app_text = _make_view(nb, "Application Log (app_output.txt)")
            nb.add(app_tab, text="App Log")

            def _tail_read(path, max_bytes=1024*1024):
                try:
                    if not path:
                        return ""
                    size = os.path.getsize(path) if os.path.exists(path) else 0
                    if size == 0:
                        return "(empty)"
                    with open(path, "rb") as f:
                        if size > max_bytes:
                            try:
                                f.seek(-max_bytes, os.SEEK_END)
                            except Exception:
                                pass
                            data = f.read()
                            text = data.decode("utf-8", errors="replace")
                            return "…(truncated)\n" + text
                        else:
                            return f.read().decode("utf-8", errors="replace")
                except Exception as e:
                    try:
                        debug_log(f"ERROR: reading log {path}: {e}")
                    except Exception:
                        pass
                    return f"(failed to read: {e})"

            def _load_logs():
                try:
                    if not os.path.exists(_VERBOSE_FILE):
                        try:
                            folder = os.path.dirname(_VERBOSE_FILE)
                            if folder and not os.path.exists(folder):
                                os.makedirs(folder, exist_ok=True)
                        except Exception:
                            pass
                        with open(_VERBOSE_FILE, "a", encoding="utf-8", errors="replace"):
                            pass
                    # Read debug.txt from program directory
                    app_text.configure(state=tk.NORMAL)
                    app_text.delete("1.0", tk.END)
                    app_text.insert("1.0", f"Debug log: {_VERBOSE_FILE}\n\n")
                    content = _tail_read(_VERBOSE_FILE)
                    app_text.insert(tk.END, content)
                    app_text.configure(state=tk.DISABLED)
                    app_text.see("1.0")  # Scroll to top
                except Exception as e:
                    try:
                        app_text.configure(state=tk.NORMAL)
                        app_text.delete("1.0", tk.END)
                        app_text.insert("1.0", f"Error loading log: {e}\nFile: {_VERBOSE_FILE}")
                        app_text.configure(state=tk.DISABLED)
                    except Exception:
                        pass

            # Controls
            controls = ttk.Frame(container, style="Panel.TFrame")
            controls.pack(fill=tk.X, pady=(8,0))

            def _open_log_folder():
                try:
                    folder = os.path.dirname(_VERBOSE_FILE) or os.getcwd()
                    if folder and not os.path.exists(folder):
                        os.makedirs(folder, exist_ok=True)
                    if sys.platform == "darwin":
                        import subprocess
                        subprocess.Popen(["open", folder])
                    elif os.name == "nt":
                        os.startfile(folder)
                    else:
                        import subprocess
                        subprocess.Popen(["xdg-open", folder])
                except Exception as e:
                    try:
                        debug_log(f"ERROR: open log folder failed: {e}")
                    except Exception:
                        pass
                    try:
                        messagebox.showerror("Open Folder", str(e))
                    except Exception:
                        pass

            def _clear_app_log():
                try:
                    folder = os.path.dirname(_VERBOSE_FILE)
                    if folder and not os.path.exists(folder):
                        os.makedirs(folder, exist_ok=True)
                    # Clear the debug.txt file
                    with open(_VERBOSE_FILE, "w", encoding="utf-8", errors="replace"):
                        pass
                    _load_logs()
                except Exception as e:
                    try:
                        messagebox.showerror("Clear Log", str(e))
                    except Exception:
                        pass

            ttk.Button(controls, text="Refresh", command=_load_logs).pack(side=tk.LEFT)
            ttk.Button(controls, text="Clear App Log", command=_clear_app_log).pack(side=tk.LEFT, padx=(8,0))
            ttk.Button(controls, text="Open Log Folder", command=_open_log_folder).pack(side=tk.LEFT, padx=(8,0))
            ttk.Button(controls, text="Close", command=top.destroy).pack(side=tk.RIGHT)

            _load_logs()
            try:
                app_text.focus_set()
            except Exception:
                pass
        except Exception as e:
            try:
                debug_log(f"ERROR: Log viewer failed: {e}")
            except Exception:
                pass
            try:
                messagebox.showerror("Log", str(e))
            except Exception:
                pass

    def _show_user_manual(self):
        """Show searchable user manual dialog."""
        manual_win = tk.Toplevel(self.root)
        manual_win.title("Timeline Editor - User Manual")
        manual_win.geometry("800x600")
        manual_win.transient(self.root)
        
        # Search frame
        search_frame = ttk.Frame(manual_win)
        search_frame.pack(fill=tk.X, padx=10, pady=5)
        
        ttk.Label(search_frame, text="Search:").pack(side=tk.LEFT)
        search_var = tk.StringVar()
        search_entry = ttk.Entry(search_frame, textvariable=search_var, width=40)
        search_entry.pack(side=tk.LEFT, padx=5)
        
        # Results label
        results_label = ttk.Label(search_frame, text="")
        results_label.pack(side=tk.LEFT, padx=10)
        
        # Text widget with scrollbar
        text_frame = ttk.Frame(manual_win)
        text_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=5)
        
        scrollbar = ttk.Scrollbar(text_frame)
        scrollbar.pack(side=tk.RIGHT, fill=tk.Y)
        
        manual_text = tk.Text(text_frame, wrap=tk.WORD, yscrollcommand=scrollbar.set,
                              font=("Segoe UI", 10), padx=10, pady=10)
        manual_text.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        scrollbar.config(command=manual_text.yview)
        
        # Configure tags for formatting
        manual_text.tag_configure("h1", font=("Segoe UI", 16, "bold"), spacing1=10, spacing3=5)
        manual_text.tag_configure("h2", font=("Segoe UI", 13, "bold"), spacing1=8, spacing3=3)
        manual_text.tag_configure("h3", font=("Segoe UI", 11, "bold"), spacing1=5, spacing3=2)
        manual_text.tag_configure("bold", font=("Segoe UI", 10, "bold"))
        manual_text.tag_configure("highlight", background="yellow")
        manual_text.tag_configure("code", font=("Consolas", 9), background="#f0f0f0")
        
        # Manual content
        manual_content = """TIMELINE EDITOR USER MANUAL

OVERVIEW

Timeline Editor is a professional DMX timeline recorder and editor. It captures Art-Net DMX data in real-time, allowing you to record lighting shows, edit them with precise timing, and play them back with frame-accurate synchronization.

Key Features:
• Real-time Art-Net DMX capture and playback
• Multi-session recording with session management
• Audio synchronization with waveform display
• SMPTE/LTC timecode input for external sync
• Marker system (MIDI, OSC, TTS, SMPTE)
• DMX filtering by universe and channel
• Export to standalone player format


GETTING STARTED

Creating a New Timeline:
1. Launch Timeline Editor
2. Go to File → New to create a blank timeline
3. Set your desired duration in Edit → Timeline Settings

Opening Existing Files:
• File → Open to load a .timeline file
• Recent files appear in File → Recent Files
• Drag and drop .timeline files onto the window

Saving Your Work:
• File → Save (Ctrl+S) to save changes
• File → Save As to save with a new name
• Auto-save can be enabled in Settings


RECORDING ART-NET

Starting a Recording Session:
1. Ensure Art-Net devices are sending data on your network
2. Click the Record button (red circle) in the transport bar
3. Recording begins immediately, capturing all incoming DMX

During Recording:
• The timeline shows incoming data as colored blocks
• Universe indicators show activity per universe
• Recording time displays in the transport bar

Stopping Recording:
• Click the Record button again to stop
• Or press the Stop button to stop playback/recording
• Recording automatically stops at timeline end (if set)

Session Management:
• Each recording creates a new session
• Sessions appear as colored layers on the timeline
• Right-click sessions to rename, delete, or adjust priority
• Session priorities determine playback order when overlapping


TIMELINE EDITING

Navigation:
• Click on the timeline to move the playhead
• Scroll wheel to zoom in/out
• Middle-click and drag to pan
• Home key jumps to start, End key jumps to end

Zooming:
• Mouse wheel over timeline to zoom
• View → Zoom In/Out menu options
• Fit to Window shows entire timeline

Selecting Events:
• Click to select individual events
• Ctrl+Click for multiple selection
• Drag to create selection rectangle
• Ctrl+A to select all

Editing Operations:
• Delete selected events with Delete key
• Cut (Ctrl+X), Copy (Ctrl+C), Paste (Ctrl+V)
• Edit → Trim to remove data outside selection
• Edit → Clear Selection to deselect all


AUDIO SYNCHRONIZATION

Loading Audio:
1. Go to Audio → Load Audio File
2. Select WAV, MP3, FLAC, or other supported formats
3. Audio waveform appears below the timeline

Audio Controls:
• Play/Pause affects both DMX and audio
• Seeking maintains audio sync
• Volume slider in transport bar
• Mute button for quick audio toggle

Waveform Display:
• Waveform shows audio amplitude over time
• Click on waveform to seek to that position
• Zoom affects waveform resolution


MARKERS

Timeline Editor supports multiple marker types for triggering external events.

MIDI Markers:
• Trigger MIDI notes or control changes
• Configure MIDI output device in Settings
• Right-click timeline → Add MIDI Marker
• Set note, velocity, channel, and duration

OSC Markers:
• Send OSC messages at specific times
• Configure target IP and port
• Supports various OSC argument types
• Right-click timeline → Add OSC Marker

SMPTE Markers:
• Display timecode reference points
• Useful for show synchronization
• Shows frame-accurate position

TTS Markers:
• Text-to-speech announcements
• Useful for audio cues during programming
• Configure voice and speed in Settings

Marker Management:
• Drag markers to reposition
• Double-click to edit properties
• Right-click for context menu
• Markers → Manage Markers for overview


SMPTE/LTC TIMECODE

Timeline Editor can sync to external SMPTE/LTC timecode.

Setting Up SMPTE Input:
1. Go to Settings → SMPTE Settings
2. Select your audio input device
3. Choose the expected frame rate
4. Click Enable SMPTE Sync

SMPTE Chase Mode:
• When enabled, playhead follows incoming timecode
• Green indicator shows valid timecode lock
• Red indicator shows timecode loss
• Automatic resume after signal dropout

Offset and Adjustment:
• Set timecode offset to align with your show
• Fine-tune with frame offset adjustment
• Test sync before going live


PLAYBACK

Transport Controls:
• Play/Pause (Space) - Toggle playback
• Stop (S) - Stop and return to start
• Record (R) - Start/stop recording
• Loop - Toggle loop mode

Playback Modes:
• Normal: Sequential playback from current position
• Loop: Repeats between loop points
• Chase: Follows external timecode

Speed Control:
• Normal playback at 1x speed
• DMX output maintains frame timing
• Audio pitch-corrected during speed changes


DMX OUTPUT SETTINGS

Configuring Output:
1. Go to Settings → DMX Settings
2. Set broadcast IP or unicast address
3. Configure Art-Net port (default 6454)
4. Enable/disable specific universes

Universe Filtering:
• Enable only the universes you need
• Filter by universe number in toolbar
• Reduces network traffic and processing

Channel Masking:
• Mask specific channels from output
• Useful for testing and debugging
• Edit → DMX Filter Settings


FIXTURE PATCHING

The fixture patch helps visualize DMX data.

Setting Up Fixtures:
1. Go to View → Fixture Patch
2. Click Add Fixture
3. Select fixture type and universe
4. Set start address and quantity

Using the Patch:
• Monitor live DMX values
• Click fixtures to select channels
• Color-coded intensity display
• Export patch configuration


EXPORT AND IMPORT

Exporting for Player:
• File → Export for Player
• Creates optimized playback file
• Includes all sessions and audio reference
• Compatible with Timeline Player app

Import Options:
• Import DMX data from other formats
• Merge timelines together
• Import marker lists


SETTINGS

Application Settings (Settings → Preferences):
• Theme selection (Light/Dark)
• Auto-save interval
• Default timeline duration
• Recent files limit

Network Settings:
• Art-Net IP configuration
• Broadcast vs unicast mode
• Network interface selection

Audio Settings:
• Input/output device selection
• Buffer size configuration
• Sample rate settings


KEYBOARD SHORTCUTS

Transport:
• Space - Play/Pause
• S - Stop
• R - Toggle Record
• Home - Go to Start
• End - Go to End

Navigation:
• Left/Right Arrow - Move playhead
• Ctrl+Left/Right - Jump to marker
• Page Up/Down - Zoom in/out
• Ctrl+Home - Zoom to fit

Editing:
• Ctrl+Z - Undo
• Ctrl+Y - Redo
• Ctrl+X - Cut
• Ctrl+C - Copy
• Ctrl+V - Paste
• Delete - Delete selected
• Ctrl+A - Select all

File:
• Ctrl+N - New timeline
• Ctrl+O - Open file
• Ctrl+S - Save
• Ctrl+Shift+S - Save As

View:
• F11 - Toggle fullscreen
• Ctrl+1-5 - Zoom presets


TROUBLESHOOTING

No Art-Net Data Received:
• Check network connection
• Verify Art-Net device is broadcasting
• Check firewall settings
• Try broadcast mode instead of unicast

Audio Not Playing:
• Check audio output device in Settings
• Verify audio file format is supported
• Check system volume
• Try reloading the audio file

SMPTE Not Locking:
• Verify audio input device selection
• Check timecode signal level
• Ensure correct frame rate setting
• Review SMPTE Settings configuration

Performance Issues:
• Reduce visible universes
• Disable waveform if not needed
• Close unused marker lanes
• Check for background recordings

File Won't Open:
• Verify file is not corrupted
• Check for associated .meta file
• Try File → Repair Timeline


GETTING HELP

• Help → Keyboard Shortcuts - Quick reference
• Help → View Logs - Debug information
• Help → About - Version information
• Visit documentation for updates

For technical support, include:
• Timeline Editor version
• Operating system
• Steps to reproduce the issue
• Any error messages shown
"""
        
        # Insert content with formatting
        lines = manual_content.split('\n')
        for line in lines:
            if line.isupper() and len(line) > 3 and not line.startswith('•'):
                manual_text.insert(tk.END, line + '\n', 'h1')
            elif line.startswith('• '):
                manual_text.insert(tk.END, line + '\n')
            else:
                manual_text.insert(tk.END, line + '\n')
        
        manual_text.config(state=tk.DISABLED)
        
        # Search functionality
        def do_search(*args):
            manual_text.tag_remove("highlight", "1.0", tk.END)
            search_term = search_var.get().strip()
            if not search_term:
                results_label.config(text="")
                return
            
            count = 0
            start_pos = "1.0"
            while True:
                pos = manual_text.search(search_term, start_pos, tk.END, nocase=True)
                if not pos:
                    break
                end_pos = f"{pos}+{len(search_term)}c"
                manual_text.tag_add("highlight", pos, end_pos)
                if count == 0:
                    manual_text.see(pos)
                count += 1
                start_pos = end_pos
            
            if count > 0:
                results_label.config(text=f"{count} match{'es' if count != 1 else ''}")
            else:
                results_label.config(text="No matches")
        
        search_var.trace_add("write", do_search)
        search_entry.bind("<Return>", do_search)
        
        # Close button
        ttk.Button(manual_win, text="Close", command=manual_win.destroy).pack(pady=10)
        
        search_entry.focus_set()

    def _show_about(self):
        """Show About dialog with build time/date and environment info."""
        try:
            import datetime
            import json
            # Determine build info strategy:
            # 1) If build_info.json exists alongside the script, prefer it
            # 2) Else use file modification time of this module as build time
            build_time_str = None
            build_source = "File modification time"
            try:
                here = os.path.dirname(__file__)
                bi_path = os.path.join(here, "build_info.json")
                if os.path.exists(bi_path):
                    with open(bi_path, "r", encoding="utf-8") as f:
                        info = json.load(f)
                    ts = info.get("build_time")
                    if ts is not None:
                        try:
                            # Accept ISO string (UTC 'Z' suffix supported) or epoch seconds
                            if isinstance(ts, (int, float)):
                                dt = datetime.datetime.fromtimestamp(ts)
                            else:
                                s = str(ts)
                                # Handle 'Z' by converting to +00:00 for fromisoformat
                                if s.endswith('Z'):
                                    s = s[:-1] + '+00:00'
                                dt = datetime.datetime.fromisoformat(s)
                            # Convert to local timezone for display
                            try:
                                dt_local = dt.astimezone()
                            except Exception:
                                dt_local = dt
                            build_time_str = dt_local.strftime("%Y-%m-%d %H:%M:%S")
                            build_source = "build_info.json"
                        except Exception:
                            build_time_str = str(ts)
                            build_source = "build_info.json"
                    else:
                        build_source = "build_info.json (missing build_time)"
            except Exception:
                pass
            if not build_time_str:
                try:
                    mtime = os.path.getmtime(__file__)
                    dt = datetime.datetime.fromtimestamp(mtime)
                    build_time_str = dt.strftime("%Y-%m-%d %H:%M:%S")
                except Exception:
                    build_time_str = "Unknown"

            # Optional version
            version = getattr(self, "app_version", None) or "1.0"
            lines = [
                f"Timeline Editor",
                f"Version: {version}",
                f"Build Time: {build_time_str} ({build_source})",
                "",
                "All rights reserved. This program is copyright and owned by Nanuvation.",
                "Do not replicate or distribute without written permission.",
            ]
            msg = "\n".join(lines)
            try:
                messagebox.showinfo("About", msg)
            except Exception:
                # Fallback minimal dialog
                top = tk.Toplevel(self.root)
                top.title("About")
                ttk.Label(top, text=msg).pack(padx=12, pady=12)
                ttk.Button(top, text="Close", command=top.destroy).pack(pady=(0,10))
        except Exception:
            pass

    def _zoom_fit(self):
        """Zoom out to fit the full timeline/audio in view."""
        canvas_width = self.canvas.winfo_width()
        if canvas_width <= 0:
            # Canvas not realized yet; retry shortly
            try:
                self.root.after(200, self._zoom_fit)
            except Exception:
                pass
            return
        # Compute overall extent. If audio is loaded, fit strictly to audio duration.
        max_time = 0.0
        try:
            if getattr(self, 'audio_file', None) and float(getattr(self, 'audio_duration', 0.0)) > 0.0:
                max_time = float(self.audio_duration)
            else:
                # No audio: include events, MIDI, OSC, and SMPTE
                try:
                    if self.timeline_data:
                        max_time = max(max_time, max((evt.get("t", 0.0) for evt in self.timeline_data), default=0.0))
                except Exception:
                    pass
                try:
                    if self.midi_markers:
                        max_time = max(max_time, max(((m.get("t", 0.0) + float(m.get("duration", 0.1))) for m in self.midi_markers), default=0.0))
                except Exception:
                    pass
                try:
                    if self.osc_markers:
                        max_time = max(max_time, max((m.get("t", 0.0) for m in self.osc_markers), default=0.0))
                except Exception:
                    pass
                try:
                    if getattr(self, "smpte_markers", None):
                        max_time = max(max_time, max(((m.get("t", 0.0) + float(m.get("duration", 0.0))) for m in self.smpte_markers), default=0.0))
                except Exception:
                    pass
        except Exception:
            pass
        if max_time <= 0:
            self.zoom_level = 100
        else:
            # Leave a small margin so the line is visible
            usable_width = max(50, canvas_width - 60)
            new_zoom = usable_width / max_time
            new_zoom = max(0.5, min(400, new_zoom))
            self.zoom_level = new_zoom
        self.waveform_cached = False
        # Scroll to start and redraw
        try:
            self.canvas.xview_moveto(0)
        except Exception:
            pass
        try:
            self._update_canvas_view()
        except Exception:
            # If redraw fails due to timing, retry once shortly
            try:
                self.root.after(100, self._update_canvas_view)
            except Exception:
                pass

    def _request_zoom_fit(self, delay_ms=150):
        """Debounced request to run zoom-to-fit after UI settles.
        Schedules multiple attempts to be resilient to late layout changes.
        """
        try:
            # Ensure upcoming configure events will also trigger a fit
            try:
                self._fit_on_next_configure = True
            except Exception:
                pass
            # Cancel any pending fit
            if hasattr(self, "_zoom_fit_id") and self._zoom_fit_id:
                try:
                    self.root.after_cancel(self._zoom_fit_id)
                except Exception:
                    pass
                self._zoom_fit_id = None
            # Schedule immediate idle callback and two delayed retries
            try:
                self.root.after_idle(self._zoom_fit)
            except Exception:
                pass
            try:
                self._zoom_fit_id = self.root.after(max(1, int(delay_ms)), self._zoom_fit)
            except Exception:
                self._zoom_fit_id = None
            try:
                # Secondary retry to catch late resizes or scrollbar realizations
                self.root.after(max(1, int(delay_ms) + 250), self._zoom_fit)
            except Exception:
                pass
        except Exception:
            try:
                self._zoom_fit()
            except Exception:
                pass

    def _ensure_open_fit(self, checks_remaining=2, margin_px=60):
        """Safety net: if after open the content isn't fitted, fit now.
        Re-checks a couple of times to handle late layout or widget changes.
        """
        try:
            # Compute current content width in pixels at current zoom
            # Use audio duration when present, else max of events/markers
            max_time = 0.0
            if getattr(self, 'audio_file', None) and float(getattr(self, 'audio_duration', 0.0)) > 0.0:
                max_time = float(self.audio_duration)
            else:
                try:
                    if self.timeline_data:
                        max_time = max(max_time, max((evt.get('t', 0.0) for evt in self.timeline_data), default=0.0))
                except Exception:
                    pass
                try:
                    if self.midi_markers:
                        max_time = max(max_time, max(((m.get('t', 0.0) + float(m.get('duration', 0.1))) for m in self.midi_markers), default=0.0))
                except Exception:
                    pass
                try:
                    if self.osc_markers:
                        max_time = max(max_time, max((m.get('t', 0.0) for m in self.osc_markers), default=0.0))
                except Exception:
                    pass
            canvas_w = max(1, int(self.canvas.winfo_width()))
            content_px = int(max_time * max(1e-6, float(self.zoom_level)))
            # If content width deviates significantly from canvas width, refit
            if max_time > 0 and (content_px < (canvas_w - margin_px) or content_px > (canvas_w + margin_px)):
                try:
                    self._zoom_fit()
                except Exception:
                    pass
            elif checks_remaining <= 0:
                return
            # Schedule another check if requested
            if checks_remaining > 0:
                try:
                    self.root.after(250, lambda: self._ensure_open_fit(checks_remaining - 1, margin_px))
                except Exception:
                    pass
        except Exception:
            pass

    def _ensure_playhead_heartbeat(self):
        """Ensure a lightweight UI heartbeat updates the playhead visuals during playback."""
        try:
            if getattr(self, '_playhead_heartbeat_running', False):
                return
            self._playhead_heartbeat_running = True
            def _tick():
                try:
                    if not getattr(self, '_playhead_heartbeat_running', False):
                        return
                    if getattr(self, 'is_playing', False) or getattr(self, 'recording', False):
                        try:
                            if hasattr(self, 'playhead_label') and self.playhead_label:
                                self.playhead_label.config(text=self._format_time(self.playhead_pos))
                        except Exception:
                            pass
                        try:
                            self.canvas.delete("playhead")
                            x = self.playhead_pos * max(1e-6, self.zoom_level)
                            # Extend playhead to full content bottom
                            try:
                                lanes_bottom = max((b for (_t, b) in getattr(self, '_lane_layout', {}).values()), default=0)
                            except Exception:
                                lanes_bottom = 0
                            try:
                                sessions_bottom = max((b for (_x1, _x2, _t, b) in getattr(self, 'session_lane_bands', {}).values()), default=0)
                            except Exception:
                                sessions_bottom = 0
                            artnet_base = int(getattr(self, '_artnet_base_y', 0))
                            content_bottom = max(self.canvas.winfo_height(), lanes_bottom + 50, sessions_bottom + 80, artnet_base + 60)
                            self.canvas.create_line(x, 0, x, content_bottom, fill="red", width=2, tags="playhead")
                            # While recording, refresh the canvas to draw new session frames live
                            if getattr(self, 'recording', False):
                                try:
                                    self._update_canvas_view()
                                except Exception:
                                    pass
                        except Exception:
                            pass
                    try:
                        self.root.after(33, _tick)
                    except Exception:
                        self._playhead_heartbeat_running = False
                except Exception:
                    self._playhead_heartbeat_running = False
            try:
                self.root.after(33, _tick)
            except Exception:
                self._playhead_heartbeat_running = False
        except Exception:
            pass

    def _stop_playhead_heartbeat(self):
        """Stop the playhead heartbeat updater."""
        try:
            self._playhead_heartbeat_running = False
        except Exception:
            pass
    
    def _update_universe(self):
        """Update selected universe and debounce monitor refresh (no layout rebuild)."""
        try:
            self.selected_universe = int(self.universe_var.get())
        except Exception:
            self.selected_universe = 1
            self.universe_var.set("1")
        # Debounce updates briefly to avoid stutter on change
        try:
            import time as _t
            self._monitor_debounce_until = _t.time() + 0.5
        except Exception:
            self._monitor_debounce_until = None
        # Clear last values so next loop refreshes labels without layout rebuild
        self._last_dmx_values = {}
    
    def _on_canvas_click(self, event):
        """Handle canvas click to select frame or seek playhead."""
        # Don't process click if we're dragging
        if self.is_dragging:
            return
        
        # Convert event coordinates to canvas coordinates
        canvas_x = self.canvas.canvasx(event.x)
        canvas_y = self.canvas.canvasy(event.y)
        
        # Check for shift key - split session mode
        shift_down = False
        try:
            shift_down = bool(event.state & 0x0001)
        except Exception:
            shift_down = False
        
        if shift_down:
            # Find session at click position and split it
            lane_targets = getattr(self, 'session_bounds', {}) or getattr(self, 'session_lane_bands', {})
            if lane_targets:
                for s_id, (x1, x2, y1, y2) in lane_targets.items():
                    if x1 <= canvas_x <= x2 and y1 <= canvas_y <= y2:
                        # Check if click is within the actual frame bounds
                        fb = getattr(self, 'session_frame_bounds', {}).get(s_id)
                        if fb and fb[0] != float('inf') and fb[1] != float('-inf'):
                            fx1, fx2 = fb[0], fb[1]
                            if fx1 <= canvas_x <= fx2:
                                # Split session at this time
                                split_time = canvas_x / max(1e-6, self.zoom_level)
                                self._split_session(s_id, split_time)
                                return
            return

        # Check if clicking near loop handles to start dragging them
        if self.loop_enabled and self.loop_end > self.loop_start:
            loop_start_x = self.loop_start * self.zoom_level
            loop_end_x = self.loop_end * self.zoom_level
            # Dragging loop in
            if abs(canvas_x - loop_start_x) <= 8:
                self._dragging_loop_in = True
                try:
                    self.canvas.config(cursor="sb_h_double_arrow")
                except Exception:
                    pass
                return
            # Dragging loop out
            if abs(canvas_x - loop_end_x) <= 8:
                self._dragging_loop_out = True
                try:
                    self.canvas.config(cursor="sb_h_double_arrow")
                except Exception:
                    pass
                return
        
        # Check if clicking on a marker (within 15 pixels to make them easier to select)
        if self.markers:
            for marker in self.markers:
                marker_x = marker["t"] * self.zoom_level
                if abs(canvas_x - marker_x) <= 15:
                    # Select marker without moving playhead
                    try:
                        self.selected_marker_time = marker["t"]
                    except Exception:
                        pass
                    self.waveform_cached = False
                    self._update_canvas_view()
                    return

        # After marker hit-tests, allow playhead drag if near the line (within 10px)
        # Prioritize marker selection over playhead drag to avoid accidental seeking
        playhead_x = self.playhead_pos * self.zoom_level
        if abs(canvas_x - playhead_x) <= 10:
            self.dragging_playhead = True
            try:
                self.canvas.config(cursor="sb_h_double_arrow")
            except Exception:
                pass
            return
        
        # Utility: detect Ctrl modifier for immediate trigger
        ctrl_down = False
        try:
            ctrl_down = bool(event.state & 0x0004)
        except Exception:
            ctrl_down = False

        # Check if clicking on a MIDI marker
        if hasattr(self, 'midi_marker_boxes') and self.midi_marker_boxes:
            for idx, (x1, y1, x2, y2) in self.midi_marker_boxes.items():
                if x1 <= canvas_x <= x2 and y1 <= canvas_y <= y2:
                    if ctrl_down:
                        # Immediate send MIDI
                        try:
                            mk = self.midi_markers[idx]
                            self._send_midi_note(int(mk.get('note',60)), int(mk.get('velocity',100)), int(mk.get('channel',1)), float(mk.get('duration',0.1)))
                        except Exception:
                            pass
                        return
                    else:
                        # MIDI marker clicked - select it (do not move playhead)
                        self.selected_midi_marker = idx
                        self.selected_frame = None
                        self.selected_session = None
                        # Prepare for dragging horizontally: keep initial offset
                        try:
                            marker_t = float(self.midi_markers[idx]["t"]) if self.midi_markers[idx] else 0.0
                        except Exception:
                            marker_t = 0.0
                        self._midi_drag_dt = (canvas_x / self.zoom_level) - marker_t
                        self.drag_midi_index = idx
                        self._drag_midi_ref = self.midi_markers[idx]
                        try:
                            self.canvas.config(cursor="fleur")
                        except Exception:
                            pass
                        self.waveform_cached = False
                        self._update_canvas_view()
                        return

        # Check if clicking on an OSC marker
        if hasattr(self, 'osc_marker_boxes') and self.osc_marker_boxes:
            for idx, (x1, y1, x2, y2) in self.osc_marker_boxes.items():
                if x1 <= canvas_x <= x2 and y1 <= canvas_y <= y2:
                    if ctrl_down:
                        # Immediate send OSC
                        try:
                            mk = self.osc_markers[idx]
                            ip = str(mk.get('ip','127.0.0.1'))
                            port = int(mk.get('port',8000))
                            address = str(mk.get('address','/'))
                            args = mk.get('args', [])
                            self._send_osc(ip, port, address, args)
                        except Exception:
                            pass
                        return
                    else:
                        # OSC marker clicked - select it (do not move playhead)
                        self.selected_osc_marker = idx
                        try:
                            marker_t = float(self.osc_markers[idx].get("t", 0.0)) if self.osc_markers[idx] else 0.0
                        except Exception:
                            marker_t = 0.0
                        # Prepare for dragging horizontally
                        self._osc_drag_dt = (canvas_x / self.zoom_level) - marker_t
                        self.drag_osc_index = idx
                        self._drag_osc_ref = self.osc_markers[idx]
                        try:
                            self.canvas.config(cursor="fleur")
                        except Exception:
                            pass
                        self.selected_frame = None
                        self.selected_session = None
                        self.waveform_cached = False
                        self._update_canvas_view()
                        return

        # Check if clicking on a TTS marker
        if hasattr(self, 'tts_marker_boxes') and self.tts_marker_boxes:
            for idx, (x1, y1, x2, y2) in self.tts_marker_boxes.items():
                if x1 <= canvas_x <= x2 and y1 <= canvas_y <= y2:
                    if ctrl_down:
                        # Immediate play TTS
                        try:
                            self._play_tts(self.tts_markers[idx])
                        except Exception:
                            pass
                        return
                    else:
                        # Select TTS marker and prepare for horizontal drag
                        try:
                            self.selected_tts_marker = idx
                        except Exception:
                            pass
                        try:
                            marker_t = float(self.tts_markers[idx].get('t', 0.0)) if self.tts_markers[idx] else 0.0
                        except Exception:
                            marker_t = 0.0
                        self._tts_drag_dt = (canvas_x / max(1e-6, self.zoom_level)) - marker_t
                        self.drag_tts_index = idx
                        self._drag_tts_ref = self.tts_markers[idx]
                        try:
                            self.canvas.config(cursor="fleur")
                        except Exception:
                            pass
                        self.selected_frame = None
                        self.selected_session = None
                        self.waveform_cached = False
                        self._update_canvas_view()
                        return

        # Check if clicking on a SMPTE marker
        if hasattr(self, 'smpte_marker_boxes') and self.smpte_marker_boxes:
            for idx, (x1, y1, x2, y2) in self.smpte_marker_boxes.items():
                if x1 <= canvas_x <= x2 and y1 <= canvas_y <= y2:
                    # SMPTE marker clicked - select it (do not move playhead)
                    self.selected_smpte_marker = idx
                    # Detect resize if near right edge (within 8px)
                    edge_threshold = 8
                    if abs(canvas_x - x2) <= edge_threshold:
                        self._resizing_smpte = True
                        self.drag_smpte_index = idx
                        self._drag_smpte_ref = self.smpte_markers[idx]
                        try:
                            self.canvas.config(cursor="sb_h_double_arrow")
                        except Exception:
                            pass
                        return
                    # Otherwise prepare for dragging horizontally
                    try:
                        marker_t = float(self.smpte_markers[idx].get("t", 0.0)) if self.smpte_markers[idx] else 0.0
                    except Exception:
                        marker_t = 0.0
                    self._smpte_drag_dt = (canvas_x / self.zoom_level) - marker_t
                    self.drag_smpte_index = idx
                    self._drag_smpte_ref = self.smpte_markers[idx]
                    try:
                        self.canvas.config(cursor="fleur")
                    except Exception:
                        pass
                    self.selected_frame = None
                    self.selected_session = None
                    self.waveform_cached = False
                    self._update_canvas_view()
                    return
        
        # Check if clicking on a session lane (prefer full-width lane bands)
        # Prefer explicit padded session bounds for selection; fall back to lane bands
        lane_targets = getattr(self, 'session_bounds', {}) or getattr(self, 'session_lane_bands', {})
        # Also allow clicking on session label text to select
        try:
            for s_id, (lx1, ly1, lx2, ly2) in getattr(self, 'session_label_boxes', {}).items():
                if lx1 <= canvas_x <= lx2 and ly1 <= canvas_y <= ly2:
                    # Select session without moving playhead
                    self.selected_session = s_id
                    self.selected_frame = None
                    self._update_canvas_view()
                    return
        except Exception:
            pass
        if lane_targets:
            # Collect all lanes that contain the click, then choose best candidate
            candidates = []
            for s_id, (x1, x2, y1, y2) in lane_targets.items():
                if x1 <= canvas_x <= x2 and y1 <= canvas_y <= y2:
                    cy = (y1 + y2) / 2.0
                    # Prefer sessions whose frame X-range is nearest to the click X when bands overlap
                    fb = getattr(self, 'session_frame_bounds', {}).get(s_id)
                    if fb and fb[0] != float('inf') and fb[1] != float('-inf'):
                        fx1, fx2 = fb[0], fb[1]
                        # distance 0 if click within frame range; else min distance to range edges
                        if fx1 <= canvas_x <= fx2:
                            dx = 0.0
                        else:
                            dx = min(abs(canvas_x - fx1), abs(canvas_x - fx2))
                    else:
                        # No frames recorded yet: allow selection by vertical proximity only
                        dx = 0.0
                    candidates.append((dx, abs(cy - canvas_y), s_id, x1, x2, y1, y2))
            if candidates:
                # Sort by frame proximity first, then vertical proximity
                candidates.sort(key=lambda t: (t[0], t[1]))
                best_dx, _, s_id, x1, x2, y1, y2 = candidates[0]
                # Select the session and its lane on click without moving playhead
                self.selected_session = s_id
                try:
                    idx = (getattr(self, 'session_index_by_id', {}) or {}).get(s_id)
                    if idx is not None:
                        self.active_lane_index = int(idx)
                except Exception:
                    pass
                self.selected_frame = None
                self._dragging_session_id = s_id
                self._session_drag_start_x = canvas_x
                try:
                    debug_log(f"SESSION DRAG START: sid={s_id} at x={canvas_x:.1f} y={canvas_y:.1f}")
                except Exception:
                    pass
                # Snapshot original times for this session for incremental dragging
                try:
                    self._session_times_snapshot = [e.get('t', 0.0) for e in self.timeline_data if e.get('session', 1) == s_id]
                except Exception:
                    self._session_times_snapshot = None
                try:
                    self.canvas.config(cursor="sb_h_double_arrow")
                except Exception:
                    pass
                return
            # Debug: Log click coordinates and lane targets if no hit
            try:
                debug_log(f"SESSION CLICK MISS: x={canvas_x:.1f} y={canvas_y:.1f}")
                for s_id, (x1, x2, y1, y2) in lane_targets.items():
                    hit = (x1 <= canvas_x <= x2 and y1 <= canvas_y <= y2)
                    debug_log(f"  Lane {s_id}: x[{x1:.1f},{x2:.1f}] y[{y1:.1f},{y2:.1f}] hit={hit}")
            except Exception:
                pass

        # If clicking directly on an empty index lane band, activate that lane and seek playhead
        try:
            for idx, (x1i, x2i, y1i, y2i) in getattr(self, 'index_lane_bands', {}).items():
                if x1i <= canvas_x <= x2i and y1i <= canvas_y <= y2i:
                    self.active_lane_index = int(idx)
                    try:
                        debug_log(f"ACTIVE LANE SET: index={self.active_lane_index} by empty lane click")
                    except Exception:
                        pass
                    try:
                        self._show_status(f"Active Lane: {self.active_lane_index+1}")
                    except Exception:
                        pass
                    # Move playhead to click time when clicking a lane band
                    try:
                        self.playhead_pos = canvas_x / max(1e-6, self.zoom_level)
                    except Exception:
                        pass
                    self.waveform_cached = False
                    self._update_canvas_view()
                    return
        except Exception:
            pass

        # Check if clicking on a frame
        if self.timeline_data and self.frame_boxes:
            for frame_idx, (x1, y1, x2, y2) in self.frame_boxes.items():
                if x1 <= canvas_x <= x2 and y1 <= canvas_y <= y2:
                    # Frame clicked - select it
                    self.selected_frame = frame_idx
                    self.selected_session = None
                    self._update_canvas_view()
                    return
        
        # Not clicking on frame/marker - seek playhead
        self.playhead_pos = canvas_x / self.zoom_level
        self.selected_frame = None
        self.selected_session = None
        self._update_canvas_view()
    
    def _on_canvas_double_click(self, event):
        """Handle double-click to select entire session or open frame editor."""
        # Convert event coordinates to canvas coordinates
        canvas_x = self.canvas.canvasx(event.x)
        canvas_y = self.canvas.canvasy(event.y)
        
        # Check if double-clicking on a session label - open rename dialog
        try:
            for s_id, (lx1, ly1, lx2, ly2) in getattr(self, 'session_label_boxes', {}).items():
                if lx1 <= canvas_x <= lx2 and ly1 <= canvas_y <= ly2:
                    # Select and rename session
                    self.selected_session = s_id
                    self.selected_frame = None
                    self._rename_session()
                    return
        except Exception:
            pass
        
        # Check if double-clicking on a SMPTE marker - open editor (prioritize top lane)
        if hasattr(self, 'smpte_marker_boxes') and self.smpte_marker_boxes:
            for idx, (x1, y1, x2, y2) in self.smpte_marker_boxes.items():
                if x1 <= canvas_x <= x2 and y1 <= canvas_y <= y2:
                    try:
                        self.selected_smpte_marker = idx
                    except Exception:
                        pass
                    self._edit_smpte_marker(idx)
                    return
        # Fallback: if within SMPTE lane vertically, edit closest SMPTE marker to click/playhead
        try:
            if getattr(self, 'smpte_markers', []):
                # Recompute SMPTE lane bounds similarly to draw routine
                smpte_section_height = 60
                if self.audio_data:
                    waveform_height = min(100, self.canvas.winfo_height() // 3)
                    waveform_y_top = 30
                    waveform_y_bottom = waveform_y_top + waveform_height
                    smpte_section_top = waveform_y_bottom + 20
                else:
                    smpte_section_top = 100
                smpte_section_bottom = smpte_section_top + smpte_section_height
                if smpte_section_top <= canvas_y <= smpte_section_bottom:
                    # Pick closest by time to click X
                    click_t = canvas_x / max(1e-6, self.zoom_level)
                    closest_idx = min(range(len(self.smpte_markers)), key=lambda i: abs(self.smpte_markers[i].get('t',0.0) - click_t))
                    self.selected_smpte_marker = closest_idx
                    self._edit_smpte_marker(closest_idx)
                    return
        except Exception:
            pass

        # Prioritize Art-Net session double-click before other lanes
        if self.timeline_data and (getattr(self, 'session_lane_bands', {}) or getattr(self, 'session_bounds', {})):
            lane_targets = getattr(self, 'session_lane_bands', {}) or getattr(self, 'session_bounds', {})
            candidates = []
            for s_id, (x1, x2, y1, y2) in lane_targets.items():
                if x1 <= canvas_x <= x2 and y1 <= canvas_y <= y2:
                    cy = (y1 + y2) / 2.0
                    fb = getattr(self, 'session_frame_bounds', {}).get(s_id)
                    if fb and fb[0] != float('inf') and fb[1] != float('-inf'):
                        fx1, fx2 = fb[0], fb[1]
                        dx = 0.0 if (fx1 <= canvas_x <= fx2) else min(abs(canvas_x - fx1), abs(canvas_x - fx2))
                    else:
                        dx = 1e6
                    candidates.append((dx, abs(cy - canvas_y), s_id))
            if candidates:
                candidates.sort(key=lambda t: (t[0], t[1]))
                _, _, s_id = candidates[0]
                self.selected_session = s_id
                self.selected_frame = None
                try:
                    debug_log(f"SESSION DCLICK: sid={s_id} at x={canvas_x:.1f} y={canvas_y:.1f}")
                except Exception:
                    pass
                self._update_canvas_view()
                # Open rename dialog for Art-Net session on double-click
                try:
                    self._rename_session()
                except Exception:
                    pass
                return

        # Check if double-clicking on a MIDI marker - open editor
        if hasattr(self, 'midi_marker_boxes') and self.midi_marker_boxes:
            for idx, (x1, y1, x2, y2) in self.midi_marker_boxes.items():
                if x1 <= canvas_x <= x2 and y1 <= canvas_y <= y2:
                    # Open editor without moving playhead
                    try:
                        self.selected_midi_marker = idx
                    except Exception:
                        pass
                    self._edit_midi_marker(marker_idx=idx)
                    return

        # Fallback: if clicking within MIDI lane, edit the nearest marker by time
        try:
            if getattr(self, 'midi_markers', []):
                # Use computed layout bounds for MIDI lane instead of canvas bottom
                midi_top, midi_bottom = getattr(self, '_lane_layout', {}).get('midi', (None, None))
                if midi_top is not None and midi_bottom is not None and midi_top <= canvas_y <= midi_bottom:
                    click_t = canvas_x / max(1e-6, self.zoom_level)
                    def _midi_time(idx):
                        try:
                            return float(self.midi_markers[idx].get('t', 0.0))
                        except Exception:
                            return 0.0
                    closest_idx = min(range(len(self.midi_markers)), key=lambda i: abs(_midi_time(i) - click_t))
                    try:
                        self.selected_midi_marker = closest_idx
                    except Exception:
                        pass
                    self._edit_midi_marker(marker_idx=closest_idx)
                    return
        except Exception:
            pass

        # Check if double-clicking on a TTS marker - open editor
        if hasattr(self, 'tts_marker_boxes') and self.tts_marker_boxes:
            for idx, (x1, y1, x2, y2) in self.tts_marker_boxes.items():
                if x1 <= canvas_x <= x2 and y1 <= canvas_y <= y2:
                    try:
                        self.selected_tts_marker = idx
                    except Exception:
                        pass
                    self._edit_tts_marker(idx)
                    return

        # Check if double-clicking on an OSC marker - open editor
        if hasattr(self, 'osc_marker_boxes') and self.osc_marker_boxes:
            for idx, (x1, y1, x2, y2) in self.osc_marker_boxes.items():
                if x1 <= canvas_x <= x2 and y1 <= canvas_y <= y2:
                    # Open editor without moving playhead
                    self._edit_osc_marker(idx)
                    return

        # Check if double-clicking on a SMPTE marker - open editor
        if hasattr(self, 'smpte_marker_boxes') and self.smpte_marker_boxes:
            for idx, (x1, y1, x2, y2) in self.smpte_marker_boxes.items():
                if x1 <= canvas_x <= x2 and y1 <= canvas_y <= y2:
                    self._edit_smpte_marker(idx)
                    return
        
        
        # Check if double-clicking on a frame
        if self.timeline_data and self.frame_boxes:
            for frame_idx, (x1, y1, x2, y2) in self.frame_boxes.items():
                if x1 <= canvas_x <= x2 and y1 <= canvas_y <= y2:
                    # Open frame editor dialog
                    self._open_frame_editor(frame_idx)
                    return
    
    def _open_frame_editor(self, frame_idx):
        """Open a popup window to view and edit frame data."""
        if not (0 <= frame_idx < len(self.timeline_data)):
            return
        
        frame = self.timeline_data[frame_idx]
        
        # Create dialog window
        dialog = tk.Toplevel(self.root)
        dialog.title(f"Edit Frame {frame_idx}")
        dialog.geometry("500x400")
        dialog.resizable(True, True)
        
        # Frame info
        frame_info = tk.Frame(dialog, bg="gray20")
        frame_info.pack(fill=tk.BOTH, expand=False, padx=10, pady=10)
        
        tk.Label(frame_info, text=f"Frame Index: {frame_idx}", bg="gray20", fg="white").pack(anchor="w")
        tk.Label(frame_info, text=f"Time: {self._format_time(frame.get('t', 0))}", bg="gray20", fg="white").pack(anchor="w")
        tk.Label(frame_info, text=f"Universe: {frame.get('universe', 0)}", bg="gray20", fg="white").pack(anchor="w")
        tk.Label(frame_info, text=f"Opcode: {frame.get('opcode', 80)}", bg="gray20", fg="white").pack(anchor="w")
        
        # Editable fields
        edit_frame = tk.Frame(dialog, bg="gray30")
        edit_frame.pack(fill=tk.BOTH, expand=True, padx=10, pady=10)
        
        # Time field
        tk.Label(edit_frame, text="Time (seconds):", bg="gray30", fg="white").pack(anchor="w")
        time_var = tk.DoubleVar(value=frame.get('t', 0))
        time_entry = tk.Entry(edit_frame, textvariable=time_var, bg="gray40", fg="white", width=20)
        time_entry.pack(anchor="w", pady=5)
        
        # Universe field
        tk.Label(edit_frame, text="Universe:", bg="gray30", fg="white").pack(anchor="w")
        universe_var = tk.IntVar(value=frame.get('universe', 0))
        universe_entry = tk.Entry(edit_frame, textvariable=universe_var, bg="gray40", fg="white", width=20)
        universe_entry.pack(anchor="w", pady=5)
        
        # Opcode field
        tk.Label(edit_frame, text="Opcode:", bg="gray30", fg="white").pack(anchor="w")
        opcode_var = tk.IntVar(value=frame.get('opcode', 80))
        opcode_entry = tk.Entry(edit_frame, textvariable=opcode_var, bg="gray40", fg="white", width=20)
        opcode_entry.pack(anchor="w", pady=5)
        
        # Payload preview (read-only)
        tk.Label(edit_frame, text="Art-Net Payload (preview):", bg="gray30", fg="white").pack(anchor="w", pady=(10, 5))
        payload_text = tk.Text(edit_frame, bg="gray40", fg="cyan", height=8, width=60, wrap=tk.WORD)
        payload_text.pack(fill=tk.BOTH, expand=True, pady=5)
        
        payload = frame.get('payload', '')
        if payload:
            # Show hex preview of first 64 bytes
            try:
                decoded = base64.b64decode(payload)
                hex_preview = ' '.join(f'{b:02x}' for b in decoded[:64])
                payload_text.insert(tk.END, f"Hex: {hex_preview}...\n\nLength: {len(decoded)} bytes")
            except:
                payload_text.insert(tk.END, f"Base64: {payload[:100]}...")
        payload_text.config(state=tk.DISABLED)
        
        # Button frame
        button_frame = tk.Frame(dialog, bg="gray20")
        button_frame.pack(fill=tk.X, padx=10, pady=10)
        
        def save_changes():
            try:
                frame['t'] = time_var.get()
                frame['universe'] = universe_var.get()
                frame['opcode'] = opcode_var.get()
                self.waveform_cached = False
                self._update_canvas_view()
                messagebox.showinfo("Saved", "Frame updated successfully")
                dialog.destroy()
            except Exception as e:
                messagebox.showerror("Error", f"Failed to save: {str(e)}")
        
        tk.Button(button_frame, text="Save", command=save_changes, bg="lime", fg="black", width=15).pack(side=tk.LEFT, padx=5)
        tk.Button(button_frame, text="Cancel", command=dialog.destroy, bg="orange", fg="black", width=15).pack(side=tk.LEFT, padx=5)
    
    def _on_canvas_right_click(self, event):
        """Handle right-click to delete selected frame or session."""
        # Convert event coordinates to canvas coordinates
        canvas_x = self.canvas.canvasx(event.x)
        canvas_y = self.canvas.canvasy(event.y)

        # Context menu for markers (SMPTE/OSC/MIDI)
        try:
            # Check SMPTE marker hit first (top lane)
            if hasattr(self, 'smpte_marker_boxes') and self.smpte_marker_boxes:
                for idx, (x1, y1, x2, y2) in self.smpte_marker_boxes.items():
                    if x1 <= canvas_x <= x2 and y1 <= canvas_y <= y2:
                        self.selected_smpte_marker = idx
                        menu = tk.Menu(self.root, tearoff=0)
                        menu.add_command(label="Edit SMPTE Marker", command=lambda i=idx: self._edit_smpte_marker(i))
                        menu.add_command(label="Delete SMPTE Marker", command=lambda i=idx: self._delete_smpte_marker(i))
                        try:
                            menu.tk_popup(self.root.winfo_pointerx(), self.root.winfo_pointery())
                        finally:
                            menu.grab_release()
                        return
            # Check TTS marker hit
            if hasattr(self, 'tts_marker_boxes') and self.tts_marker_boxes:
                for idx, (x1, y1, x2, y2) in self.tts_marker_boxes.items():
                    if x1 <= canvas_x <= x2 and y1 <= canvas_y <= y2:
                        # Edit / Delete menu for TTS
                        menu = tk.Menu(self.root, tearoff=0)
                        menu.add_command(label="Edit TTS Marker", command=lambda i=idx: self._edit_tts_marker(i))
                        menu.add_command(label="Delete TTS Marker", command=lambda i=idx: self._delete_tts_marker(i))
                        menu.add_separator()
                        # Play TTS immediately
                        try:
                            menu.add_command(label="Play TTS Now", command=lambda i=idx: self._play_tts(self.tts_markers[i]))
                        except Exception:
                            pass
                        menu.add_separator()
                        menu.add_command(label="Copy Marker", command=self._copy_selected_marker)
                        menu.add_command(label="Paste Marker at Playhead", command=self._paste_marker_at_playhead)
                        try:
                            menu.tk_popup(self.root.winfo_pointerx(), self.root.winfo_pointery())
                        finally:
                            menu.grab_release()
                        return
            # Check OSC marker hit first
            if hasattr(self, 'osc_marker_boxes') and self.osc_marker_boxes:
                for idx, (x1, y1, x2, y2) in self.osc_marker_boxes.items():
                    if x1 <= canvas_x <= x2 and y1 <= canvas_y <= y2:
                        self.selected_osc_marker = idx
                        menu = tk.Menu(self.root, tearoff=0)
                        menu.add_command(label="Edit OSC Marker", command=lambda i=idx: self._edit_osc_marker(i))
                        menu.add_command(label="Delete OSC Marker", command=lambda i=idx: self._delete_osc_marker(i))
                        menu.add_separator()
                        # Send OSC immediately using marker params
                        try:
                            def _send_selected_osc(i=idx):
                                try:
                                    mk = self.osc_markers[i]
                                    ip = str(mk.get('ip', '127.0.0.1'))
                                    port = int(mk.get('port', 8000))
                                    address = str(mk.get('address', '/'))
                                    args = mk.get('args', [])
                                    self._send_osc(ip, port, address, args)
                                except Exception:
                                    pass
                            menu.add_command(label="Send OSC Now", command=_send_selected_osc)
                        except Exception:
                            pass
                        menu.add_separator()
                        menu.add_command(label="Copy Marker", command=self._copy_selected_marker)
                        menu.add_command(label="Paste Marker at Playhead", command=self._paste_marker_at_playhead)
                        try:
                            menu.tk_popup(self.root.winfo_pointerx(), self.root.winfo_pointery())
                        finally:
                            menu.grab_release()
                        return
            # Check MIDI marker hit
            if hasattr(self, 'midi_marker_boxes') and self.midi_marker_boxes:
                for idx, (x1, y1, x2, y2) in self.midi_marker_boxes.items():
                    if x1 <= canvas_x <= x2 and y1 <= canvas_y <= y2:
                        self.selected_midi_marker = idx
                        menu = tk.Menu(self.root, tearoff=0)
                        menu.add_command(label="Edit MIDI Marker", command=self._edit_midi_marker)
                        menu.add_command(label="Delete MIDI Marker", command=lambda: self._delete_selected_midi_marker())
                        menu.add_separator()
                        # Play MIDI immediately using marker params
                        try:
                            def _play_selected_midi(i=idx):
                                try:
                                    mk = self.midi_markers[i]
                                    note = int(mk.get('note', 60))
                                    velocity = int(mk.get('velocity', 100))
                                    channel = int(mk.get('channel', 1))
                                    duration = float(mk.get('duration', 0.1))
                                    self._send_midi_note(note, velocity, channel, duration)
                                except Exception:
                                    pass
                            menu.add_command(label="Play MIDI Now", command=_play_selected_midi)
                        except Exception:
                            pass
                        menu.add_separator()
                        menu.add_command(label="Copy Marker", command=self._copy_selected_marker)
                        menu.add_command(label="Paste Marker at Playhead", command=self._paste_marker_at_playhead)
                        try:
                            menu.tk_popup(self.root.winfo_pointerx(), self.root.winfo_pointery())
                        finally:
                            menu.grab_release()
                        return
            # Fallback: right-click inside SMPTE lane opens menu for closest marker
            try:
                if getattr(self, 'smpte_markers', []):
                    smpte_section_height = 60
                    if self.audio_data:
                        waveform_height = min(100, self.canvas.winfo_height() // 3)
                        waveform_y_top = 30
                        waveform_y_bottom = waveform_y_top + waveform_height
                        smpte_section_top = waveform_y_bottom + 20
                    else:
                        smpte_section_top = 100
                    smpte_section_bottom = smpte_section_top + smpte_section_height
                    if smpte_section_top <= canvas_y <= smpte_section_bottom:
                        click_t = canvas_x / max(1e-6, self.zoom_level)
                        closest_idx = min(range(len(self.smpte_markers)), key=lambda i: abs(self.smpte_markers[i].get('t',0.0) - click_t))
                        self.selected_smpte_marker = closest_idx
                        menu = tk.Menu(self.root, tearoff=0)
                        menu.add_command(label="Edit SMPTE Marker", command=lambda i=closest_idx: self._edit_smpte_marker(i))
                        menu.add_command(label="Delete SMPTE Marker", command=lambda i=closest_idx: self._delete_smpte_marker(i))
                        try:
                            menu.tk_popup(self.root.winfo_pointerx(), self.root.winfo_pointery())
                        finally:
                            menu.grab_release()
                        return
            except Exception:
                pass
            # Check MIDI marker hit
        except Exception:
            pass

        # If right-clicking on an OSC marker, delete it
        if hasattr(self, 'osc_marker_boxes') and self.osc_marker_boxes:
            for idx, (x1, y1, x2, y2) in self.osc_marker_boxes.items():
                if x1 <= canvas_x <= x2 and y1 <= canvas_y <= y2:
                    if 0 <= idx < len(self.osc_markers):
                        try:
                            self._save_undo_state()
                        except Exception:
                            pass
                        self.osc_markers.pop(idx)
                        self.selected_osc_marker = None
                        self.waveform_cached = False
                        self._update_canvas_view()
                        return

        # If right-clicking on a TTS marker, delete it
        if hasattr(self, 'tts_marker_boxes') and self.tts_marker_boxes:
            for idx, (x1, y1, x2, y2) in self.tts_marker_boxes.items():
                if x1 <= canvas_x <= x2 and y1 <= canvas_y <= y2:
                    if 0 <= idx < len(self.tts_markers):
                        try:
                            self._save_undo_state()
                        except Exception:
                            pass
                        self.tts_markers.pop(idx)
                        self.waveform_cached = False
                        self._update_canvas_view()
                        return

        # Session context menu: edit name or delete session + copy/paste
        if self.timeline_data and getattr(self, "session_bounds", {}):
            for s_id, (x1, x2, y1, y2) in self.session_bounds.items():
                if x1 <= canvas_x <= x2 and y1 <= canvas_y <= y2:
                    self.selected_session = s_id
                    menu = tk.Menu(self.root, tearoff=0)
                    menu.add_command(label="Edit Session Name", command=self._rename_session)
                    # copy/paste for sessions
                    menu.add_separator()
                    menu.add_command(label="Copy Session", command=self._copy_selected_marker)
                    menu.add_command(label="Paste Session at Playhead", command=self._paste_marker_at_playhead)
                    def _delete_session():
                        try:
                            self._save_undo_state()
                        except Exception:
                            pass
                        # Convert adopters of this session's lane to explicit index assignments
                        try:
                            adopters = [sid for sid, tgt in getattr(self, 'session_lane_assignments', {}).items() if tgt == s_id]
                        except Exception:
                            adopters = []
                        try:
                            bands = getattr(self, 'session_lane_bands', {}) or getattr(self, 'session_bounds', {})
                            idx_bands = getattr(self, 'index_lane_bands', {}) or {}
                            for a_sid in adopters:
                                x1, x2, y1, y2 = bands.get(a_sid, (None, None, None, None))
                                if None in (y1, y2):
                                    continue
                                cy = (y1 + y2) / 2.0
                                if idx_bands:
                                    nearest_idx = min(idx_bands.keys(), key=lambda i: abs(((idx_bands[i][2] + idx_bands[i][3]) / 2.0) - cy))
                                    if not hasattr(self, 'session_lane_index_assignments'):
                                        self.session_lane_index_assignments = {}
                                    self.session_lane_index_assignments[int(a_sid)] = int(nearest_idx)
                                try:
                                    del self.session_lane_assignments[a_sid]
                                except Exception:
                                    pass
                        except Exception:
                            pass
                        # Remove any lane assignments for the deleted session
                        try:
                            if hasattr(self, 'session_lane_assignments') and s_id in self.session_lane_assignments:
                                del self.session_lane_assignments[s_id]
                        except Exception:
                            pass
                        try:
                            if hasattr(self, 'session_lane_index_assignments') and s_id in self.session_lane_index_assignments:
                                del self.session_lane_index_assignments[s_id]
                        except Exception:
                            pass
                        # Delete timeline events for this session
                        self.timeline_data = [e for e in self.timeline_data if e.get("session", 1) != s_id]
                        try:
                            if s_id in self.session_names:
                                del self.session_names[s_id]
                        except Exception:
                            pass
                        self.selected_session = None
                        self.selected_frame = None
                        self.waveform_cached = False
                        self._update_canvas_view()
                    menu.add_command(label="Delete Session", command=_delete_session)
                    try:
                        menu.tk_popup(self.root.winfo_pointerx(), self.root.winfo_pointery())
                    finally:
                        menu.grab_release()
                    return

    def _split_session(self, session_id, split_time):
        """Split a session into two at the given time."""
        try:
            # Save undo state
            self._save_undo_state()
            
            # Find all events in this session
            session_events = [e for e in self.timeline_data if e.get('session', 1) == session_id]
            if not session_events:
                return
            
            # Find events before and after split point
            before = [e for e in session_events if e.get('t', 0) < split_time]
            after = [e for e in session_events if e.get('t', 0) >= split_time]
            
            if not before or not after:
                # Nothing to split - all events on one side
                try:
                    messagebox.showinfo("Split Session", "Split point must be within the session's time range.")
                except Exception:
                    pass
                return
            
            # Create new session ID for the second half
            new_session_id = max(e.get('session', 1) for e in self.timeline_data) + 1
            
            # Update events after split to new session
            for e in after:
                e['session'] = new_session_id
            
            # Copy session name with suffix
            old_name = self.session_names.get(session_id, f"Session {session_id}")
            self.session_names[new_session_id] = f"{old_name} (Split)"
            
            # Assign new session to same lane as original
            if hasattr(self, 'session_lane_index_assignments'):
                lane_idx = self.session_lane_index_assignments.get(session_id)
                if lane_idx is not None:
                    self.session_lane_index_assignments[new_session_id] = lane_idx
            
            # Set priority for new session
            if hasattr(self, 'session_priorities'):
                self.session_priorities[new_session_id] = new_session_id
            
            try:
                debug_log(f"SPLIT SESSION: sid={session_id} at t={split_time:.3f} -> new_sid={new_session_id}")
            except Exception:
                pass
            
            # Update display
            self.waveform_cached = False
            self._update_canvas_view()
            self._show_status(f"Split session {session_id} at {self._format_time(split_time)}")
            
        except Exception as e:
            try:
                messagebox.showerror("Split Error", f"Failed to split session: {e}")
            except Exception:
                pass
    
    def _on_delete_key(self, event=None):
        """Handle Delete key to remove selected session, frame, MIDI, OSC, or SMPTE marker."""
        # Check if SMPTE marker is selected
        try:
            if getattr(self, 'selected_smpte_marker', None) is not None and 0 <= self.selected_smpte_marker < len(getattr(self, 'smpte_markers', [])):
                self._delete_smpte_marker(self.selected_smpte_marker)
                return
        except Exception:
            pass
        # Check if OSC marker is selected
        if self.selected_osc_marker is not None and 0 <= self.selected_osc_marker < len(self.osc_markers):
            try:
                self._save_undo_state()
            except Exception:
                pass
            self.osc_markers.pop(self.selected_osc_marker)
            self.selected_osc_marker = None
            self.waveform_cached = False
            self._update_canvas_view()
            return
        # Check if MIDI marker is selected
        if self.selected_midi_marker is not None and 0 <= self.selected_midi_marker < len(self.midi_markers):
            self._save_undo_state()
            self.midi_markers.pop(self.selected_midi_marker)
            self.selected_midi_marker = None
            self.waveform_cached = False
            self._update_canvas_view()
            return
        # Check if TTS marker is selected
        try:
            if getattr(self, 'selected_tts_marker', None) is not None and 0 <= self.selected_tts_marker < len(self.tts_markers):
                self._save_undo_state()
                self.tts_markers.pop(self.selected_tts_marker)
                self.selected_tts_marker = None
                self.waveform_cached = False
                self._update_canvas_view()
                return
        except Exception:
            pass
        
        if self.timeline_data:
            if self.selected_session is not None:
                # Save undo state before deletion
                self._save_undo_state()
                s_id = self.selected_session
                # Preserve lane positions for sessions adopting this lane by converting to explicit indices
                try:
                    adopters = [sid for sid, tgt in getattr(self, 'session_lane_assignments', {}).items() if tgt == s_id]
                except Exception:
                    adopters = []
                try:
                    # Compute nearest index band for each adopter using current visual bands
                    for a_sid in adopters:
                        # Find current vertical center for adopter
                        bands = getattr(self, 'session_lane_bands', {}) or getattr(self, 'session_bounds', {})
                        x1, x2, y1, y2 = bands.get(a_sid, (None, None, None, None))
                        if None in (y1, y2):
                            continue
                        cy = (y1 + y2) / 2.0
                        # Choose nearest index lane band
                        idx_bands = getattr(self, 'index_lane_bands', {}) or {}
                        if idx_bands:
                            nearest_idx = min(idx_bands.keys(), key=lambda i: abs(((idx_bands[i][2] + idx_bands[i][3]) / 2.0) - cy))
                            if not hasattr(self, 'session_lane_index_assignments'):
                                self.session_lane_index_assignments = {}
                            self.session_lane_index_assignments[int(a_sid)] = int(nearest_idx)
                        # Remove adoption mapping
                        try:
                            del self.session_lane_assignments[a_sid]
                        except Exception:
                            pass
                except Exception:
                    pass
                # Remove lane assignments for the deleted session itself
                try:
                    if hasattr(self, 'session_lane_assignments') and s_id in self.session_lane_assignments:
                        del self.session_lane_assignments[s_id]
                except Exception:
                    pass
                try:
                    if hasattr(self, 'session_lane_index_assignments') and s_id in self.session_lane_index_assignments:
                        del self.session_lane_index_assignments[s_id]
                except Exception:
                    pass
                # Defensive: normalize session id comparison to avoid accidental multi-session deletion
                def _eq_session(evt_session, sid):
                    try:
                        return int(evt_session) == int(sid)
                    except Exception:
                        return str(evt_session) == str(sid)
                try:
                    before = len(self.timeline_data)
                except Exception:
                    before = None
                self.timeline_data = [e for e in self.timeline_data if not _eq_session(e.get("session", 1), s_id)]
                # Also remove stored name for the deleted session
                try:
                    if s_id in self.session_names:
                        del self.session_names[s_id]
                except Exception:
                    pass
                try:
                    removed = (before - len(self.timeline_data)) if before is not None else None
                    debug_log(f"SESSION DELETE: sid={s_id} removed={removed}")
                except Exception:
                    pass
                self.selected_session = None
                self.selected_frame = None
                self.waveform_cached = False
                self._update_canvas_view()
                return
            if self.selected_frame is not None and 0 <= self.selected_frame < len(self.timeline_data):
                # Save undo state before deletion
                self._save_undo_state()
                self.timeline_data.pop(self.selected_frame)
                self.selected_frame = None
                self.waveform_cached = False
                self._update_canvas_view()
        
        # Note: deletion via mouse position is handled in mouse event handlers.

    def _delete_osc_marker(self, idx: int):
        try:
            if 0 <= idx < len(self.osc_markers):
                self._save_undo_state()
                self.osc_markers.pop(idx)
                if self.selected_osc_marker == idx:
                    self.selected_osc_marker = None
                self.waveform_cached = False
                self._update_canvas_view()
        except Exception:
            pass

    def _delete_selected_midi_marker(self):
        try:
            if self.selected_midi_marker is not None and 0 <= self.selected_midi_marker < len(self.midi_markers):
                self._save_undo_state()
                self.midi_markers.pop(self.selected_midi_marker)
                self.selected_midi_marker = None
                self.waveform_cached = False
                self._update_canvas_view()
        except Exception:
            pass

    # Generic marker copy/paste helpers
    def _copy_selected_marker(self):
        """Copy the currently selected marker (MIDI/OSC/TTS/SMPTE) to clipboard."""
        # Sessions first: if a session is selected, copy its events and metadata
        try:
            if getattr(self, 'selected_session', None) is not None and (self.timeline_data or []):
                s_id = int(self.selected_session)
                events = [e.copy() for e in self.timeline_data if int(e.get('session', 1)) == s_id]
                if events:
                    name = self.session_names.get(s_id)
                    lane_index = None
                    lane_assign = None
                    try:
                        if hasattr(self, 'session_lane_index_assignments') and s_id in self.session_lane_index_assignments:
                            lane_index = int(self.session_lane_index_assignments.get(s_id))
                    except Exception:
                        lane_index = None
                    try:
                        if hasattr(self, 'session_lane_assignments') and s_id in self.session_lane_assignments:
                            lane_assign = int(self.session_lane_assignments.get(s_id))
                    except Exception:
                        lane_assign = None
                    # Determine base time for alignment on paste
                    try:
                        base_t = min([float(e.get('t', 0.0)) for e in events])
                    except Exception:
                        base_t = 0.0
                    self._marker_clipboard = ("session", {"events": events, "name": name, "lane_index": lane_index, "lane_assign": lane_assign, "base_t": base_t})
                    self._show_status("Copied Art-Net session")
                    return
        except Exception:
            pass
        try:
            if self.selected_midi_marker is not None and 0 <= self.selected_midi_marker < len(self.midi_markers):
                self._marker_clipboard = ("midi", self.midi_markers[self.selected_midi_marker].copy())
                self._show_status("Copied MIDI marker")
                return
        except Exception:
            pass
        try:
            if getattr(self, 'selected_osc_marker', None) is not None and 0 <= self.selected_osc_marker < len(self.osc_markers):
                self._marker_clipboard = ("osc", self.osc_markers[self.selected_osc_marker].copy())
                self._show_status("Copied OSC marker")
                return
        except Exception:
            pass
        try:
            if getattr(self, 'selected_tts_marker', None) is not None and 0 <= self.selected_tts_marker < len(self.tts_markers):
                self._marker_clipboard = ("tts", self.tts_markers[self.selected_tts_marker].copy())
                self._show_status("Copied TTS marker")
                return
        except Exception:
            pass
        try:
            if getattr(self, 'selected_smpte_marker', None) is not None and 0 <= self.selected_smpte_marker < len(self.smpte_markers):
                self._marker_clipboard = ("smpte", self.smpte_markers[self.selected_smpte_marker].copy())
                self._show_status("Copied SMPTE marker")
                return
        except Exception:
            pass

    def _paste_marker_at_playhead(self):
        """Paste the copied marker at current playhead time."""
        try:
            if not self._marker_clipboard:
                return
            kind, marker = self._marker_clipboard
            new_marker = marker.copy()
            new_marker['t'] = float(self.playhead_pos)
            self._save_undo_state()
            if kind == 'session':
                # Create a new session id and paste events aligned so earliest time hits playhead
                try:
                    max_session = max([int(e.get('session', 1)) for e in (self.timeline_data or [])] or [0])
                except Exception:
                    max_session = 0
                new_sid = int(max_session) + 1
                base_t = float(marker.get('base_t', 0.0))
                shift = float(self.playhead_pos) - base_t
                # Ensure timeline list exists
                if not hasattr(self, 'timeline_data') or self.timeline_data is None:
                    self.timeline_data = []
                # Insert copied events with time shift and new session id
                for e in marker.get('events', []):
                    ev = e.copy()
                    try:
                        ev['t'] = float(ev.get('t', 0.0)) + shift
                    except Exception:
                        ev['t'] = float(self.playhead_pos)
                    ev['session'] = new_sid
                    self.timeline_data.append(ev)
                # Copy session name if present
                try:
                    nm = marker.get('name')
                    if nm:
                        self.session_names[new_sid] = nm
                except Exception:
                    pass
                # Assign lane: prefer active lane; else preserve original lane index if known
                try:
                    if getattr(self, 'active_lane_index', None) is not None:
                        if not hasattr(self, 'session_lane_index_assignments'):
                            self.session_lane_index_assignments = {}
                        self.session_lane_index_assignments[new_sid] = int(self.active_lane_index)
                    else:
                        li = marker.get('lane_index')
                        if li is not None:
                            if not hasattr(self, 'session_lane_index_assignments'):
                                self.session_lane_index_assignments = {}
                            self.session_lane_index_assignments[new_sid] = int(li)
                except Exception:
                    pass
                # Default priority: place new session id at its own priority value
                try:
                    self.session_priorities[new_sid] = new_sid
                except Exception:
                    pass
                # Select the newly pasted session and refresh
                self.selected_session = new_sid
                self.selected_frame = None
                self.waveform_cached = False
                self._update_canvas_view()
                self._show_status("Pasted Art-Net session")
                return
            elif kind == 'midi':
                self.midi_markers.append(new_marker)
                self.midi_markers.sort(key=lambda m: m.get('t', 0.0))
                self._show_status("Pasted MIDI marker")
            elif kind == 'osc':
                if not hasattr(self, 'osc_markers') or self.osc_markers is None:
                    self.osc_markers = []
                self.osc_markers.append(new_marker)
                self.osc_markers.sort(key=lambda m: m.get('t', 0.0))
                self._show_status("Pasted OSC marker")
            elif kind == 'tts':
                if not hasattr(self, 'tts_markers') or self.tts_markers is None:
                    self.tts_markers = []
                self.tts_markers.append(new_marker)
                self.tts_markers.sort(key=lambda m: m.get('t', 0.0))
                self._show_status("Pasted TTS marker")
            elif kind == 'smpte':
                if not hasattr(self, 'smpte_markers') or self.smpte_markers is None:
                    self.smpte_markers = []
                self.smpte_markers.append(new_marker)
                self.smpte_markers.sort(key=lambda m: m.get('t', 0.0))
                self._show_status("Pasted SMPTE marker")
            self.waveform_cached = False
            self._update_canvas_view()
        except Exception:
            pass

    def _ensure_osc_tooltip(self):
        try:
            if getattr(self, '_osc_tooltip', None) is None:
                tip = tk.Toplevel(self.root)
                tip.overrideredirect(True)
                tip.withdraw()
                tip.configure(bg="#000000")
                lbl = tk.Label(tip, text="", bg="#000000", fg="#ffffff", font=("Arial", 8))
                lbl.pack(padx=6, pady=4)
                self._osc_tooltip = tip
                self._osc_tooltip_label = lbl
        except Exception:
            pass

    def _hide_osc_tooltip(self):
        try:
            if getattr(self, '_osc_tooltip', None):
                self._osc_tooltip.withdraw()
        except Exception:
            pass

    def _show_osc_tooltip(self, x: int, y: int, text: str):
        try:
            self._ensure_osc_tooltip()
            if getattr(self, '_osc_tooltip_label', None):
                self._osc_tooltip_label.config(text=text)
            if getattr(self, '_osc_tooltip', None):
                # Position near cursor
                self._osc_tooltip.geometry(f"+{x+12}+{y+12}")
                self._osc_tooltip.deiconify()
        except Exception:
            pass
    
    def _on_canvas_motion(self, event):
        """Handle mouse motion to update cursor based on shift key state."""
        try:
            # Check for shift key
            shift_down = bool(event.state & 0x0001)
            
            if shift_down:
                # In split mode - show vertical line cursor
                canvas_x = self.canvas.canvasx(event.x)
                canvas_y = self.canvas.canvasy(event.y)
                
                # Check if over a session
                over_session = False
                lane_targets = getattr(self, 'session_bounds', {}) or getattr(self, 'session_lane_bands', {})
                if lane_targets:
                    for s_id, (x1, x2, y1, y2) in lane_targets.items():
                        if x1 <= canvas_x <= x2 and y1 <= canvas_y <= y2:
                            fb = getattr(self, 'session_frame_bounds', {}).get(s_id)
                            if fb and fb[0] != float('inf') and fb[1] != float('-inf'):
                                fx1, fx2 = fb[0], fb[1]
                                if fx1 <= canvas_x <= fx2:
                                    over_session = True
                                    break
                
                if over_session:
                    self.canvas.config(cursor="sb_v_double_arrow")
                else:
                    self.canvas.config(cursor="crosshair")
            else:
                # Normal mode - restore default cursor if not dragging
                if not self.dragging_playhead and not self._dragging_session_id:
                    self.canvas.config(cursor="crosshair")
        except Exception:
            pass
    
    def _on_canvas_drag(self, event):
        """Handle canvas drag to create zoom selection box or drag playhead."""
        # Hide tooltip while dragging
        self._hide_osc_tooltip()
        # Handle playhead dragging
        if self.dragging_playhead:
            canvas_x = self.canvas.canvasx(event.x)
            self.playhead_pos = max(0, canvas_x / self.zoom_level)
            # Delete old playhead and redraw at new position without full canvas redraw
            self.canvas.delete("playhead")
            canvas_height = self.canvas.winfo_height()
            playhead_x = self.playhead_pos * self.zoom_level
            try:
                lanes_bottom = max((b for (_t, b) in getattr(self, '_lane_layout', {}).values()), default=0)
            except Exception:
                lanes_bottom = 0
            try:
                sessions_bottom = max((b for (_x1, _x2, _t, b) in getattr(self, 'session_lane_bands', {}).values()), default=0)
            except Exception:
                sessions_bottom = 0
            artnet_base = int(getattr(self, '_artnet_base_y', 0))
            content_bottom = max(canvas_height, lanes_bottom + 50, sessions_bottom + 80, artnet_base + 60)
            self.canvas.create_line(playhead_x, 0, playhead_x, content_bottom, fill="red", width=2, tags="playhead")
            self.playhead_label.config(text=self._format_time(self.playhead_pos))
            try:
                if hasattr(self, "monitor_timecode_label") and self.monitor_timecode_label:
                    self.monitor_timecode_label.config(text=self._format_time(self.playhead_pos))
            except Exception:
                pass
            # Seek video while dragging for preview
            if self._video_player and self.video_file:
                try:
                    self._video_player.seek(self.playhead_pos)
                except Exception:
                    pass
            return

        # Handle session dragging to shift all frames; track vertical hover for re-lane
        if self._dragging_session_id is not None and self._session_drag_start_x is not None:
            try:
                cur_x = self.canvas.canvasx(event.x)
                delta_px = cur_x - float(self._session_drag_start_x)
                delta_t = delta_px / float(self.zoom_level if self.zoom_level else 1.0)
            except Exception:
                delta_t = 0.0
            # Apply delta to all frames in the session (non-destructive for others)
            try:
                sid = self._dragging_session_id
                idx = 0
                for e in self.timeline_data:
                    if e.get('session', 1) == sid:
                        try:
                            original_t = self._session_times_snapshot[idx] if self._session_times_snapshot and idx < len(self._session_times_snapshot) else e.get('t', 0.0)
                        except Exception:
                            original_t = e.get('t', 0.0)
                        new_t = max(0.0, float(original_t) + float(delta_t))
                        e['t'] = new_t
                        idx += 1
            except Exception:
                pass
            # Do not move playhead during session drag
            self.waveform_cached = False
            self._update_canvas_view()
            # Track vertical hover target to support re-lane on drop
            try:
                canvas_y = self.canvas.canvasy(event.y)
                # Compute hover candidates across session lane bands and index lanes, choose nearest by center
                hover_target = None
                candidates = []
                lane_targets = getattr(self, 'session_lane_bands', {}) or getattr(self, 'session_bounds', {})
                for ts_id, (x1, x2, y1, y2) in lane_targets.items():
                    if y1 <= canvas_y <= y2:
                        cy = (y1 + y2) / 2.0
                        candidates.append(('session', ts_id, abs(cy - canvas_y)))
                for idx, (x1i, x2i, y1i, y2i) in getattr(self, 'index_lane_bands', {}).items():
                    if y1i <= canvas_y <= y2i:
                        cy = (y1i + y2i) / 2.0
                        candidates.append(('lane_index', idx, abs(cy - canvas_y)))
                if candidates:
                    # Prefer closest by vertical distance; break ties by preferring explicit lane_index to ease dropping into empty lanes
                    candidates.sort(key=lambda t: (t[2], 0 if t[0] == 'lane_index' else 1))
                    kind, ident, _ = candidates[0]
                    hover_target = (kind, ident) if kind == 'lane_index' else ident
                self._session_hover_target = hover_target
                # Remember last concrete hover lane to bias selection on release
                try:
                    if hover_target is not None:
                        self._last_session_hover_target = hover_target
                except Exception:
                    pass
                # Track last hover Y to allow nearest-lane assignment when not directly over a box
                try:
                    self._last_session_hover_y = canvas_y
                except Exception:
                    pass
                try:
                    debug_log(f"SESSION HOVER: sid={self._dragging_session_id} over={hover_target} y={canvas_y:.1f}")
                except Exception:
                    pass
                # Draw live hover highlight to preview target lane
                try:
                    # Clear previous hover highlight
                    self.canvas.delete("session_hover_highlight")
                    target_for_highlight = hover_target
                    # Hysteresis: if not over any lane, keep highlight on last hovered lane if cursor is near its center
                    if target_for_highlight is None and (getattr(self, 'session_lane_bands', {}) or getattr(self, 'session_bounds', {}) or getattr(self, 'index_lane_bands', {})):
                        last_target = getattr(self, '_last_session_hover_target', None)
                        if last_target is not None:
                            if isinstance(last_target, tuple) and last_target[0] == 'lane_index':
                                x1, x2, y1, y2 = getattr(self, 'index_lane_bands', {}).get(last_target[1], (None, None, None, None))
                            else:
                                x1, x2, y1, y2 = (getattr(self, 'session_lane_bands', {}).get(last_target)
                                                  or getattr(self, 'session_bounds', {}).get(last_target, (None, None, None, None)))
                            if None not in (x1, x2, y1, y2):
                                cy = (y1 + y2) / 2.0
                                if abs(cy - canvas_y) <= 20:  # hysteresis band
                                    target_for_highlight = last_target
                    if target_for_highlight is not None and (getattr(self, 'session_lane_bands', {}) or getattr(self, 'session_bounds', {}) or getattr(self, 'index_lane_bands', {})):
                        if isinstance(target_for_highlight, tuple) and target_for_highlight[0] == 'lane_index':
                            x1, x2, y1, y2 = getattr(self, 'index_lane_bands', {}).get(target_for_highlight[1], (None, None, None, None))
                        else:
                            x1, x2, y1, y2 = (getattr(self, 'session_lane_bands', {}).get(target_for_highlight)
                                              or getattr(self, 'session_bounds', {}).get(target_for_highlight, (None, None, None, None)))
                        if None not in (x1, x2, y1, y2):
                            self.canvas.create_rectangle(
                                x1, y1, x2, y2,
                                outline="gold", width=2, dash=(3, 3), tags="session_hover_highlight"
                            )
                except Exception:
                    pass
            except Exception:
                pass
            return

        # Handle loop handle dragging
        if getattr(self, "_dragging_loop_in", False) or getattr(self, "_dragging_loop_out", False):
            canvas_x = self.canvas.canvasx(event.x)
            new_t = max(0.0, canvas_x / self.zoom_level)
            # Snap to bounds: ensure loop_start < loop_end and maintain minimal width
            min_gap = 0.05
            try:
                if getattr(self, "_dragging_loop_in", False):
                    self.loop_start = min(new_t, self.loop_end - min_gap)
                else:
                    self.loop_end = max(new_t, self.loop_start + min_gap)
                self.loop_enabled = True
            except Exception:
                pass
            self.waveform_cached = False
            self._update_canvas_view()
            return

        # Handle MIDI marker dragging
        if getattr(self, 'drag_midi_index', None) is not None and getattr(self, '_drag_midi_ref', None) is not None:
            try:
                canvas_x = self.canvas.canvasx(event.x)
                new_t = max(0.0, (canvas_x / self.zoom_level) - float(self._midi_drag_dt))
            except Exception:
                new_t = max(0.0, self.playhead_pos)
            # Apply new time to the dragged marker
            try:
                self._drag_midi_ref["t"] = new_t
            except Exception:
                pass
            # Re-sort markers and update selected index to the dragged item
            try:
                ref = self._drag_midi_ref
                self.midi_markers.sort(key=lambda m: m.get("t", 0.0))
                self.selected_midi_marker = self.midi_markers.index(ref)
            except Exception:
                pass
            # Keep playhead fixed during marker drag
            self.waveform_cached = False
            self._update_canvas_view()
            return

        # Handle OSC marker dragging
        if self.drag_osc_index is not None and self._drag_osc_ref is not None:
            try:
                canvas_x = self.canvas.canvasx(event.x)
                new_t = max(0.0, (canvas_x / max(1e-6, self.zoom_level)) - float(self._osc_drag_dt))
            except Exception:
                new_t = max(0.0, self.playhead_pos)
            try:
                self._drag_osc_ref["t"] = new_t
            except Exception:
                pass
            try:
                ref = self._drag_osc_ref
                self.osc_markers.sort(key=lambda m: m.get("t", 0.0))
                self.selected_osc_marker = self.osc_markers.index(ref)
            except Exception:
                pass
            # Keep playhead fixed during OSC marker drag
            self.waveform_cached = False
            self._update_canvas_view()
            return

        # Handle TTS marker dragging
        if getattr(self, 'drag_tts_index', None) is not None and getattr(self, '_drag_tts_ref', None) is not None:
            try:
                canvas_x = self.canvas.canvasx(event.x)
                new_t = max(0.0, (canvas_x / max(1e-6, self.zoom_level)) - float(getattr(self, '_tts_drag_dt', 0.0)))
            except Exception:
                new_t = max(0.0, self.playhead_pos)
            try:
                self._drag_tts_ref['t'] = new_t
            except Exception:
                pass
            # Re-sort and keep selection pointing to dragged marker
            try:
                ref = self._drag_tts_ref
                self.tts_markers.sort(key=lambda m: m.get('t', 0.0))
                self.selected_tts_marker = self.tts_markers.index(ref)
            except Exception:
                pass
            self.waveform_cached = False
            self._update_canvas_view()
            return

        # Handle SMPTE marker resizing (dragging right edge)
        try:
            if getattr(self, '_resizing_smpte', False) and getattr(self, '_drag_smpte_ref', None) is not None:
                canvas_x = self.canvas.canvasx(event.x)
                m = self._drag_smpte_ref
                start_t = float(m.get('t', 0.0))
                new_dur = max(0.01, (canvas_x / max(1e-6, self.zoom_level)) - start_t)
                m['duration'] = new_dur
                self.waveform_cached = False
                self._update_canvas_view()
                return
        except Exception:
            pass

        # Handle SMPTE marker dragging horizontally
        try:
            if getattr(self, 'drag_smpte_index', None) is not None and getattr(self, '_drag_smpte_ref', None) is not None and not getattr(self, '_resizing_smpte', False):
                canvas_x = self.canvas.canvasx(event.x)
                new_t = max(0.0, (canvas_x / max(1e-6, self.zoom_level)) - float(getattr(self, '_smpte_drag_dt', 0.0)))
                self._drag_smpte_ref['t'] = new_t
                self.waveform_cached = False
                self._update_canvas_view()
                return
        except Exception:
            pass
        
        # Initialize drag tracking on first motion
        if self.drag_start is None:
            self.drag_start = (self.canvas.canvasx(event.x), self.canvas.canvasy(event.y))
            self.is_dragging = False
            return
        
        # Check if we've moved enough to be considered a drag
        start_x, start_y = self.drag_start
        cur_x, cur_y = self.canvas.canvasx(event.x), self.canvas.canvasy(event.y)
        distance = ((cur_x - start_x)**2 + (cur_y - start_y)**2)**0.5
        
        if not self.is_dragging and distance < self.drag_threshold_distance:
            return  # Not enough movement yet
        
        self.is_dragging = True
        
        # Delete previous zoom box if exists
        if self.zoom_box_id is not None:
            self.canvas.delete(self.zoom_box_id)
        
        # Draw zoom selection box
        self.zoom_box_id = self.canvas.create_rectangle(
            start_x, start_y, cur_x, cur_y,
            outline="yellow", width=2, dash=(4, 4)
        )
    
    def _on_canvas_release(self, event):
        """Handle mouse release to zoom into selected area or stop playhead dragging."""
        # Hide tooltip on release
        self._hide_osc_tooltip()
        # Stop playhead dragging
        if self.dragging_playhead:
            self.dragging_playhead = False
            try:
                self.canvas.config(cursor="crosshair")
            except Exception:
                pass
            # Seek video to final position
            if self._video_player and self.video_file:
                try:
                    self._video_player.seek(self.playhead_pos)
                except Exception:
                    pass
            return
        # Finish session drag and re-lane if hovering another session
        if self._dragging_session_id is not None:
            sid = self._dragging_session_id
            self._dragging_session_id = None
            self._session_drag_start_x = None
            self._session_times_snapshot = None
            try:
                self.canvas.config(cursor="crosshair")
            except Exception:
                pass
            # Remove any hover highlight
            try:
                self.canvas.delete("session_hover_highlight")
            except Exception:
                pass
            # Apply visual re-lane mapping only if hovering a target lane (session band or empty index band)
            try:
                tgt = getattr(self, '_session_hover_target', None)
                self._session_hover_target = None
                if tgt is not None and tgt != sid:
                    if isinstance(tgt, tuple) and tgt[0] == 'lane_index':
                        # Assign to explicit lane index
                        try:
                            if not hasattr(self, 'session_lane_index_assignments'):
                                self.session_lane_index_assignments = {}
                            self.session_lane_index_assignments[sid] = int(tgt[1])
                            debug_log(f"SESSION RELANE: sid={sid} -> lane index={tgt[1]}")
                        except Exception:
                            pass
                    else:
                        # Assign to adopt another session's base row
                        if not hasattr(self, 'session_lane_assignments'):
                            self.session_lane_assignments = {}
                        self.session_lane_assignments[sid] = tgt
                        try:
                            debug_log(f"SESSION RELANE: sid={sid} -> lane of sid={tgt}")
                        except Exception:
                            pass
                # No auto-snap: if not hovering a lane, keep current assignment unchanged
            except Exception:
                pass
            # Save undo state after the shift/re-lane
            try:
                self._save_undo_state()
            except Exception:
                pass
            self.waveform_cached = False
            self._update_canvas_view()
            # Do not treat as zoom selection
            self.drag_start = None
            self.is_dragging = False
            return

        # Finish SMPTE drag/resize
        try:
            if getattr(self, '_resizing_smpte', False) or getattr(self, 'drag_smpte_index', None) is not None:
                self._resizing_smpte = False
                self.drag_smpte_index = None
                self._drag_smpte_ref = None
                try:
                    self.canvas.config(cursor="crosshair")
                except Exception:
                    pass
                try:
                    self._save_undo_state()
                except Exception:
                    pass
                self.waveform_cached = False
                self._update_canvas_view()
        except Exception:
            pass

        # Stop loop handle dragging
        if getattr(self, "_dragging_loop_in", False) or getattr(self, "_dragging_loop_out", False):
            self._dragging_loop_in = False
            self._dragging_loop_out = False
            try:
                self.canvas.config(cursor="crosshair")
            except Exception:
                pass
            # Redraw to finalize positions
            self.waveform_cached = False
            self._update_canvas_view()
            return

        # Stop MIDI marker dragging
        if getattr(self, 'drag_midi_index', None) is not None:
            try:
                self.canvas.config(cursor="crosshair")
            except Exception:
                pass
            # Commit final sort and selection
            try:
                ref = self._drag_midi_ref
                self.midi_markers.sort(key=lambda m: m.get("t", 0.0))
                if ref in self.midi_markers:
                    self.selected_midi_marker = self.midi_markers.index(ref)
            except Exception:
                pass
            # Mark dirty on position change
            try:
                self.is_dirty = True
            except Exception:
                pass
            # Save undo state after drag
            try:
                self._save_undo_state()
            except Exception:
                pass
            # Clear drag state
            self.drag_midi_index = None
            self._drag_midi_ref = None
            self._midi_drag_dt = 0.0
            self.waveform_cached = False
            self._update_canvas_view()
            # Do not treat as zoom selection
            self.drag_start = None
            self.is_dragging = False
            return

        # Stop OSC marker dragging
        if self.drag_osc_index is not None:
            try:
                self.canvas.config(cursor="crosshair")
            except Exception:
                pass
            try:
                ref = self._drag_osc_ref
                self.osc_markers.sort(key=lambda m: m.get("t", 0.0))
                if ref in self.osc_markers:
                    self.selected_osc_marker = self.osc_markers.index(ref)
            except Exception:
                pass
            # Mark dirty on position change
            try:
                self.is_dirty = True
            except Exception:
                pass
            # Save undo state after drag
            try:
                self._save_undo_state()
            except Exception:
                pass
            self.drag_osc_index = None
            self._drag_osc_ref = None
            self._osc_drag_dt = 0.0
            self.waveform_cached = False
            self._update_canvas_view()
            self.drag_start = None
            self.is_dragging = False
            return

        # Stop TTS marker dragging
        if getattr(self, 'drag_tts_index', None) is not None:
            try:
                self.canvas.config(cursor="crosshair")
            except Exception:
                pass
            try:
                ref = self._drag_tts_ref
                self.tts_markers.sort(key=lambda m: m.get('t', 0.0))
                if ref in self.tts_markers:
                    self.selected_tts_marker = self.tts_markers.index(ref)
            except Exception:
                pass
            try:
                self.is_dirty = True
            except Exception:
                pass
            # Save undo state after drag
            try:
                self._save_undo_state()
            except Exception:
                pass
            self.drag_tts_index = None
            self._drag_tts_ref = None
            self._tts_drag_dt = 0.0
            self.waveform_cached = False
            self._update_canvas_view()
            self.drag_start = None
            self.is_dragging = False
            return
        
        if self.drag_start is None:
            return
        
        # Clean up zoom box
        if self.zoom_box_id is not None:
            self.canvas.delete(self.zoom_box_id)
            self.zoom_box_id = None
        
        # If it wasn't a real drag (too small), treat as a click
        if not self.is_dragging:
            self.drag_start = None
            self.is_dragging = False
            # Let the click be processed normally
            return
        
        start_x, start_y = self.drag_start
        self.drag_start = None
        self.is_dragging = False
        
        # Get canvas coordinates
        start_canvas_x = start_x
        end_canvas_x = self.canvas.canvasx(event.x)
        
        # Ensure correct order
        min_x = min(start_canvas_x, end_canvas_x)
        max_x = max(start_canvas_x, end_canvas_x)
        
        # Check if drag was significant enough (at least 10 pixels)
        if abs(max_x - min_x) < 10:
            return  # Too small, ignore
        
        # Convert canvas coordinates to time
        min_time = min_x / self.zoom_level
        max_time = max_x / self.zoom_level
        
        if max_time <= min_time:
            return
        
        # Calculate new zoom level to fit selected area in view
        canvas_width = self.canvas.winfo_width()
        new_zoom = canvas_width / (max_time - min_time)
        
        # Limit zoom to reasonable range (0.5x to 400x) for closer views
        new_zoom = max(0.5, min(400, new_zoom))
        self.zoom_level = new_zoom
        
        # Set playhead to start of selection
        self.playhead_pos = min_time
        
        # Force redraw with new zoom
        self.waveform_cached = False
        self._update_canvas_view()
        
        # Scroll to bring the selection into view (centered on selection start)
        max_time_total = max(
            self.audio_duration if getattr(self, 'audio_data', None) else 0,
            max((evt.get("t", 0) for evt in self.timeline_data), default=0) if self.timeline_data else 0
        )
        pad = 0 if (getattr(self, 'audio_file', None) and float(getattr(self, 'audio_duration', 0.0)) > 0.0) else 100
        total_width = int(max_time_total * self.zoom_level) + pad if max_time_total > 0 else canvas_width
        canvas_visible = self.canvas.winfo_width()
        target_x = min_time * self.zoom_level
        if total_width > canvas_visible:
            target_scroll = max(0, min(1.0, (target_x - canvas_visible / 3) / (total_width - canvas_visible)))
            self.canvas.xview_moveto(target_scroll)

    def _perform_scheduled_redraw(self):
        try:
            self._redraw_scheduled = False
            self._update_canvas_view_impl()
        except Exception:
            # Ensure guard resets on any error
            try:
                self._redraw_scheduled = False
            except Exception:
                pass

    def _calculate_viewport_bounds(self):
        """Calculate visible time range based on canvas scroll position and zoom."""
        try:
            canvas_width = self.canvas.winfo_width()
            # Get horizontal scroll position (0.0 to 1.0)
            try:
                x_view = self.canvas.xview()
                scroll_fraction = x_view[0] if isinstance(x_view, tuple) else 0.0
            except:
                scroll_fraction = 0.0
            
            # Calculate total timeline width
            scrollregion = self.canvas.cget('scrollregion')
            if scrollregion:
                parts = scrollregion.split()
                total_width = float(parts[2]) if len(parts) >= 3 else canvas_width
            else:
                total_width = canvas_width
            
            # Calculate visible pixel range
            visible_start_x = scroll_fraction * total_width
            visible_end_x = visible_start_x + canvas_width
            
            # Convert to time with buffer (render 20% beyond visible for smooth scrolling)
            buffer_factor = 1.2
            buffer_width = canvas_width * (buffer_factor - 1.0) / 2.0
            
            self._viewport_start_time = max(0, (visible_start_x - buffer_width) / max(1, self.zoom_level))
            self._viewport_end_time = (visible_end_x + buffer_width) / max(1, self.zoom_level)
        except Exception:
            # Fallback: render everything
            self._viewport_start_time = 0.0
            self._viewport_end_time = float('inf')
    
    def _get_lod_level(self):
        """Determine level of detail based on zoom level.
        Returns: 'low' (aggregated), 'medium' (simplified), or 'high' (full detail)"""
        if self.zoom_level < self._lod_threshold_low:
            return 'low'
        elif self.zoom_level < self._lod_threshold_high:
            return 'medium'
        else:
            return 'high'
    
    def _calculate_viewport_bounds(self):
        """Calculate visible time range based on canvas scroll position and zoom."""
        try:
            canvas_width = self.canvas.winfo_width()
            # Get horizontal scroll position (0.0 to 1.0)
            try:
                x_view = self.canvas.xview()
                scroll_fraction = x_view[0] if isinstance(x_view, tuple) else 0.0
            except:
                scroll_fraction = 0.0
            
            # Calculate total timeline width
            scrollregion = self.canvas.cget('scrollregion')
            if scrollregion:
                parts = scrollregion.split()
                total_width = float(parts[2]) if len(parts) >= 3 else canvas_width
            else:
                total_width = canvas_width
            
            # Calculate visible pixel range
            visible_start_x = scroll_fraction * total_width
            visible_end_x = visible_start_x + canvas_width
            
            # Convert to time with buffer (render 20% beyond visible for smooth scrolling)
            buffer_factor = 1.2
            buffer_width = canvas_width * (buffer_factor - 1.0) / 2.0
            
            self._viewport_start_time = max(0, (visible_start_x - buffer_width) / max(1, self.zoom_level))
            self._viewport_end_time = (visible_end_x + buffer_width) / max(1, self.zoom_level)
        except Exception:
            # Fallback: render everything
            self._viewport_start_time = 0.0
            self._viewport_end_time = float('inf')
    
    def _get_lod_level(self):
        """Determine level of detail based on zoom level.
        Returns: 'low' (aggregated), 'medium' (simplified), or 'high' (full detail)"""
        if self.zoom_level < self._lod_threshold_low:
            return 'low'
        elif self.zoom_level < self._lod_threshold_high:
            return 'medium'
        else:
            return 'high'
    
    def _blend_color(self, color1, color2, ratio):
        """Blend two colors by ratio (0.0 = color1, 1.0 = color2)."""
        try:
            # Simple color name to approximation
            color_map = {
                'cyan': (0, 255, 255), 'magenta': (255, 0, 255), 'yellow': (255, 255, 0),
                'orange': (255, 165, 0), 'lime': (0, 255, 0), 'deeppink': (255, 20, 147),
                'deepskyblue': (0, 191, 255), 'violet': (238, 130, 238), 'gray': (128, 128, 128),
                'black': (0, 0, 0), 'white': (255, 255, 255)
            }
            rgb1 = color_map.get(color1.lower(), (128, 128, 128))
            rgb2 = color_map.get(color2.lower(), (0, 0, 0))
            
            r = int(rgb1[0] * (1 - ratio) + rgb2[0] * ratio)
            g = int(rgb1[1] * (1 - ratio) + rgb2[1] * ratio)
            b = int(rgb1[2] * (1 - ratio) + rgb2[2] * ratio)
            
            return f'#{r:02x}{g:02x}{b:02x}'
        except:
            return color1

    def _update_canvas_view(self):
        """Debounced request to redraw the timeline view (~60 FPS)."""
        try:
            if getattr(self, "_redraw_scheduled", False):
                return
            self._redraw_scheduled = True
            try:
                self.root.after(16, self._perform_scheduled_redraw)
            except Exception:
                # Fallback: draw immediately
                self._perform_scheduled_redraw()
        except Exception:
            pass

    def _update_canvas_view_impl(self):
        """Redraw the timeline canvas with audio waveform, events, and playhead."""
        # Check if we can do fast playhead-only update
        try:
            # During playback, check if scroll position changed significantly
            if (self.is_playing or self.recording):
                try:
                    current_xview = self.canvas.xview()
                    last_xview = getattr(self, '_last_xview', (0, 0))
                    xview_changed = abs(current_xview[0] - last_xview[0]) > 0.01  # More than 1% scroll change
                    self._last_xview = current_xview
                except:
                    xview_changed = True
                
                # Check if playhead needs auto-scroll
                canvas_width = self.canvas.winfo_width()
                playhead_x = self.playhead_pos * self.zoom_level
                
                # Get current visible range
                try:
                    x_view = self.canvas.xview()
                    scrollregion = self.canvas.cget('scrollregion')
                    if scrollregion:
                        parts = scrollregion.split()
                        total_width = float(parts[2]) if len(parts) >= 3 else canvas_width
                    else:
                        total_width = canvas_width
                    visible_start_x = x_view[0] * total_width
                    visible_end_x = visible_start_x + canvas_width
                    
                    # If playhead is outside visible area or near edges, need to scroll
                    margin = canvas_width * 0.2  # 20% margin
                    needs_scroll = (playhead_x < visible_start_x + margin) or (playhead_x > visible_end_x - margin)
                except:
                    needs_scroll = True
                
                # During playback with cached waveform, use fast playhead-only update
                # Only do scroll adjustment, not full redraw
                if self.waveform_cached:
                    # If needs scroll, just move the view (don't redraw everything)
                    if needs_scroll and total_width > canvas_width:
                        target_scroll = max(0, min(1.0, (playhead_x - canvas_width / 2) / (total_width - canvas_width)))
                        self.canvas.xview_moveto(target_scroll)
                    
                    # Fast playhead-only update
                    self.canvas.delete("playhead")
                    canvas_height = self.canvas.winfo_height()
                    
                    # Calculate content bottom for playhead height
                    try:
                        lanes_bottom = max((b for (_t, b) in getattr(self, '_lane_layout', {}).values()), default=0)
                    except Exception:
                        lanes_bottom = 0
                    try:
                        sessions_bottom = max((b for (_x1, _x2, _t, b) in getattr(self, 'session_lane_bands', {}).values()), default=0)
                    except Exception:
                        sessions_bottom = 0
                    artnet_base = int(getattr(self, '_artnet_base_y', 0))
                    content_bottom = max(canvas_height, lanes_bottom + 50, sessions_bottom + 80, artnet_base + 60)
                    
                    self.canvas.create_line(playhead_x, 0, playhead_x, content_bottom, fill="red", width=2, tags="playhead")
                    self.playhead_label.config(text=self._format_time(self.playhead_pos))
                    try:
                        if hasattr(self, "monitor_timecode_label") and self.monitor_timecode_label:
                            self.monitor_timecode_label.config(text=self._format_time(self.playhead_pos))
                    except Exception:
                        pass
                    return
        except Exception:
            pass
        
        # Full redraw
        self.canvas.delete("all")
        
        canvas_width = self.canvas.winfo_width()
        canvas_height = self.canvas.winfo_height()
        
        # If an SMPTE lane exists, reflect its total duration; otherwise use audio/events
        try:
            base_max = 0.0
            if getattr(self, 'smpte_markers', []):
                smpte_max = max(((m.get("t", 0.0) + float(m.get("duration", 0.0))) for m in self.smpte_markers), default=0.0)
                base_max = float(smpte_max)
            else:
                events_max = max((evt.get("t", 0) for evt in self.timeline_data), default=0) if self.timeline_data else 0
                # Use audio_duration whenever an audio_file is loaded, regardless of waveform availability
                audio_cap = float(getattr(self, 'audio_duration', 0.0)) if getattr(self, 'audio_file', None) else 0.0
                base_max = max(audio_cap, float(events_max or 0))
            
            # Include MIDI, OSC, and TTS markers in max_time calculation
            if getattr(self, 'midi_markers', []):
                midi_max = max((m.get("t", 0.0) + float(m.get("duration", 0.1)) for m in self.midi_markers), default=0.0)
                base_max = max(base_max, float(midi_max))
            if getattr(self, 'osc_markers', []):
                osc_max = max((m.get("t", 0.0) + float(m.get("duration", 0.1)) for m in self.osc_markers), default=0.0)
                base_max = max(base_max, float(osc_max))
            if getattr(self, 'tts_markers', []):
                tts_max = max((m.get("t", 0.0) + float(m.get("duration", 0.5)) for m in self.tts_markers), default=0.0)
                base_max = max(base_max, float(tts_max))
            
            # Always cap lanes to audio length if audio is loaded
            if getattr(self, 'audio_file', None) and float(getattr(self, 'audio_duration', 0.0)) > 0.0:
                max_time = min(float(self.audio_duration), float(base_max) if base_max else float(self.audio_duration))
            else:
                max_time = float(base_max)
        except Exception:
            try:
                events_max = max((evt.get("t", 0) for evt in self.timeline_data), default=0) if self.timeline_data else 0
            except Exception:
                events_max = 0.0
            audio_cap = float(getattr(self, 'audio_duration', 0.0)) if getattr(self, 'audio_file', None) else 0.0
            base_max = max(audio_cap, float(events_max or 0))
            if getattr(self, 'audio_file', None) and float(getattr(self, 'audio_duration', 0.0)) > 0.0:
                max_time = min(float(getattr(self, 'audio_duration', 0.0)), float(base_max) if base_max else float(getattr(self, 'audio_duration', 0.0)))
            else:
                max_time = float(base_max)
        
        if max_time == 0:
            # Check if any marker type exists before returning early
            has_any_markers = (getattr(self, 'smpte_markers', []) or 
                               getattr(self, 'midi_markers', []) or 
                               getattr(self, 'osc_markers', []) or 
                               getattr(self, 'tts_markers', []))
            if not has_any_markers:
                self.canvas.create_text(50, 20, text="No content loaded (add markers or audio)", fill="white", anchor="nw")
                # Ensure bottom info bar resets when creating a new/empty timeline
                try:
                    if hasattr(self, 'duration_label'):
                        self.duration_label.config(text=self._format_time(0.0))
                    if hasattr(self, 'playhead_label'):
                        self.playhead_label.config(text=self._format_time(0.0))
                    if hasattr(self, 'events_label'):
                        self.events_label.config(text="0")
                    if hasattr(self, 'loop_label'):
                        self.loop_label.config(text="")
                    if hasattr(self, 'monitor_timecode_label') and self.monitor_timecode_label:
                        self.monitor_timecode_label.config(text=self._format_time(0.0))
                except Exception:
                    pass
                return
        
        # Auto-scroll to follow playhead when playing/recording
        if self.is_playing or self.recording:
            playhead_x = self.playhead_pos * self.zoom_level
            canvas_visible_width = canvas_width
            
            # Calculate total scrollable width
            pad = 0 if (getattr(self, 'audio_file', None) and float(getattr(self, 'audio_duration', 0.0)) > 0.0) else 100
            total_width = int(max_time * self.zoom_level) + pad
            
            # If playhead is visible, keep scrolling to follow it
            # Center the playhead in the view
            if total_width > canvas_visible_width:
                # Keep playhead centered during playback until nearing track end
                target_scroll = max(0, min(1.0, (playhead_x - canvas_visible_width / 2) / (total_width - canvas_visible_width)))
                self.canvas.xview_moveto(target_scroll)
        
        self.duration_label.config(text=self._format_time(max_time))
        self.playhead_label.config(text=self._format_time(self.playhead_pos))
        try:
            if hasattr(self, "monitor_timecode_label") and self.monitor_timecode_label:
                self.monitor_timecode_label.config(text=self._format_time(self.playhead_pos))
        except Exception:
            pass
        self.events_label.config(text=str(len(self.timeline_data) if self.timeline_data else 0))
        
        # Update loop status indicator
        if self.loop_enabled and self.loop_end > self.loop_start:
            loop_text = f"🔁 LOOP: {self._format_time(self.loop_start)} - {self._format_time(self.loop_end)}"
            self.loop_label.config(text=loop_text, foreground="lime")
        else:
            self.loop_label.config(text="")
        
        # Only draw waveform when NOT playing (it's expensive with large audio data)
        # During playback, waveform_cached=True skips full redraw
        if self.audio_data and not getattr(self, '_resizing', False) and not self.is_playing:
            self._draw_waveform(canvas_width, canvas_height, max_time)
        
        # Calculate grid and set scroll region first; ensure background spans at least visible width and lane height
        pad = 0 if (getattr(self, 'audio_file', None) and float(getattr(self, 'audio_duration', 0.0)) > 0.0) else 100
        # Prevent scroll region from extending horizontally beyond the audio track when audio is loaded
        max_x = max(self.canvas.winfo_width(), int(max_time * self.zoom_level) + pad)
        # For drawing lane backgrounds, cap to the actual content end (no extra pad, no window-min width)
        draw_x2 = int(max_time * self.zoom_level)
        # Estimate vertical extent: base height plus per-lane bands if present
        try:
            lane_bands = getattr(self, 'session_lane_bands', {}) or getattr(self, 'session_bounds', {})
            if lane_bands:
                # Compute lowest bottom (y2) among bands; add padding
                max_y2 = 0
                for _, (_x1, _x2, _y1, y2) in lane_bands.items():
                    try:
                        max_y2 = max(max_y2, int(y2))
                    except Exception:
                        pass
                scroll_h = max(canvas_height, max_y2 + 60)
            else:
                scroll_h = canvas_height
        except Exception:
            scroll_h = canvas_height
        self.canvas.config(scrollregion=(0, 0, max_x, scroll_h))
        
        # Ensure scroll position is valid after scrollregion change
        # If current xview is beyond valid range, reset to start
        try:
            current_xview = self.canvas.xview()
            if current_xview[0] > 0 and max_x <= canvas_width:
                # Content fits in view but we're scrolled - reset to start
                self.canvas.xview_moveto(0)
            elif current_xview[0] > 0.99 and max_x > canvas_width:
                # Scrolled past content - clamp to valid range
                max_scroll = max(0, (max_x - canvas_width) / max_x)
                if current_xview[0] > max_scroll:
                    self.canvas.xview_moveto(max_scroll)
        except Exception:
            pass
        
        # If a post-draw fit is pending (e.g., right after open), schedule it now
        try:
            if getattr(self, '_fit_pending_after_draw', False):
                self._fit_pending_after_draw = False
                try:
                    self._request_zoom_fit(50)
                except Exception:
                    try:
                        self._zoom_fit()
                    except Exception:
                        pass
        except Exception:
            pass
        
        # Draw second markers from top to the bottom of full content
        # Compute dynamic bottom to reach past all lanes and Art-Net base
        try:
            lanes_bottom = 0
            try:
                lanes_bottom = max((b for (_t, b) in getattr(self, '_lane_layout', {}).values()), default=0)
            except Exception:
                pass
            sessions_bottom = 0
            try:
                sessions_bottom = max((b for (_x1, _x2, _y1, b) in getattr(self, 'session_lane_bands', {}).values()), default=0)
            except Exception:
                pass
            artnet_base = int(getattr(self, '_artnet_base_y', 0))
            grid_bottom = max(canvas_height, lanes_bottom + 50, sessions_bottom + 50, artnet_base + 50)
        except Exception:
            grid_bottom = canvas_height
        # Only draw tick marks up to the track length
        for i in range(0, int(max_time) + 1):
            x = i * self.zoom_level
            if x > max_x:
                break
            self.canvas.create_line(x, 0, x, grid_bottom, fill="gray20", dash=(4, 4))
            self.canvas.create_text(x + 5, 5, text=f"{i}s", fill="gray50", anchor="nw", font=("mono", 8))

        # Compute top-down layout for lanes: waveform (top), then SMPTE, TTS, MIDI, OSC; Art-Net below with equal spacing
        try:
            waveform_height = min(100, canvas_height // 3) if self.audio_data else 0
            waveform_y_top = 30
            waveform_y_bottom = waveform_y_top + waveform_height
            # Base offset below waveform; will use a consistent gap per lane
            y_cursor = waveform_y_bottom + 32

            # Use consistent gap between all lanes to keep equal spacing
            lane_gap = 32
            # Provide extra spacing between the last marker lane and Art-Net sessions
            artnet_extra_gap = 64
            layout = {}

            # SMPTE just below waveform if present
            if getattr(self, 'smpte_markers', []):
                smpte_h = 80
                smpte_top = y_cursor
                smpte_bottom = smpte_top + smpte_h
                layout['smpte'] = (smpte_top, smpte_bottom)
                y_cursor = smpte_bottom + lane_gap

            # TTS lane
            if getattr(self, 'tts_markers', []):
                tts_h = 80
                tts_top = y_cursor
                tts_bottom = tts_top + tts_h
                layout['tts'] = (tts_top, tts_bottom)
                y_cursor = tts_bottom + lane_gap

            # MIDI lane
            if getattr(self, 'midi_markers', []):
                midi_h = 80
                midi_top = y_cursor
                midi_bottom = midi_top + midi_h
                layout['midi'] = (midi_top, midi_bottom)
                y_cursor = midi_bottom + lane_gap

            # OSC lane
            if getattr(self, 'osc_markers', []):
                osc_h = 80
                osc_top = y_cursor
                osc_bottom = osc_top + osc_h
                layout['osc'] = (osc_top, osc_bottom)
                y_cursor = osc_bottom + lane_gap

            # Art-Net sessions base Y starts below the above lanes with extra spacing to avoid crowding
            self._lane_layout = layout
            self._artnet_base_y = y_cursor + artnet_extra_gap
        except Exception:
            self._lane_layout = {}
            # Fallback to previous behavior when computing Art-Net base_y later
        
        if self.timeline_data:
            # Position sessions below SMPTE/TTS/MIDI/OSC lanes (computed above)
            waveform_height = min(100, canvas_height // 3) if self.audio_data else 0
            waveform_y_top = 30
            waveform_y_bottom = waveform_y_top + waveform_height
            base_y = getattr(self, '_artnet_base_y', waveform_y_bottom + 80)
            row_spacing = 24
            session_gap = 24
            
            # First pass: gather sessions, universes, and time ranges per session
            session_order = []
            session_universes = {}
            session_time_ranges = {}  # {session_id: (min_time, max_time)}
            palette = ["cyan", "magenta", "yellow", "orange", "lime", "deeppink", "deepskyblue", "violet"]
            for evt in self.timeline_data:
                s_id = evt.get("session", 1)
                universe = evt.get("universe", 0)
                time_val = evt.get("t", 0)
                if s_id not in session_universes:
                    session_universes[s_id] = []
                    session_order.append(s_id)
                    session_time_ranges[s_id] = [time_val, time_val]
                if universe not in session_universes[s_id]:
                    session_universes[s_id].append(universe)
                # Update time range
                session_time_ranges[s_id][0] = min(session_time_ranges[s_id][0], time_val)
                session_time_ranges[s_id][1] = max(session_time_ranges[s_id][1], time_val)
            
            # Precompute universe row index per session
            session_universe_index = {
                s_id: {u: idx for idx, u in enumerate(session_universes[s_id])}
                for s_id in session_order
            }
            
            # Track session bounds for box drawing
            session_bounds = {s_id: [float('inf'), float('-inf'), float('inf'), float('-inf')] for s_id in session_order}
            
            self.frame_boxes = {}  # Reset frame boxes for selection tracking
            max_y_drawn = canvas_height
            
            # Auto-assign sessions to lanes to avoid temporal overlaps
            lane_height = 120
            
            # Helper function to check if two time ranges overlap
            def time_ranges_overlap(range1, range2):
                return not (range1[1] < range2[0] or range2[1] < range1[0])
            
            # Check for explicit lane assignments first (as preferences, not requirements)
            explicit_map = {}
            try:
                slia = getattr(self, 'session_lane_index_assignments', {}) or {}
                for sid in session_order:
                    if sid in slia:
                        try:
                            explicit_map[sid] = int(slia[sid])
                        except Exception:
                            pass
            except Exception:
                explicit_map = {}
            
            # Assign sessions to lanes, avoiding overlaps (always check for overlaps)
            index_by_session = {}
            lane_occupancy = {}  # {lane_idx: [(start_time, end_time, session_id), ...]}
            
            # Process sessions in order, trying to honor explicit assignments but prioritizing no overlaps
            for sid in session_order:
                time_range = session_time_ranges[sid]
                assigned = False
                
                # If there's an explicit assignment, try it first (but only if no overlap)
                if sid in explicit_map:
                    preferred_lane = explicit_map[sid]
                    if preferred_lane not in lane_occupancy:
                        # Lane is empty, use it
                        index_by_session[sid] = preferred_lane
                        lane_occupancy[preferred_lane] = [(*time_range, sid)]
                        assigned = True
                    else:
                        # Check if this session overlaps with any session in preferred lane
                        overlaps = False
                        for start, end, other_sid in lane_occupancy[preferred_lane]:
                            if time_ranges_overlap(time_range, (start, end)):
                                overlaps = True
                                break
                        
                        if not overlaps:
                            # Preferred lane works!
                            index_by_session[sid] = preferred_lane
                            lane_occupancy[preferred_lane].append((*time_range, sid))
                            assigned = True
                
                # If not assigned yet (no explicit assignment or it caused overlap), find best lane
                if not assigned:
                    # Try existing lanes
                    for lane_idx in sorted(lane_occupancy.keys()):
                        overlaps = False
                        for start, end, other_sid in lane_occupancy[lane_idx]:
                            if time_ranges_overlap(time_range, (start, end)):
                                overlaps = True
                                break
                        
                        if not overlaps:
                            index_by_session[sid] = lane_idx
                            lane_occupancy[lane_idx].append((*time_range, sid))
                            assigned = True
                            break
                    
                    # If no existing lane works, create new lane
                    if not assigned:
                        new_lane_idx = max(lane_occupancy.keys()) + 1 if lane_occupancy else 0
                        index_by_session[sid] = new_lane_idx
                        lane_occupancy[new_lane_idx] = [(*time_range, sid)]
            
            # Update stored assignments to reflect actual placements (for next time)
            try:
                self.session_lane_index_assignments = dict(index_by_session)
            except Exception:
                pass

            # Compute Y positions from indices with consistent spacing
            assigned_rows = {
                sid: (base_y + idx * lane_height)
                for sid, idx in ((s, index_by_session.get(s, 0)) for s in session_order)
            }
            # Expose mapping for click handlers
            try:
                self.session_index_by_id = dict(index_by_session)
            except Exception:
                self.session_index_by_id = {}

            # Precompute lane vertical bands using assigned rows so selection stays correct after re-lane
            lane_bands = {}
            for s_id in session_order:
                base_row_y = assigned_rows.get(s_id, base_y)
                total_rows = max(1, len(session_universes.get(s_id, [])))
                lane_top = base_row_y - 20
                lane_bottom = base_row_y + (total_rows - 1) * row_spacing + 20
                lane_bands[s_id] = (lane_top, lane_bottom)

            # Calculate visible viewport for culling
            self._calculate_viewport_bounds()
            lod_level = self._get_lod_level()
            
            # Render all sessions with solid colors based on session number
            render_step = 1 if lod_level == 'high' else (2 if lod_level == 'medium' else 5)
            
            for frame_idx in range(0, len(self.timeline_data), render_step):
                    evt = self.timeline_data[frame_idx]
                    time_val = evt.get("t", 0)
                    
                    # Viewport culling: skip events outside visible range
                    if time_val < self._viewport_start_time or time_val > self._viewport_end_time:
                        # Still track bounds for selection, but don't render
                        session_id = evt.get("session", 1)
                        x = time_val * self.zoom_level
                        universe_idx_map = session_universe_index.get(session_id, {})
                        universe = evt.get("universe", 0)
                        row_idx = universe_idx_map.get(universe, 0)
                        base_row_y = assigned_rows.get(session_id, base_y)
                        y = base_row_y + row_idx * row_spacing
                        block_width = max(8, self.zoom_level // 10)
                        block_height = 14
                        self.frame_boxes[frame_idx] = (x - block_width, y - block_height, x + block_width, y + block_height)
                        continue
                    
                    universe = evt.get("universe", 0)
                    opcode = evt.get("opcode", 80)
                    session_id = evt.get("session", 1)
                    x = time_val * self.zoom_level
                    
                    # Row within this session
                    universe_idx_map = session_universe_index.get(session_id, {})
                    row_idx = universe_idx_map.get(universe, 0)
                    base_row_y = assigned_rows.get(session_id, base_y)
                    y = base_row_y + row_idx * row_spacing
                    
                    # Colors
                    base_color = palette[row_idx % len(palette)]
                    session_color = self.session_palette[(session_id - 1) % len(self.session_palette)] if hasattr(self, "session_palette") else base_color
                    color = session_color if opcode == 80 else "orange"
                    
                    # Determine if this frame is selected
                    is_selected = (self.selected_frame == frame_idx)
                    
                    # Draw frame block (larger for better clickability)
                    block_width = max(8, self.zoom_level // 10) if lod_level == 'high' else max(4, self.zoom_level // 15)
                    block_height = 14 if lod_level == 'high' else 10
                    outline_color = "white" if is_selected else session_color
                    outline_width = 2 if is_selected else (1 if lod_level == 'high' else 0)
                    
                    self.canvas.create_rectangle(
                        x - block_width, y - block_height, x + block_width, y + block_height,
                        fill=color, outline=outline_color, width=outline_width, tags=(f"frame_{frame_idx}", "session_layer")
                    )
                    
                    # Removed per request: suppress per-frame universe/session text labels
                    
                    self.frame_boxes[frame_idx] = (x - block_width, y - block_height, x + block_width, y + block_height)
                    
                    # Update bounds for session box
                    b = session_bounds[session_id]
                    b[0] = min(b[0], x - block_width)
                    b[1] = max(b[1], x + block_width)
                    b[2] = min(b[2], y - block_height)
                    b[3] = max(b[3], y + block_height)
                    max_y_drawn = max(max_y_drawn, y + block_height)
            
            # Draw session bounding boxes
            # Reduce padding so selection box feels tighter like marker blocks
            padding = 4
            hover_padding = 6  # small vertical forgiveness for hover hit-testing
            # Draw session boxes and labels with simple collision avoidance for labels
            placed_session_labels = []  # list of (x1,y1,x2,y2) for labels
            self.session_label_boxes = {}
            for s_id in session_order:
                b = session_bounds[s_id]
                if b[0] == float('inf'):
                    continue
                # Draw a dotted vertical line at the exact session box start X,
                # spanning the full Art-Net lane band height (edge-to-edge)
                try:
                    start_x = max(0, b[0])
                    lane_top = None
                    lane_bottom = None
                    # Prefer index-wide lane band bounds to reach the lane's visual edges
                    try:
                        idx = getattr(self, 'session_index_by_id', {}).get(s_id)
                        if idx is not None:
                            band = getattr(self, 'index_lane_bands', {}).get(idx)
                            if band:
                                _x1, _x2, t_y, b_y = band
                                lane_top, lane_bottom = t_y, b_y
                    except Exception:
                        pass
                    # Fallback to session-specific lane band if index band not available
                    if lane_top is None or lane_bottom is None:
                        lane_top, lane_bottom = lane_bands.get(s_id, (None, None))
                    if lane_top is not None and lane_bottom is not None:
                        self.canvas.create_line(
                            start_x, lane_top, start_x, lane_bottom,
                            fill="mediumpurple", width=2, dash=(2, 2), tags=("session_layer",)
                        )
                except Exception:
                    pass
                session_color = self.session_palette[(s_id - 1) % len(self.session_palette)] if hasattr(self, "session_palette") else "gray"
                outline_width = 2 if self.selected_session == s_id else 0
                dash_style = ()
                # Draw selection border when selected
                try:
                    if self.selected_session == s_id:
                        self.canvas.create_rectangle(
                            b[0] - padding, b[2] - padding, b[1] + padding, b[3] + padding,
                            outline="white", width=2, tags=("session_layer",)
                        )
                except Exception:
                    pass
                # Session name label above the box with collision handling (closer to the box)
                session_label = self.session_names.get(s_id, f"Session {s_id}")
                # Truncate overly long labels to avoid huge overlaps
                try:
                    max_label_chars = 32
                    if len(session_label) > max_label_chars:
                        session_label = session_label[:max_label_chars-1] + "…"
                except Exception:
                    pass
                # Initial position: place label above the session box (not inside)
                label_x = max(b[0] - padding + 6, 6)
                # Get proper lane bounds from index band if available
                try:
                    idx = getattr(self, 'session_index_by_id', {}).get(s_id)
                    if idx is not None:
                        band = getattr(self, 'index_lane_bands', {}).get(idx)
                        if band:
                            _x1, _x2, t_y, b_y = band
                            lane_top, lane_bottom = t_y, b_y
                        else:
                            lane_top, lane_bottom = lane_bands.get(s_id, (b[2] - 20, b[3] + 20))
                    else:
                        lane_top, lane_bottom = lane_bands.get(s_id, (b[2] - 20, b[3] + 20))
                except Exception:
                    lane_top, lane_bottom = lane_bands.get(s_id, (b[2] - 20, b[3] + 20))
                
                # Position label inside lane but above the session box
                # Use "nw" anchor so label_y is the top of the text
                est_h = 12
                label_y = max(lane_top + 4, b[2] - padding - est_h - 4)
                
                # Estimate text box for collision checks
                est_w = max(40, 8 * len(session_label))
                def _overlaps_lab(x1,y1,x2,y2, boxes):
                    for (ax1,ay1,ax2,ay2) in boxes:
                        if not (x2 < ax1 or x1 > ax2 or y2 < ay1 or y1 > ay2):
                            return True
                    return False
                # Calculate bounds with nw anchor (y is top of text)
                x1 = label_x
                y1 = label_y
                x2 = label_x + est_w
                y2 = label_y + est_h
                tries = 0
                while _overlaps_lab(x1,y1,x2,y2, placed_session_labels) and tries < 4:
                    # Nudge upward to avoid overlaps
                    label_y = max(lane_top + 4, label_y - (est_h + 4))
                    y1 = label_y
                    y2 = label_y + est_h
                    tries += 1
                # Final clamp to keep inside lane
                if label_y < lane_top + 4:
                    label_y = lane_top + 4
                    y1 = label_y
                    y2 = label_y + est_h
                
                # Match marker styling: Arial bold, size 7. Use nw anchor for consistent positioning.
                self.canvas.create_text(label_x, label_y, text=session_label,
                                        fill="white", anchor="nw", font=("Arial", 7, "bold"), tags=("session_layer",))
                placed_session_labels.append((x1, y1, x2, y2))
                # Cache label bounds for selection hit-testing
                try:
                    self.session_label_boxes[s_id] = (x1, y1, x2, y2)
                except Exception:
                    pass
            
            # Extend scrollregion height if needed
            if max_y_drawn + 80 > int(self.canvas.cget('height')):
                self.canvas.config(scrollregion=(0, 0, max_x, max_y_drawn + 100))

            # Store unpadded frame bounds separately for proximity checks on click
            try:
                self.session_frame_bounds = {
                    s_id: tuple(b) for s_id, b in session_bounds.items()
                }
            except Exception:
                self.session_frame_bounds = {}

            # Store padded bounds for selection, but expand X to full lane width so lanes are targetable anywhere horizontally
            try:
                full_x1 = 0
                # Extend session lane target width to full timeline length (audio/events)
                pad = 0 if (getattr(self, 'audio_file', None) and float(getattr(self, 'audio_duration', 0.0)) > 0.0) else 100
                full_x2 = max(self.canvas.winfo_width(), int(max_time * max(1e-6, self.zoom_level)) + pad)
            except Exception:
                full_x1, full_x2 = 0, 10000
            self.session_bounds = {
                s_id: (full_x1, full_x2, b[2] - padding - hover_padding, b[3] + padding + hover_padding)
                for s_id, b in session_bounds.items() if b[0] != float('inf')
            }
            # Store lane bands for hover/drop targeting, spanning full width
            try:
                self.session_lane_bands = {s_id: (full_x1, full_x2, t, b) for s_id, (t, b) in lane_bands.items()}
            except Exception:
                self.session_lane_bands = {}

            # Always define at least two Art-Net index lane bands; size them to wrap content
            try:
                min_lanes = 2
                used = sorted(set(index_by_session.values()))
                max_index = max(used) if used else (min_lanes - 1)
                max_index = max(max_index, min_lanes - 1)
                # Include all created lanes to ensure empty lanes persist when deselected
                if hasattr(self, 'created_artnet_lanes') and self.created_artnet_lanes:
                    max_index = max(max_index, max(self.created_artnet_lanes))
                # Build inverse map: index -> sessions assigned to it
                sessions_by_index = {}
                for sid, idx in index_by_session.items():
                    sessions_by_index.setdefault(idx, []).append(sid)

                index_bands = {}
                for i in range(0, max_index + 1):
                    if i in sessions_by_index:
                        # Wrap the vertical span of all sessions in this lane
                        tops = []
                        bottoms = []
                        for sid in sessions_by_index[i]:
                            try:
                                t, b = lane_bands.get(sid, (None, None))
                                if t is None or b is None:
                                    continue
                                tops.append(int(t))
                                bottoms.append(int(b))
                            except Exception:
                                pass
                        if tops and bottoms:
                            # Expand lane band to include session labels drawn above the boxes
                            lane_top = max(0, min(tops) - 24)
                            lane_bottom = max(bottoms) + 24
                        else:
                            base_offset = base_y + i * lane_height
                            lane_top = base_offset - 30
                            lane_bottom = lane_top + 60
                    else:
                        # Empty lane placeholder height
                        base_offset = base_y + i * lane_height
                        lane_top = base_offset - 30
                        lane_bottom = lane_top + 60
                    try:
                        x2_for_bg = draw_x2 if (getattr(self, 'audio_file', None) and float(getattr(self, 'audio_duration', 0.0)) > 0.0) else full_x2
                    except Exception:
                        x2_for_bg = full_x2
                    index_bands[i] = (full_x1, x2_for_bg, lane_top, lane_bottom)
                self.index_lane_bands = index_bands
                # Draw faint background lanes to indicate target areas; cap visually to audio end if present
                for idx, (x1i, x2i, t_y, b_y) in index_bands.items():
                    is_active = (getattr(self, 'active_lane_index', None) == idx)
                    outline = "mediumpurple" if is_active else "purple"
                    width = 2 if is_active else 1
                    # Solid background band similar to marker lanes
                    # Cap background width to draw_x2 (computed from max_time) when audio is loaded
                    try:
                        cap_to = draw_x2 if (getattr(self, 'audio_file', None) and float(getattr(self, 'audio_duration', 0.0)) > 0.0) else x2i
                    except Exception:
                        cap_to = x2i
                    self.canvas.create_rectangle(
                        x1i, t_y, cap_to, b_y,
                        fill="#151515", outline=outline, width=width, tags=("artnet_lane_bg",)
                    )
                    # Use custom lane name if set, otherwise default
                    custom_name = getattr(self, 'lane_names', {}).get(idx)
                    if custom_name:
                        label = custom_name + (" • Active" if is_active else "")
                    else:
                        label = f"Art-Net Lane {idx+1}" + (" • Active" if is_active else "")
                    # Match MIDI lane title styling and placement above the lane
                    # Raise lane title text higher above the band
                    self.canvas.create_text(
                        8, t_y - 32,
                        text=label, fill="mediumpurple", anchor="nw", font=("Arial", 9, "bold"),
                        tags=(f"lane_label_{idx}",)
                    )
                # Clamp active_lane_index to an existing band
                try:
                    if getattr(self, 'active_lane_index', None) is not None:
                        if self.active_lane_index not in self.index_lane_bands:
                            self.active_lane_index = min_lanes - 1 if (min_lanes - 1) in self.index_lane_bands else 0
                except Exception:
                    pass
            except Exception:
                self.index_lane_bands = {}

            # Ensure sessions are above marker lines visually
            try:
                self.canvas.tag_raise('session_layer')
            except Exception:
                pass
        
        # (Loop region moved to bottom of draw order so it sits on top)
        
        # Draw markers
        if self.markers:
            for marker in self.markers:
                marker_x = marker["t"] * self.zoom_level
                marker_label = marker["label"]
                # Draw marker line
                self.canvas.create_line(marker_x, 0, marker_x, canvas_height, fill="yellow", width=2, dash=(4, 4))
                # Draw marker label at top
                self.canvas.create_text(marker_x + 3, 5, text=marker_label, fill="yellow", anchor="nw", font=("Arial", 8, "bold"))
        
        # Draw SMPTE markers section (just below waveform if present)
        # Renamed to "Timecode" to reflect SMPTE/MTC support
        if getattr(self, 'smpte_markers', []):
            try:
                smpte_section_top, smpte_section_bottom = self._lane_layout.get('smpte', (100, 180))
            except Exception:
                smpte_section_top, smpte_section_bottom = 100, 180
            smpte_center = (smpte_section_top + smpte_section_bottom) / 2

            left_padding = 14
            self.canvas.create_rectangle(0, smpte_section_top, draw_x2, smpte_section_bottom,
                                        fill="#0f0f0f", outline="#87cefa", width=2)
            self.canvas.create_text(left_padding, smpte_section_top - 22, text="Timecode",
                                   fill="#87cefa", anchor="nw", font=("Arial", 9, "bold"))

            self.smpte_marker_boxes = {}
            for idx, sm in enumerate(self.smpte_markers):
                marker_x = sm.get("t", 0.0) * self.zoom_level
                name = sm.get("name", "Timecode")
                source = sm.get("source", "smpte").upper()  # "SMPTE" or "MTC"
                is_master = sm.get("is_master", False)
                duration = float(sm.get("duration", 1.0))
                duration_width = max(8, duration * self.zoom_level)
                block_height = 24
                is_selected = (self.selected_smpte_marker == idx)
                
                # Color coding: MTC=purple, SMPTE=blue
                if source == "MTC":
                    outline_color = "magenta" if is_selected else "#9370db"
                    fill_color = "#8b008b" if is_selected else "#483d8b"
                else:
                    outline_color = "white" if is_selected else "#87cefa"
                    fill_color = "#4682b4" if is_selected else "#2f4f4f"
                
                # Draw thicker outline for master lane
                outline_width = 3 if is_master else (2 if is_selected else 1)
                
                self.canvas.create_rectangle(
                    marker_x - 2, smpte_center - block_height,
                    marker_x + duration_width, smpte_center + block_height,
                    fill=fill_color, outline=outline_color, width=outline_width,
                    tags=f"smpte_{idx}"
                )
                self.canvas.create_line(marker_x, smpte_section_top, marker_x, smpte_section_bottom,
                                       fill=outline_color, width=2, dash=(2, 2))
                # Label inside the block showing name and source type
                info = f"{name} [{source}]"
                if is_master:
                    info += " ★"  # Star indicates master lane
                max_label_chars = 28
                if len(info) > max_label_chars:
                    info = info[:max_label_chars-1] + "…"
                self.canvas.create_text(
                    marker_x + 6, smpte_center,
                    text=info,
                    fill="white",
                    anchor="w",
                    font=("Arial", 9, "bold")
                )
                self.smpte_marker_boxes[idx] = (
                    marker_x - 2, smpte_center - block_height,
                    marker_x + duration_width, smpte_center + block_height
                )
        else:
            self.smpte_marker_boxes = {}

        # Draw TTS markers section (below SMPTE)
        if getattr(self, 'tts_markers', []):
            try:
                tts_section_top, tts_section_bottom = self._lane_layout.get('tts', (0, 0))
            except Exception:
                tts_section_top, tts_section_bottom = 0, 0
            tts_section_center = (tts_section_top + tts_section_bottom) / 2

            left_padding = 14
            self.canvas.create_rectangle(0, tts_section_top, draw_x2, tts_section_bottom,
                                        fill="#11110a", outline="goldenrod", width=2)
            # Rename lane label to TTS
            self.canvas.create_text(left_padding, tts_section_top - 22, text="TTS",
                                   fill="goldenrod", anchor="nw", font=("Arial", 9, "bold"))

            self.tts_marker_boxes = {}
            placed_tts_labels = []
            for idx, ttm in enumerate(self.tts_markers):
                marker_x = ttm.get('t', 0.0) * self.zoom_level
                text_preview = str(ttm.get('text',''))
                if len(text_preview) > 24:
                    text_preview = text_preview[:23] + '…'
                # Use duration if known to size the block; default small width
                try:
                    dur = float(ttm.get('duration', 0.0))
                except Exception:
                    dur = 0.0
                block_width = max(20, dur * self.zoom_level)
                block_height = 20
                is_selected = (getattr(self, 'selected_tts_marker', None) == idx)
                outline_color = "white" if is_selected else "goldenrod"
                fill_color = "orange" if is_selected else "darkorange"
                self.canvas.create_rectangle(
                    marker_x - 2, tts_section_center - block_height,
                    marker_x + block_width, tts_section_center + block_height,
                    fill=fill_color, outline=outline_color, width=2 if is_selected else 1,
                    tags=f"tts_{idx}"
                )
                self.canvas.create_line(marker_x, tts_section_top, marker_x, tts_section_bottom,
                                       fill="goldenrod", width=2, dash=(2, 2))
                # Label with text preview (stagger to avoid overlap)
                info = text_preview
                max_label_chars = 18
                if len(info) > max_label_chars:
                    info = info[:max_label_chars-1] + "…"
                below = (idx % 2 == 0)
                label_y = tts_section_center + (block_height + 10 if below else -(block_height + 10))
                label_x = marker_x
                est_w = max(20, 7 * len(info))
                est_h = 12
                def _overlaps_t(x1,y1,x2,y2, boxes):
                    for (ax1,ay1,ax2,ay2) in boxes:
                        if not (x2 < ax1 or x1 > ax2 or y2 < ay1 or y1 > ay2):
                            return True
                    return False
                x1 = label_x
                y1 = label_y - est_h
                x2 = label_x + est_w
                y2 = label_y
                if _overlaps_t(x1,y1,x2,y2, placed_tts_labels):
                    below = not below
                    label_y = tts_section_center + (block_height + 10 if below else -(block_height + 10))
                    y1 = label_y - est_h
                    y2 = label_y
                if _overlaps_t(x1,y1,x2,y2, placed_tts_labels):
                    label_y += (10 if below else -10)
                    y1 = label_y - est_h
                    y2 = label_y
                try:
                    min_cy = tts_section_top + 6 + est_h/2
                    max_cy = tts_section_bottom - 6 - est_h/2
                    if label_y < min_cy:
                        label_y = min_cy
                    elif label_y > max_cy:
                        label_y = max_cy
                except Exception:
                    pass
                self.canvas.create_text(label_x, label_y, text=info,
                                       fill="white", anchor="w", font=("Arial", 7, "bold"))
                placed_tts_labels.append((label_x, y1, x2, y2))
                self.tts_marker_boxes[idx] = (
                    marker_x - 2, tts_section_center - block_height,
                    marker_x + block_width, tts_section_center + block_height
                )
        else:
            self.tts_marker_boxes = {}

        if self.osc_markers:
            try:
                osc_section_top, osc_section_bottom = self._lane_layout.get('osc', (0, 0))
            except Exception:
                osc_section_top, osc_section_bottom = 0, 0
            osc_section_center = (osc_section_top + osc_section_bottom) / 2

            # Draw section background and label: place label ABOVE the lane like Art-Net sessions
            left_padding = 14
            self.canvas.create_rectangle(0, osc_section_top, draw_x2, osc_section_bottom,
                                        fill="#111111", outline="deepskyblue", width=2)
            self.canvas.create_text(left_padding, osc_section_top - 22, text="OSC Markers",
                                   fill="deepskyblue", anchor="nw", font=("Arial", 9, "bold"))

            # Track OSC marker bounds for click selection
            self.osc_marker_boxes = {}
            # Track placed label boxes to avoid overlap
            placed_osc_labels = []  # list of (x1,y1,x2,y2)

            for idx, osc in enumerate(self.osc_markers):
                marker_x = osc.get("t", 0.0) * self.zoom_level
                name = osc.get("name", "OSC")
                address = osc.get("address", "/")
                # Draw a fixed-size block (match MIDI marker height/visual size)
                block_width = 20
                block_height = 20
                is_selected = (self.selected_osc_marker == idx)
                outline_color = "white" if is_selected else "deepskyblue"
                fill_color = "dodgerblue" if is_selected else "steelblue"
                self.canvas.create_rectangle(
                    marker_x - 2, osc_section_center - block_height,
                    marker_x + block_width, osc_section_center + block_height,
                    fill=fill_color, outline=outline_color, width=2 if is_selected else 1,
                    tags=f"osc_{idx}"
                )
                # Vertical line
                self.canvas.create_line(marker_x, osc_section_top, marker_x, osc_section_bottom,
                                       fill="deepskyblue", width=2, dash=(2, 2))
                # Label with name (stagger + collision flip)
                info = name if name else "OSC"
                # Basic truncation to avoid extremely long overflow
                max_label_chars = 18
                if len(info) > max_label_chars:
                    info = info[:max_label_chars-1] + "…"
                # Alternating baseline: even below, odd above
                below = (idx % 2 == 0)
                label_y = osc_section_center + (block_height + 10 if below else -(block_height + 10))
                label_x = marker_x
                # Compute tentative bounding box (approximate width)
                # Assume ~7px per char at this font size
                est_w = max(20, 7 * len(info))
                est_h = 12
                def overlaps(x1,y1,x2,y2, boxes):
                    for (ax1,ay1,ax2,ay2) in boxes:
                        if not (x2 < ax1 or x1 > ax2 or y2 < ay1 or y1 > ay2):
                            return True
                    return False
                # Try flip if overlapping
                x1 = label_x
                y1 = label_y - est_h
                x2 = label_x + est_w
                y2 = label_y
                if overlaps(x1,y1,x2,y2, placed_osc_labels):
                    below = not below
                    label_y = osc_section_center + (block_height + 10 if below else -(block_height + 10))
                    y1 = label_y - est_h
                    y2 = label_y
                # Final small vertical nudge if still overlapping
                if overlaps(x1,y1,x2,y2, placed_osc_labels):
                    label_y += (10 if below else -10)
                    y1 = label_y - est_h
                    y2 = label_y
                # Clamp label inside lane vertically
                try:
                    min_cy = osc_section_top + 6 + est_h/2
                    max_cy = osc_section_bottom - 6 - est_h/2
                    if label_y < min_cy:
                        label_y = min_cy
                    elif label_y > max_cy:
                        label_y = max_cy
                except Exception:
                    pass
                self.canvas.create_text(label_x, label_y, text=info,
                                       fill="white", anchor="w", font=("Arial", 7, "bold"))
                placed_osc_labels.append((label_x, y1, x2, y2))
                self.osc_marker_boxes[idx] = (
                    marker_x - 2, osc_section_center - block_height,
                    marker_x + block_width, osc_section_center + block_height
                )
        else:
            self.osc_marker_boxes = {}

        # Draw MIDI markers section
        if self.midi_markers:
            try:
                midi_section_top, midi_section_bottom = self._lane_layout.get('midi', (0, 0))
            except Exception:
                midi_section_top, midi_section_bottom = 0, 0
            midi_section_center = (midi_section_top + midi_section_bottom) / 2
            
            # Draw section background and label: place label ABOVE the lane like Art-Net sessions
            left_padding = 14
            self.canvas.create_rectangle(0, midi_section_top, draw_x2, midi_section_bottom,
                                        fill="gray15", outline="purple", width=2)
            self.canvas.create_text(left_padding, midi_section_top - 22, text="MIDI Markers", 
                                   fill="mediumpurple", anchor="nw", font=("Arial", 9, "bold"))
            
            # Track MIDI marker bounds for click selection
            self.midi_marker_boxes = {}
            placed_midi_labels = []
            
            # Draw each MIDI marker
            for idx, midi_marker in enumerate(self.midi_markers):
                marker_x = midi_marker["t"] * self.zoom_level
                note = midi_marker["note"]
                velocity = midi_marker["velocity"]
                channel = midi_marker["channel"]
                duration = midi_marker.get("duration", 0.1)
                label = midi_marker.get("label", "")
                
                # Draw marker block showing duration
                duration_width = max(8, duration * self.zoom_level)
                block_height = 20
                
                # Determine if this marker is selected
                is_selected = (self.selected_midi_marker == idx)
                outline_color = "white" if is_selected else "purple"
                fill_color = "magenta" if is_selected else "mediumpurple"
                
                # Draw block
                self.canvas.create_rectangle(
                    marker_x - 2, midi_section_center - block_height, 
                    marker_x + duration_width, midi_section_center + block_height,
                    fill=fill_color, outline=outline_color, width=2 if is_selected else 1,
                    tags=f"midi_{idx}"
                )
                
                # Draw vertical marker line
                self.canvas.create_line(marker_x, midi_section_top, marker_x, midi_section_bottom,
                                       fill="purple", width=2, dash=(2, 2))
                
                # Label with MIDI info (stagger + collision flip)
                info_text = f"N{note}"
                if label:
                    info_text = f"{label} ({info_text})"
                max_label_chars = 18
                if len(info_text) > max_label_chars:
                    info_text = info_text[:max_label_chars-1] + "…"
                below = (idx % 2 == 0)
                label_y = midi_section_center + (block_height + 10 if below else -(block_height + 10))
                label_x = marker_x
                est_w = max(20, 7 * len(info_text))
                est_h = 12
                def overlaps_m(x1,y1,x2,y2):
                    for (ax1,ay1,ax2,ay2) in placed_midi_labels:
                        if not (x2 < ax1 or x1 > ax2 or y2 < ay1 or y1 > ay2):
                            return True
                    return False
                x1 = label_x
                y1 = label_y - est_h
                x2 = label_x + est_w
                y2 = label_y
                if overlaps_m(x1,y1,x2,y2):
                    below = not below
                    label_y = midi_section_center + (block_height + 10 if below else -(block_height + 10))
                    y1 = label_y - est_h
                    y2 = label_y
                if overlaps_m(x1,y1,x2,y2):
                    label_y += (10 if below else -10)
                    y1 = label_y - est_h
                    y2 = label_y
                # Clamp label inside lane vertically
                try:
                    min_cy = midi_section_top + 6 + est_h/2
                    max_cy = midi_section_bottom - 6 - est_h/2
                    if label_y < min_cy:
                        label_y = min_cy
                    elif label_y > max_cy:
                        label_y = max_cy
                except Exception:
                    pass
                self.canvas.create_text(label_x, label_y, text=info_text,
                                       fill="mediumpurple", anchor="w", font=("Arial", 7, "bold"))
                placed_midi_labels.append((label_x, y1, x2, y2))
                
                # Store bounds for click detection
                self.midi_marker_boxes[idx] = (
                    marker_x - 2, midi_section_center - block_height,
                    marker_x + duration_width, midi_section_center + block_height
                )
        else:
            # Initialize empty if no MIDI markers
            self.midi_marker_boxes = {}

            # Tooltip on hover for OSC markers
            def _maybe_show_osc_tooltip(event=None):
                try:
                    cx = self.canvas.canvasx(event.x)
                    cy = self.canvas.canvasy(event.y)
                    if hasattr(self, 'osc_marker_boxes') and self.osc_marker_boxes:
                        for idx, (x1, y1, x2, y2) in self.osc_marker_boxes.items():
                            if x1 <= cx <= x2 and y1 <= cy <= y2 and 0 <= idx < len(self.osc_markers):
                                m = self.osc_markers[idx]
                                txt = f"{m.get('name','OSC')}\n{m.get('ip','')}:{m.get('port',0)}\n{m.get('address','/')} {m.get('args', [])}"
                                # Use absolute screen coords for tooltip placement
                                self._show_osc_tooltip(self.root.winfo_pointerx(), self.root.winfo_pointery(), txt)
                                return
                    self._hide_osc_tooltip()
                except Exception:
                    pass

            try:
                self.canvas.bind('<Motion>', _maybe_show_osc_tooltip)
            except Exception:
                pass
        
        # Ensure only one playhead is visible
        try:
            self.canvas.delete("playhead")
        except Exception:
            pass
        playhead_x = self.playhead_pos * self.zoom_level
        # Extend playhead to full content bottom like loop region
        try:
            lanes_bottom = max((b for (_t, b) in getattr(self, '_lane_layout', {}).values()), default=0)
        except Exception:
            lanes_bottom = 0
        try:
            sessions_bottom = max((b for (_x1, _x2, _t, b) in getattr(self, 'session_lane_bands', {}).values()), default=0)
        except Exception:
            sessions_bottom = 0
        artnet_base = int(getattr(self, '_artnet_base_y', 0))
        content_bottom = max(canvas_height, lanes_bottom + 50, sessions_bottom + 80, artnet_base + 60)
        self.canvas.create_line(playhead_x, 0, playhead_x, content_bottom, fill="red", width=2, tags="playhead")
        # After all drawing, ensure Art-Net sessions are above marker lanes, then draw loop region on top
        try:
            self.canvas.tag_raise('session_layer')
            self.canvas.tag_raise('playhead')
        except Exception:
            pass
        # Draw loop region LAST so it overlays everything
        if self.loop_enabled and self.loop_end > self.loop_start:
            loop_start_x = self.loop_start * self.zoom_level
            loop_end_x = self.loop_end * self.zoom_level
            try:
                lanes_bottom = max((b for (_t, b) in getattr(self, '_lane_layout', {}).values()), default=0)
            except Exception:
                lanes_bottom = 0
            try:
                sessions_bottom = max((b for (_x1, _x2, _t, b) in getattr(self, 'session_lane_bands', {}).values()), default=0)
            except Exception:
                sessions_bottom = 0
            artnet_base = int(getattr(self, '_artnet_base_y', 0))
            content_bottom = max(canvas_height, lanes_bottom + 50, sessions_bottom + 80, artnet_base + 60)

            # Lighter overlay color
            loop_fill = "#a5f5a5"  # light green
            # Draw overlay rectangle
            self.loop_rect_id = self.canvas.create_rectangle(
                loop_start_x, 0, loop_end_x, content_bottom,
                fill=loop_fill, stipple="gray12", outline="", tags=("loop_overlay",)
            )
            # Draw loop boundaries
            self.loop_in_id = self.canvas.create_line(loop_start_x, 0, loop_start_x, content_bottom, fill="lime", width=3, tags=("loop_in_handle", "loop_handle", "loop_overlay"))
            self.loop_out_id = self.canvas.create_line(loop_end_x, 0, loop_end_x, content_bottom, fill="lime", width=3, tags=("loop_out_handle", "loop_handle", "loop_overlay"))
            # Labels
            self.canvas.create_text(loop_start_x + 5, content_bottom - 20, text="LOOP IN", fill="lime", anchor="w", font=("Arial", 9, "bold"), tags=("loop_overlay",))
            self.canvas.create_text(loop_end_x - 5, content_bottom - 20, text="LOOP OUT", fill="lime", anchor="e", font=("Arial", 9, "bold"), tags=("loop_overlay",))
            try:
                self.canvas.tag_raise('loop_overlay')
            except Exception:
                pass
        # Expand scrollregion to include marker lanes and Art-Net base if needed
        try:
            lanes_bottom = 0
            try:
                lanes_bottom = max((b for (_t, b) in getattr(self, '_lane_layout', {}).values()), default=0)
            except Exception:
                pass
            sessions_bottom = 0
            try:
                sessions_bottom = max((b for (_x1, _x2, _t, b) in getattr(self, 'session_lane_bands', {}).values()), default=0)
            except Exception:
                pass
            artnet_base = int(getattr(self, '_artnet_base_y', 0))
            final_bottom = max(canvas_height, lanes_bottom + 50, sessions_bottom + 80, artnet_base + 60)
            # max_x was computed earlier for horizontal extent
            self.canvas.config(scrollregion=(0, 0, max_x, final_bottom))
        except Exception:
            pass
        
        self.waveform_cached = True  # Mark as cached after first full draw
    
    def _blend_color(self, color1, color2, ratio):
        """Blend two colors by ratio (0.0 = color1, 1.0 = color2)."""
        try:
            # Simple color name to approximation
            color_map = {
                'cyan': (0, 255, 255), 'magenta': (255, 0, 255), 'yellow': (255, 255, 0),
                'orange': (255, 165, 0), 'lime': (0, 255, 0), 'deeppink': (255, 20, 147),
                'deepskyblue': (0, 191, 255), 'violet': (238, 130, 238), 'gray': (128, 128, 128),
                'black': (0, 0, 0), 'white': (255, 255, 255)
            }
            rgb1 = color_map.get(color1.lower(), (128, 128, 128))
            rgb2 = color_map.get(color2.lower(), (0, 0, 0))
            
            r = int(rgb1[0] * (1 - ratio) + rgb2[0] * ratio)
            g = int(rgb1[1] * (1 - ratio) + rgb2[1] * ratio)
            b = int(rgb1[2] * (1 - ratio) + rgb2[2] * ratio)
            
            return f'#{r:02x}{g:02x}{b:02x}'
        except:
            return color1
    
    def _draw_waveform(self, canvas_width, canvas_height, max_time):
        """Draw audio waveform on the canvas (optimized with LOD and viewport culling)."""
        if not self.audio_data or len(self.audio_data) == 0:
            return
        
        waveform_height = min(100, canvas_height // 3)
        waveform_y_top = 30
        waveform_y_bottom = waveform_y_top + waveform_height
        waveform_center = (waveform_y_top + waveform_y_bottom) / 2
        
        # Draw background for full timeline width, not just visible area
        pad = 0 if (getattr(self, 'audio_file', None) and float(getattr(self, 'audio_duration', 0.0)) > 0.0) else 100
        total_width = int(max_time * self.zoom_level) + pad
        # Draw background with very dark color for maximum contrast
        self.canvas.create_rectangle(0, waveform_y_top, total_width, waveform_y_bottom, 
                                     fill="#0a0a15", outline="#1e3a5f")
        
        # Draw reference lines for amplitude levels
        for amp in [0.25, 0.5, 0.75]:
            y_ref = waveform_center - (amp * waveform_height / 2)
            self.canvas.create_line(0, y_ref, total_width, y_ref, fill="#1a1a30", width=1, dash=(1, 3))
            y_ref = waveform_center + (amp * waveform_height / 2)
            self.canvas.create_line(0, y_ref, total_width, y_ref, fill="#1a1a30", width=1, dash=(1, 3))
        
        # Draw zero line
        self.canvas.create_line(0, waveform_center, total_width, waveform_center, 
                               fill="#2a2a40", width=1)
        
        # Calculate visible viewport
        self._calculate_viewport_bounds()
        lod_level = self._get_lod_level()
        
        # Always use full detail for best visualization
        step = 1
        
        # Calculate visible pixel range with extra buffer to prevent blank areas
        visible_start_x = max(0, int(self._viewport_start_time * self.zoom_level) - 50)
        visible_end_x = min(total_width, int(self._viewport_end_time * self.zoom_level) + 50)
        
        # Pre-calculate waveform data with peak detection
        waveform_points_pos = []  # Points for positive (top) waveform
        waveform_points_neg = []  # Points for negative (bottom) waveform
        peak_points = []  # Highlight peaks
        
        for i in range(visible_start_x, visible_end_x, step):
            time_at_pixel = i / self.zoom_level
            if time_at_pixel > max_time:
                break
            
            sample_idx = int((time_at_pixel / self.audio_duration) * len(self.audio_data)) if self.audio_duration > 0 else 0
            sample_idx = max(0, min(sample_idx, len(self.audio_data) - 1))
            
            # Get peak values in window for accurate representation
            try:
                # Adaptive window size based on zoom for perfect detail
                samples_per_pixel = max(1, int(len(self.audio_data) / (max_time * self.zoom_level)))
                window_size = max(1, samples_per_pixel)
                end_idx = min(sample_idx + window_size, len(self.audio_data))
                window = self.audio_data[sample_idx:end_idx]
                
                if len(window) > 0:
                    # Get actual min and max in window for true waveform shape
                    max_val = max(window) / 32768.0
                    min_val = min(window) / 32768.0
                    # Track if this is a significant peak
                    is_peak = max(abs(max_val), abs(min_val)) > 0.7
                else:
                    sample_val = self.audio_data[sample_idx] / 32768.0
                    max_val = max(0, sample_val)
                    min_val = min(0, sample_val)
                    is_peak = abs(sample_val) > 0.7
            except:
                sample_val = self.audio_data[sample_idx] / 32768.0
                max_val = max(0, sample_val)
                min_val = min(0, sample_val)
                is_peak = abs(sample_val) > 0.7
            
            # Clamp values
            max_val = max(0.0, min(1.0, max_val))
            min_val = max(-1.0, min(0.0, min_val))
            
            # Apply moderate compression for visibility without losing punch
            max_val = (max_val ** 0.8) if max_val > 0.01 else max_val * 2.0
            min_val = -((abs(min_val) ** 0.8) if abs(min_val) > 0.01 else abs(min_val) * 2.0)
            
            # Calculate Y positions
            y_positive = waveform_center - (max_val * (waveform_height / 2))
            y_negative = waveform_center - (min_val * (waveform_height / 2))
            
            waveform_points_pos.append((i, y_positive))
            waveform_points_neg.append((i, y_negative))
            
            if is_peak:
                peak_points.append((i, y_positive, y_negative))
        
        # Draw filled waveform with amplitude-based coloring
        if len(waveform_points_pos) > 1:
            # Create filled polygon for positive waveform
            poly_points_pos = [(visible_start_x, waveform_center)]
            poly_points_pos.extend(waveform_points_pos)
            poly_points_pos.append((waveform_points_pos[-1][0], waveform_center))
            
            # Create filled polygon for negative waveform
            poly_points_neg = [(visible_start_x, waveform_center)]
            poly_points_neg.extend(waveform_points_neg)
            poly_points_neg.append((waveform_points_neg[-1][0], waveform_center))
            
            # Draw filled shapes with vibrant colors
            try:
                # Base fill
                self.canvas.create_polygon(poly_points_pos, fill="#0099cc", outline="", smooth=False)
                self.canvas.create_polygon(poly_points_neg, fill="#0099cc", outline="", smooth=False)
                
                # Add amplitude-based coloring for outline
                for j in range(len(waveform_points_pos) - 1):
                    x1, y1 = waveform_points_pos[j]
                    x2, y2 = waveform_points_pos[j + 1]
                    # Distance from center determines color brightness
                    amplitude = abs(y1 - waveform_center) / (waveform_height / 2)
                    if amplitude > 0.6:
                        color = "#00ffff"  # Bright cyan for loud
                    elif amplitude > 0.3:
                        color = "#00ddff"  # Medium cyan
                    else:
                        color = "#0099cc"  # Darker cyan for quiet
                    self.canvas.create_line(x1, y1, x2, y2, fill=color, width=2)
                
                for j in range(len(waveform_points_neg) - 1):
                    x1, y1 = waveform_points_neg[j]
                    x2, y2 = waveform_points_neg[j + 1]
                    amplitude = abs(y1 - waveform_center) / (waveform_height / 2)
                    if amplitude > 0.6:
                        color = "#00ffff"
                    elif amplitude > 0.3:
                        color = "#00ddff"
                    else:
                        color = "#0099cc"
                    self.canvas.create_line(x1, y1, x2, y2, fill=color, width=2)
                
                # Highlight peaks with bright yellow
                for x, y_top, y_bot in peak_points:
                    self.canvas.create_line(x, y_top, x, y_bot, fill="#ffff00", width=1)
                    
            except:
                # Fallback to line drawing with amplitude colors
                for j in range(len(waveform_points_pos) - 1):
                    x1, y1 = waveform_points_pos[j]
                    x2, y2 = waveform_points_pos[j + 1]
                    amplitude = abs(y1 - waveform_center) / (waveform_height / 2)
                    color = "#00ffff" if amplitude > 0.5 else "#00aacc"
                    self.canvas.create_line(x1, y1, x2, y2, fill=color, width=2)
                
                for j in range(len(waveform_points_neg) - 1):
                    x1, y1 = waveform_points_neg[j]
                    x2, y2 = waveform_points_neg[j + 1]
                    amplitude = abs(y1 - waveform_center) / (waveform_height / 2)
                    color = "#00ffff" if amplitude > 0.5 else "#00aacc"
                    self.canvas.create_line(x1, y1, x2, y2, fill=color, width=2)
    
    def _update_timeline_canvas(self):
        """Periodically update canvas (single scheduler)."""
        try:
            # Update canvas if playing OR if SMPTE is locked and updating playhead
            should_update = self.is_playing
            
            # Also update if SMPTE is enabled and locked (even if not playing)
            if not should_update:
                try:
                    # Check if SMPTE status shows locked
                    if hasattr(self, 'smpte_status_var'):
                        smpte_status = str(self.smpte_status_var.get())
                        should_update = ("locked" in smpte_status)
                except Exception:
                    pass
            
            if should_update:
                # Avoid stacking multiple draws in the same tick
                self._update_canvas_view()
        except Exception:
            pass
        # Re-arm scheduler
        self.root.after(30, self._update_timeline_canvas)
    
    # ==========================================================================
    # ART-NET CAPTURE MONITOR (TESTED & WORKING - DO NOT MODIFY)
    # ==========================================================================
    # This is the live packet capture loop. During recording, packets are stored
    # as raw (time, universe, bytes) tuples for maximum speed - NO processing.
    # Conversion to timeline events happens AFTER recording via
    # _convert_raw_captures_to_events() method.
    # ==========================================================================
    def _start_dmx_monitor(self):
        """Start listening for incoming DMX."""
        self.dmx_monitor_running = True
        
        # Packet counters for diagnostics
        self._capture_recv_count = 0
        self._capture_start_time = None
        self._raw_dmx_data = None  # Raw bytes for fast display
        self._capture_raw_events = []  # Store raw bytes during recording (fast)

        def monitor():
            import select
            import struct
            
            sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            # Maximize receive buffer (8MB)
            try:
                sock.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 8 * 1024 * 1024)
            except Exception:
                pass
            try:
                sock.bind((self.network_interface, 6454))
            except Exception as e:
                err_msg = f"Failed to bind to {self.network_interface}: {e}"
                self.root.after(0, lambda m=err_msg: messagebox.showerror("DMX Monitor", m))
                return

            # NON-BLOCKING socket for maximum speed
            sock.setblocking(False)
            _unpack_universe = struct.Struct('<H').unpack
            
            try:
                while self.dmx_monitor_running:
                    # Use select to wait for data with short timeout
                    readable, _, _ = select.select([sock], [], [], 0.01)  # 10ms
                    
                    if not readable:
                        continue
                    
                    # DRAIN ALL PENDING PACKETS as fast as possible
                    packets_this_cycle = 0
                    while True:
                        try:
                            data, _ = sock.recvfrom(600)
                            if len(data) < 18 or data[:8] != b"Art-Net\x00":
                                continue
                            
                            self._capture_recv_count += 1
                            packets_this_cycle += 1
                            universe = _unpack_universe(data[14:16])[0]
                            
                            # Update display (just a reference assignment - very fast)
                            if universe == self.selected_universe:
                                self._raw_dmx_data = data[18:18+512]
                            
                            # CAPTURE: Store raw bytes only (NO encoding during capture)
                            if self.recording:
                                # Check universe filter
                                if self.universe_filter_enabled and universe not in self.universe_filter_list:
                                    # Log first few filtered packets
                                    if not hasattr(self, '_filter_log_count'):
                                        self._filter_log_count = 0
                                    if self._filter_log_count < 5:
                                        force_log(f"FILTER: Skipping universe {universe} (filter={self.universe_filter_list})")
                                        self._filter_log_count += 1
                                    continue
                                
                                # Timestamp
                                if self._capture_start_time is None:
                                    self._capture_start_time = time.perf_counter()
                                    self._capture_start_playhead = float(self.playhead_pos)
                                capture_t = self._capture_start_playhead + (time.perf_counter() - self._capture_start_time)
                                
                                # Store raw - NO base64 encoding here (done after recording stops)
                                self._capture_raw_events.append((capture_t, universe, bytes(data)))
                                
                        except BlockingIOError:
                            # No more packets available
                            break
                        except Exception:
                            break
                    
                    # Log periodic stats
                    if self.recording and self._capture_recv_count % 100 == 0:
                        force_log(f"CAPTURE: recv={self._capture_recv_count} raw_stored={len(self._capture_raw_events)}")
                        
            finally:
                sock.close()
        
        threading.Thread(target=monitor, daemon=True).start()

    def _restart_dmx_monitor(self):
        """Restart DMX monitor with current network interface."""
        force_log(f"Restarting DMX monitor on interface {self.network_interface}...")
        self.dmx_monitor_running = False
        # Allow previous thread to exit its recv timeout (100ms timeout + margin)
        self.root.after(200, self._start_dmx_monitor)
    
    def _update_dmx_display(self):
        """Update DMX monitor display with live updates - optimized to only update changed values."""
        universe = self.selected_universe
        
        # Use raw bytes if available (fast path), otherwise fall back to dict
        raw_data = getattr(self, '_raw_dmx_data', None)
        if raw_data:
            # Fast: read directly from bytes
            def get_val(ch):
                return raw_data[ch] if ch < len(raw_data) else 0
        else:
            # Fallback to dict
            values = self.dmx_values.get(universe, {})
            def get_val(ch):
                return values.get(ch + 1, 0)  # dict uses 1-indexed
        
        # Get channels to update (respects filter if enabled)
        channels_to_update = self.dmx_filter_channels if self.dmx_filter_enabled else range(512)
        
        # Only update channels that have changed
        for ch in channels_to_update:
            if ch not in self.dmx_labels:
                continue
            
            val = get_val(ch)
            # Skip if value hasn't changed (optimization)
            if hasattr(self, '_last_dmx_values') and self._last_dmx_values.get(ch) == val:
                continue
            
            value_label = self.dmx_labels[ch]["value"]
            
            # Update value color based on intensity
            if val == 0:
                color = "gray50"
            elif val < 85:
                color = "orange"
            elif val < 170:
                color = "yellow"
            else:
                color = "lime"
            
            value_label.config(text=f"{val:3d}", foreground=color)
            
            # Update bar
            bar = self.dmx_labels[ch]["bar"]
            bar.delete("all")
            # Use current bar canvas width for smoother scaling
            try:
                bw = max(40, int(bar.winfo_width()))
            except Exception:
                bw = 40
            bar_width = int((val / 255.0) * bw)
            if bar_width > 0:
                bar_color = color if val > 0 else "gray20"
                bar.create_rectangle(0, 0, bar_width, 8, fill=bar_color, outline=bar_color)
        
        # Cache current values for next comparison (using raw data now)
        if raw_data:
            self._last_dmx_values = {ch: get_val(ch) for ch in channels_to_update if ch in self.dmx_labels}
    
    def _update_artnet_rate_display(self):
        """Update Art-Net packet rate indicator."""
        try:
            current_count = getattr(self, '_capture_recv_count', 0)
            current_time = time.time()
            
            last_count = getattr(self, '_artnet_rate_last_count', 0)
            last_time = getattr(self, '_artnet_rate_last_time', current_time)
            
            elapsed = current_time - last_time
            if elapsed > 0:
                rate = (current_count - last_count) / elapsed
            else:
                rate = 0
            
            self._artnet_rate_last_count = current_count
            self._artnet_rate_last_time = current_time
            
            # Update label
            if hasattr(self, 'monitor_artnet_rate_label'):
                recording = getattr(self, 'recording', False)
                raw_stored = len(getattr(self, '_capture_raw_events', []))
                
                if recording:
                    text = f"Art-Net: {rate:.0f} pkt/s | Recording: {raw_stored}"
                    color = "#ff4444"  # Red when recording
                else:
                    text = f"Art-Net: {rate:.0f} pkt/s | Total: {current_count}"
                    color = "#00aa00" if rate > 0 else "#888888"
                
                self.monitor_artnet_rate_label.config(text=text, fg=color)
        except Exception:
            pass
        finally:
            # Update every 500ms
            self.root.after(500, self._update_artnet_rate_display)
    
    def _update_dmx_monitor_loop(self):
        """Periodically update DMX monitor display."""
        try:
            # Skip updates during debounce window
            import time as _t
            if getattr(self, "_monitor_debounce_until", 0) and _t.time() < self._monitor_debounce_until:
                pass
            else:
                self._update_dmx_display()
        finally:
            # Lower refresh rate to reduce CPU during universe changes
            interval_ms = int(self.settings.get("dmx_monitor_refresh_ms", 200))
            interval_ms = max(100, min(1000, interval_ms))
            self.root.after(interval_ms, self._update_dmx_monitor_loop)
    
    def _toggle_monitor(self):
        """Toggle DMX monitor visibility."""
        self.monitor_visible = not self.monitor_visible
        
        if self.monitor_visible:
            # Show the monitor by adding it back to the paned window
            if self.monitor_frame not in self.paned_window.panes():
                self.paned_window.add(self.monitor_frame, stretch="always")
        else:
            # Hide the monitor by removing it from the paned window
            if self.monitor_frame in self.paned_window.panes():
                self.paned_window.forget(self.monitor_frame)

    # --- Palette view (OSC/MIDI/TTS shortcuts) ---
    def _show_palette(self):
        """Show the Palette in the monitor area, hiding the DMX monitor widgets."""
        try:
            self.monitor_mode = 'palette'
            try:
                if isinstance(getattr(self, 'settings', None), dict):
                    self.settings['monitor_mode'] = 'palette'
                    self._save_settings()
            except Exception:
                pass
            # Reflect View menu radio state
            try:
                if hasattr(self, 'view_mode_var') and self.view_mode_var:
                    self.view_mode_var.set('palette')
            except Exception:
                pass
            # Ensure monitor frame is visible in the paned window
            try:
                if self.monitor_frame not in self.paned_window.panes():
                    self.paned_window.add(self.monitor_frame, stretch="never")
            except Exception:
                pass
            # Hide monitor-specific widgets
            for attr in ("_monitor_header", "monitor_timecode_container", "monitor_activity_frame",
                         "monitor_channels_header", "monitor_controls_frame", "_monitor_canvas", "_monitor_scrollbar"):
                try:
                    w = getattr(self, attr)
                    if w:
                        w.pack_forget()
                except Exception:
                    pass
            # Build palette UI if not present
            if not getattr(self, "_palette_container", None):
                self._build_palette_ui()
            else:
                try:
                    self._palette_container.pack(fill="both", expand=True)
                except Exception:
                    pass
            # Populate items
            self._refresh_palette()
        except Exception:
            pass

    def _show_channel_monitor(self):
        """Restore the DMX channel monitor in the monitor area, hiding the Palette."""
        try:
            self.monitor_mode = 'monitor'
            try:
                if isinstance(getattr(self, 'settings', None), dict):
                    self.settings['monitor_mode'] = 'monitor'
                    self._save_settings()
            except Exception:
                pass
            # Reflect View menu radio state
            try:
                if hasattr(self, 'view_mode_var') and self.view_mode_var:
                    self.view_mode_var.set('monitor')
            except Exception:
                pass
            # Hide palette widgets
            try:
                if getattr(self, "_palette_container", None):
                    self._palette_container.pack_forget()
                # Remove global palette context binds
                if getattr(self, '_palette_ctx_bound', False):
                    try:
                        self.root.unbind_all("<Button-3>")
                        self.root.unbind_all("<ButtonRelease-3>")
                    except Exception:
                        pass
                    self._palette_ctx_bound = False
            except Exception:
                pass
            # Rebuild monitor layout
            try:
                self._update_dmx_monitor_layout()
            except Exception:
                pass
            # Apply show/hide state for channels grid
            try:
                if hasattr(self, 'monitor_show_channels'):
                    self._apply_show_channels_state()
            except Exception:
                pass
        except Exception:
            pass

    def _build_palette_ui(self):
        """Create the palette container (scrollable) with OSC/MIDI/TTS sections."""
        try:
            container = ttk.Frame(self.monitor_frame, padding=6, style="Panel.TFrame")
            self._palette_container = container
            canvas = tk.Canvas(container, bg=getattr(self, "_c_panel_bg", "#ffffff"), highlightthickness=0, bd=0)
            scrollbar = ttk.Scrollbar(container, orient="vertical", command=canvas.yview)
            inner = ttk.Frame(canvas, padding=6, style="Panel.TFrame")
            inner.bind("<Configure>", lambda e: (canvas.configure(scrollregion=canvas.bbox("all")), None))
            self._palette_inner_window = canvas.create_window((0, 0), window=inner, anchor="nw")
            canvas.configure(yscrollcommand=scrollbar.set)
            self._palette_canvas = canvas
            self._palette_scrollbar = scrollbar
            # Context menu for import/export anywhere in the palette
            try:
                menu = tk.Menu(container, tearoff=0)
                menu.add_command(label="Import Shortcuts…", command=self._import_shortcuts)
                menu.add_command(label="Export Shortcuts…", command=self._export_shortcuts)
                def _show_ctx(e):
                    try:
                        menu.tk_popup(e.x_root, e.y_root)
                    finally:
                        try:
                            menu.grab_release()
                        except Exception:
                            pass
                # Bind right-click on container, canvas, and inner area
                for w in (container, canvas, inner):
                    try:
                        w.bind("<Button-3>", _show_ctx)
                    except Exception:
                        pass
            except Exception:
                pass
            # Keep inner window width synced with canvas for proper wrapping
            try:
                def _on_canvas_cfg(e):
                    try:
                        canvas.itemconfigure(self._palette_inner_window, width=e.width)
                        # Reflow all sections when width changes
                        self._reflow_palette_section('osc')
                        self._reflow_palette_section('midi')
                        self._reflow_palette_section('tts')
                    except Exception:
                        pass
                canvas.bind('<Configure>', _on_canvas_cfg)
            except Exception:
                pass
            # Pack
            canvas.pack(side="left", fill="both", expand=True)
            scrollbar.pack(side="right", fill="y")
            # Sections: OSC, MIDI, TTS
            sections = {}
            def _mk_section(title):
                frm = ttk.LabelFrame(inner, text=title, style="Panel.TLabelframe")
                frm.pack(fill="x", pady=6)
                grid = ttk.Frame(frm, padding=6, style="Panel.TFrame")
                grid.pack(fill="x")
                # Bind context menu on section containers as well
                try:
                    frm.bind("<Button-3>", _show_ctx)
                    frm.bind("<ButtonRelease-3>", _show_ctx)
                    grid.bind("<Button-3>", _show_ctx)
                    grid.bind("<ButtonRelease-3>", _show_ctx)
                except Exception:
                    pass
                return frm, grid
            osc_frm, osc_grid = _mk_section("OSC Shortcuts")
            midi_frm, midi_grid = _mk_section("MIDI Shortcuts")
            tts_frm, tts_grid = _mk_section("TTS Shortcuts")
            sections['osc'] = osc_grid
            sections['midi'] = midi_grid
            sections['tts'] = tts_grid
            self._palette_sections = sections
            # Track items per section for responsive reflow
            self._palette_items = {'osc': [], 'midi': [], 'tts': []}
            # Reflow on container resize
            try:
                osc_grid.bind('<Configure>', lambda e: self._reflow_palette_section('osc'))
                midi_grid.bind('<Configure>', lambda e: self._reflow_palette_section('midi'))
                tts_grid.bind('<Configure>', lambda e: self._reflow_palette_section('tts'))
            except Exception:
                pass
            # Bind context menu to section grids too
            try:
                for w in (osc_frm, osc_grid, midi_frm, midi_grid, tts_frm, tts_grid):
                    w.bind('<Button-3>', _show_ctx)
            except Exception:
                pass
            # Mouse wheel scroll
            def _on_mousewheel(event):
                try:
                    # Only scroll palette if mouse is over the palette container
                    if not hasattr(self, '_palette_container') or not self._palette_container.winfo_exists():
                        return
                    # Check if palette mode is active
                    if str(getattr(self, 'monitor_mode', 'monitor')) != 'palette':
                        return
                    # Check if mouse is over the palette container
                    widget = event.widget
                    while widget:
                        if widget == self._palette_container:
                            delta = int(-1 * (event.delta / 120))
                            self._palette_canvas.yview_scroll(delta, "units")
                            return 'break'
                        try:
                            widget = widget.master
                        except:
                            break
                except Exception:
                    pass
            try:
                self._palette_canvas.bind_all("<MouseWheel>", _on_mousewheel)
            except Exception:
                pass
            # Show container
            container.pack(fill="both", expand=True)
            # Global right-click binding gated to palette area (helps capture child widgets)
            try:
                def _show_ctx_global(e):
                    try:
                        if str(getattr(self, 'monitor_mode', 'monitor')) != 'palette':
                            return
                        cx = int(self._palette_container.winfo_rootx())
                        cy = int(self._palette_container.winfo_rooty())
                        cw = int(self._palette_container.winfo_width())
                        ch = int(self._palette_container.winfo_height())
                        if cx <= int(e.x_root) <= cx + cw and cy <= int(e.y_root) <= cy + ch:
                            menu.tk_popup(e.x_root, e.y_root)
                            try:
                                menu.grab_release()
                            except Exception:
                                pass
                    except Exception:
                        pass
                self.root.bind_all("<Button-3>", _show_ctx_global)
                self.root.bind_all("<ButtonRelease-3>", _show_ctx_global)
                self._palette_ctx_bound = True
            except Exception:
                pass
        except Exception:
            pass

    def _refresh_palette(self):
        """Populate OSC/MIDI/TTS sections from current timeline markers."""
        try:
            if not getattr(self, '_palette_sections', None):
                return
            # Clear existing items
            for grid in self._palette_sections.values():
                try:
                    for w in grid.winfo_children():
                        w.destroy()
                except Exception:
                    pass
            # Reset tracked items
            try:
                for k in ('osc','midi','tts'):
                    self._palette_items[k] = []
            except Exception:
                pass
            # Helper to create an item (icon + title) with drag bindings
            def _create_item(parent, item_type, title, payload, section_key):
                holder = ttk.Frame(parent, padding=4, style="Panel.TFrame")
                ic = tk.Canvas(holder, width=40, height=40, bg=getattr(self, "_c_panel_bg", "#ffffff"), highlightthickness=0)
                lbl = tk.Label(holder, text=str(title), bg=getattr(self, "_c_panel_bg", "#ffffff"), fg=getattr(self, "_c_fg", "#000000"))
                lbl.pack(side="bottom", pady=(2, 0))
                # Draw placeholder icon by type and keep shape id for direct bindings
                try:
                    shape_id = None
                    if item_type == 'osc':
                        shape_id = ic.create_oval(8, 8, 32, 32, fill="#80d8ff", outline="#1976d2")
                    elif item_type == 'midi':
                        shape_id = ic.create_rectangle(8, 8, 32, 32, fill="mediumpurple", outline="#4a148c")
                    else:  # tts
                        shape_id = ic.create_polygon(8, 32, 20, 8, 32, 32, fill="#fb8c00", outline="#e65100")
                except Exception:
                    shape_id = None
                ic.pack(side="top")
                # Drag preview helpers
                def _update_drag_preview(x_root, y_root):
                    try:
                        cx = int(self.canvas.winfo_rootx())
                        cy = int(self.canvas.winfo_rooty())
                        local_x = int(x_root) - cx
                        local_y = int(y_root) - cy
                        canvas_x = self.canvas.canvasx(local_x)
                        canvas_y = self.canvas.canvasy(local_y)
                        # Cursor: indicate dragging
                        try:
                            self.root.configure(cursor="hand2")
                        except Exception:
                            pass
                        # Create preview item lazily
                        if not getattr(self, '_palette_drag_preview_id', None):
                            color_fill = '#80d8ff' if item_type == 'osc' else ('mediumpurple' if item_type == 'midi' else '#fb8c00')
                            color_outline = '#1976d2' if item_type == 'osc' else ('#4a148c' if item_type == 'midi' else '#e65100')
                            if item_type == 'osc':
                                self._palette_drag_preview_id = self.canvas.create_oval(canvas_x-10, canvas_y-10, canvas_x+10, canvas_y+10, fill=color_fill, outline=color_outline)
                            elif item_type == 'midi':
                                self._palette_drag_preview_id = self.canvas.create_rectangle(canvas_x-10, canvas_y-10, canvas_x+10, canvas_y+10, fill=color_fill, outline=color_outline)
                            else:
                                self._palette_drag_preview_id = self.canvas.create_polygon(canvas_x-10, canvas_y+8, canvas_x, canvas_y-10, canvas_x+10, canvas_y+8, fill=color_fill, outline=color_outline)
                        else:
                            # Move existing preview
                            try:
                                if item_type == 'osc':
                                    self.canvas.coords(self._palette_drag_preview_id, canvas_x-10, canvas_y-10, canvas_x+10, canvas_y+10)
                                elif item_type == 'midi':
                                    self.canvas.coords(self._palette_drag_preview_id, canvas_x-10, canvas_y-10, canvas_x+10, canvas_y+10)
                                else:
                                    self.canvas.coords(self._palette_drag_preview_id, canvas_x-10, canvas_y+8, canvas_x, canvas_y-10, canvas_x+10, canvas_y+8)
                            except Exception:
                                pass
                        # Drop guide line when inside timeline
                        try:
                            cx = int(self.canvas.winfo_rootx())
                            cy = int(self.canvas.winfo_rooty())
                            cw = int(self.canvas.winfo_width())
                            ch = int(self.canvas.winfo_height())
                            if cx <= int(x_root) <= cx + cw and cy <= int(y_root) <= cy + ch:
                                if not getattr(self, '_palette_drop_line_id', None):
                                    self._palette_drop_line_id = self.canvas.create_line(canvas_x, 0, canvas_x, ch, fill="#ff7043", width=2, dash=(4,2))
                                else:
                                    self.canvas.coords(self._palette_drop_line_id, canvas_x, 0, canvas_x, ch)
                            else:
                                if getattr(self, '_palette_drop_line_id', None):
                                    try:
                                        self.canvas.delete(self._palette_drop_line_id)
                                    except Exception:
                                        pass
                                    self._palette_drop_line_id = None
                        except Exception:
                            pass
                    except Exception:
                        pass
                def _clear_drag_preview():
                    try:
                        if getattr(self, '_palette_drag_preview_id', None):
                            try:
                                self.canvas.delete(self._palette_drag_preview_id)
                            except Exception:
                                pass
                            self._palette_drag_preview_id = None
                        if getattr(self, '_palette_drop_line_id', None):
                            try:
                                self.canvas.delete(self._palette_drop_line_id)
                            except Exception:
                                pass
                            self._palette_drop_line_id = None
                        try:
                            self.root.configure(cursor="")
                        except Exception:
                            pass
                    except Exception:
                        pass
                # Drag handlers
                def _start_drag(e):
                    try:
                        self._dragging_palette_item = {"type": item_type, "payload": payload}
                        _update_drag_preview(e.x_root, e.y_root)
                    except Exception:
                        pass
                def _drag_motion(e):
                    _update_drag_preview(e.x_root, e.y_root)
                def _end_drag(e):
                    try:
                        info = getattr(self, '_dragging_palette_item', None)
                        self._dragging_palette_item = None
                        # Clear visuals
                        _clear_drag_preview()
                        if not info:
                            return
                        # Determine if mouse is over timeline canvas
                        cx = int(self.canvas.winfo_rootx())
                        cy = int(self.canvas.winfo_rooty())
                        cw = int(self.canvas.winfo_width())
                        ch = int(self.canvas.winfo_height())
                        x = int(e.x_root)
                        y = int(e.y_root)
                        if not (cx <= x <= cx + cw and cy <= y <= cy + ch):
                            return
                        # Convert root coords to canvas x
                        try:
                            local_x = x - cx
                            canvas_x = self.canvas.canvasx(local_x)
                            z = float(self.zoom_level) if getattr(self, 'zoom_level', None) else 1.0
                            t = max(0.0, float(canvas_x) / max(0.0001, z))
                            typ = info.get('type')
                            data = info.get('payload') or {}
                            self._save_undo_state()
                            if typ == 'osc':
                                new_marker = {
                                    "t": t,
                                    "name": str(data.get("name", "OSC")),
                                    "ip": str(data.get("ip", "127.0.0.1")),
                                    "port": int(data.get("port", 8000)),
                                    "address": str(data.get("address", "/")),
                                    "args": list(data.get("args", [])),
                                }
                                self.osc_markers.append(new_marker)
                                self.osc_markers.sort(key=lambda m: m.get("t", 0.0))
                            elif typ == 'midi':
                                new_marker = {
                                    "t": t,
                                    "name": str(data.get("name", "MIDI")),
                                    "note": int(data.get("note", 60)),
                                    "velocity": int(data.get("velocity", 100)),
                                    "channel": int(data.get("channel", 1)),
                                    "duration": float(data.get("duration", 0.1)),
                                    "label": str(data.get("label", "")),
                                }
                                self.midi_markers.append(new_marker)
                                self.midi_markers.sort(key=lambda m: m.get("t", 0.0))
                            else:  # tts
                                new_marker = {
                                    "t": t,
                                    "text": str(data.get("text", ""))[:200],
                                    "device": str(data.get("device", "")),
                                    "cached_file": None,
                                }
                                self.tts_markers.append(new_marker)
                                self.tts_markers.sort(key=lambda m: m.get("t", 0.0))
                            self.waveform_cached = False
                            self._update_canvas_view()
                        except Exception:
                            pass
                    except Exception:
                        pass
                # Ctrl+Click to trigger now (send OSC/MIDI or play TTS)
                def _trigger_now(_e=None):
                    try:
                        # Cancel any drag visuals and state
                        try:
                            _clear_drag_preview()
                            self._dragging_palette_item = None
                        except Exception:
                            pass
                        if item_type == 'osc':
                            ip = str(payload.get('ip', '127.0.0.1'))
                            port = int(payload.get('port', 8000))
                            address = str(payload.get('address', '/'))
                            args = list(payload.get('args', []))
                            self._send_osc(ip, port, address, args)
                        elif item_type == 'midi':
                            note = int(payload.get('note', 60))
                            velocity = int(payload.get('velocity', 100))
                            channel = int(payload.get('channel', 1))
                            duration = float(payload.get('duration', 0.1))
                            self._send_midi_note(note, velocity, channel, duration)
                        else:  # tts
                            self._play_tts(payload)
                    except Exception:
                        pass
                    return 'break'
                # Double-click to edit the original marker
                def _edit_from_palette(_e=None):
                    try:
                        # Cancel any drag visuals
                        self._dragging_palette_item = None
                        _clear_drag_preview()
                        if item_type == 'osc':
                            idx = self.osc_markers.index(payload) if payload in self.osc_markers else None
                            if idx is not None:
                                self.root.after(0, lambda: self._edit_osc_marker(idx))
                        elif item_type == 'midi':
                            idx = self.midi_markers.index(payload) if payload in self.midi_markers else None
                            if idx is not None:
                                self.root.after(0, lambda: self._edit_midi_marker(idx))
                        else:
                            idx = self.tts_markers.index(payload) if payload in self.tts_markers else None
                            if idx is not None:
                                self.root.after(0, lambda: self._edit_tts_marker(idx))
                    except Exception:
                        pass
                # Bind events for both the canvas and label
                for w in (ic, lbl):
                    try:
                        w.bind("<ButtonPress-1>", _start_drag)
                        w.bind("<B1-Motion>", _drag_motion)
                        w.bind("<ButtonRelease-1>", _end_drag)
                        w.bind("<Double-Button-1>", _edit_from_palette)
                        w.bind("<Control-Button-1>", _trigger_now)
                    except Exception:
                        pass
                # Bind events directly to the shape inside the canvas, so clicks on the icon itself work
                try:
                    if shape_id is not None:
                        ic.tag_bind(shape_id, '<ButtonPress-1>', _start_drag)
                        ic.tag_bind(shape_id, '<B1-Motion>', _drag_motion)
                        ic.tag_bind(shape_id, '<ButtonRelease-1>', _end_drag)
                        ic.tag_bind(shape_id, '<Double-Button-1>', _edit_from_palette)
                        ic.tag_bind(shape_id, '<Control-Button-1>', _trigger_now)
                except Exception:
                    pass
                # Track item and return holder for layout
                try:
                    self._palette_items[section_key].append(holder)
                except Exception:
                    pass
                return holder
            # Track seen names/texts to avoid duplicate shortcuts in the palette
            seen_osc = set()
            seen_midi = set()
            seen_tts = set()
            # Populate OSC
            try:
                # From presets first (stable names)
                for nm, p in (getattr(self, 'osc_presets', {}) if bool(getattr(self, 'show_presets_in_palette', True)) else {}).items():
                    ttl = str(nm)
                    if ttl in seen_osc:
                        continue
                    seen_osc.add(ttl)
                    payload = {
                        "name": ttl,
                        "ip": str(p.get('ip', '127.0.0.1')),
                        "port": int(p.get('port', 8000)),
                        "address": str(p.get('address', '/')),
                        "args": list(p.get('args', [])),
                        # dummy time to keep payload shape; not used on drop
                        "t": float(p.get('t', 0.0))
                    }
                    _create_item(self._palette_sections['osc'], 'osc', ttl, payload, 'osc')
                # Then unique markers by name
                for m in getattr(self, 'osc_markers', []):
                    title = str(m.get('name', 'OSC'))
                    if title in seen_osc:
                        continue
                    seen_osc.add(title)
                    _create_item(self._palette_sections['osc'], 'osc', title, m, 'osc')
            except Exception:
                pass
            # Populate MIDI
            try:
                # From presets
                for nm, p in (getattr(self, 'midi_presets', {}) if bool(getattr(self, 'show_presets_in_palette', True)) else {}).items():
                    ttl = str(nm)
                    if ttl in seen_midi:
                        continue
                    seen_midi.add(ttl)
                    payload = {
                        "name": ttl,
                        "note": int(p.get('note', 60)),
                        "velocity": int(p.get('velocity', 100)),
                        "channel": int(p.get('channel', 1)),
                        "duration": float(p.get('duration', 0.1)),
                        "label": str(p.get('label', '')),
                        "t": float(p.get('t', 0.0))
                    }
                    _create_item(self._palette_sections['midi'], 'midi', ttl, payload, 'midi')
                # Then unique markers (prefer explicit name; else derive)
                for m in getattr(self, 'midi_markers', []):
                    # Prefer explicit name; else derive a stable display name
                    ttl = str(m.get('name')) if m.get('name') else (f"Note {m.get('note',60)} Ch {m.get('channel',1)}")
                    if ttl in seen_midi:
                        continue
                    seen_midi.add(ttl)
                    _create_item(self._palette_sections['midi'], 'midi', ttl, m, 'midi')
            except Exception:
                pass
            # Populate TTS
            try:
                # From presets
                for p in (list(getattr(self, 'tts_presets', []) or []) if bool(getattr(self, 'show_presets_in_palette', True)) else []):
                    txt_full = str(p.get('text', ''))
                    if txt_full in seen_tts:
                        continue
                    seen_tts.add(txt_full)
                    disp = (txt_full[:17] + '…') if len(txt_full) > 18 else (txt_full or 'TTS')
                    payload = {
                        "text": txt_full,
                        "device": str(p.get('device', '')),
                        "t": float(p.get('t', 0.0)),
                        "cached_file": None
                    }
                    _create_item(self._palette_sections['tts'], 'tts', disp, payload, 'tts')
                # Then unique markers by full text
                for m in getattr(self, 'tts_markers', []):
                    txt = str(m.get('text', ''))
                    # Deduplicate by full text (avoid collisions from truncated display)
                    if txt in seen_tts:
                        continue
                    seen_tts.add(txt)
                    if len(txt) > 18:
                        txt = txt[:17] + '…'
                    _create_item(self._palette_sections['tts'], 'tts', txt or 'TTS', m, 'tts')
            except Exception:
                pass
            # Initial reflow after populate
            try:
                self._reflow_palette_section('osc')
                self._reflow_palette_section('midi')
                self._reflow_palette_section('tts')
            except Exception:
                pass
        except Exception:
            pass

    def _reflow_palette_section(self, section_key):
        """Responsive layout of palette items into a grid that wraps based on width."""
        try:
            if not getattr(self, '_palette_sections', None):
                return
            parent = self._palette_sections.get(section_key)
            items = self._palette_items.get(section_key, [])
            if not parent or not items:
                return
            # Compute columns based on available width; assume each tile ~120px including padding
            w = parent.winfo_width()
            tile_w = 120
            cols = max(1, int((w - 16) / tile_w)) if w and w > 0 else 3
            # Clear any existing grid positions
            for child in parent.winfo_children():
                try:
                    child.grid_forget()
                except Exception:
                    pass
            # Apply grid layout
            for idx, holder in enumerate(items):
                r = idx // cols
                c = idx % cols
                try:
                    holder.grid(row=r, column=c, padx=4, pady=4, sticky='nw')
                except Exception:
                    pass
            # Configure columns for even stretch
            try:
                for c in range(cols):
                    parent.grid_columnconfigure(c, weight=1)
            except Exception:
                pass
        except Exception:
            pass

    def _export_shortcuts(self):
        """Export current shortcuts (presets + unique markers) to a JSON file."""
        try:
            from tkinter import filedialog
        except Exception:
            filedialog = None
        try:
            data = {
                "osc_shortcuts": [],
                "midi_shortcuts": [],
                "tts_shortcuts": []
            }
            # OSC from presets
            try:
                for nm, p in (getattr(self, 'osc_presets', {}) or {}).items():
                    data["osc_shortcuts"].append({
                        "name": str(nm),
                        "ip": str(p.get('ip', '127.0.0.1')),
                        "port": int(p.get('port', 8000)),
                        "address": str(p.get('address', '/')),
                        "args": list(p.get('args', []))
                    })
            except Exception:
                pass
            # OSC unique from markers by name if not already present
            try:
                existing_names = {s.get('name') for s in data["osc_shortcuts"]}
                for m in getattr(self, 'osc_markers', []):
                    nm = str(m.get('name', 'OSC'))
                    if nm in existing_names:
                        continue
                    existing_names.add(nm)
                    data["osc_shortcuts"].append({
                        "name": nm,
                        "ip": str(m.get('ip', '127.0.0.1')),
                        "port": int(m.get('port', 8000)),
                        "address": str(m.get('address', '/')),
                        "args": list(m.get('args', []))
                    })
            except Exception:
                pass
            # MIDI from presets
            try:
                for nm, p in (getattr(self, 'midi_presets', {}) or {}).items():
                    data["midi_shortcuts"].append({
                        "name": str(nm),
                        "note": int(p.get('note', 60)),
                        "velocity": int(p.get('velocity', 100)),
                        "channel": int(p.get('channel', 1)),
                        "duration": float(p.get('duration', 0.1)),
                        "label": str(p.get('label', ''))
                    })
            except Exception:
                pass
            # MIDI unique markers by name/derived title if not already present
            try:
                existing_m = {s.get('name') for s in data["midi_shortcuts"]}
                for m in getattr(self, 'midi_markers', []):
                    nm = str(m.get('name')) if m.get('name') else (f"Note {m.get('note',60)} Ch {m.get('channel',1)}")
                    if nm in existing_m:
                        continue
                    existing_m.add(nm)
                    data["midi_shortcuts"].append({
                        "name": nm,
                        "note": int(m.get('note', 60)),
                        "velocity": int(m.get('velocity', 100)),
                        "channel": int(m.get('channel', 1)),
                        "duration": float(m.get('duration', 0.1)),
                        "label": str(m.get('label', ''))
                    })
            except Exception:
                pass
            # TTS from presets
            try:
                for p in list(getattr(self, 'tts_presets', []) or []):
                    data["tts_shortcuts"].append({
                        "text": str(p.get('text', '')),
                        "device": str(p.get('device', ''))
                    })
            except Exception:
                pass
            # TTS unique from markers by full text
            try:
                existing_t = {s.get('text') for s in data["tts_shortcuts"]}
                for m in getattr(self, 'tts_markers', []):
                    txt = str(m.get('text', ''))
                    if txt in existing_t:
                        continue
                    existing_t.add(txt)
                    data["tts_shortcuts"].append({
                        "text": txt,
                        "device": str(m.get('device', ''))
                    })
            except Exception:
                pass
            # Choose file
            file_path = None
            try:
                if filedialog:
                    file_path = filedialog.asksaveasfilename(
                        title="Export Shortcuts",
                        defaultextension=".shortcuts.json",
                        filetypes=[("Shortcut files", "*.shortcuts.json"), ("JSON", "*.json"), ("All files", "*.*")]
                    )
            except Exception:
                file_path = None
            if not file_path:
                return
            import json
            with open(file_path, 'w') as f:
                json.dump(data, f, indent=2)
            try:
                self._show_status(f"Exported shortcuts to {file_path}")
            except Exception:
                pass
        except Exception as e:
            try:
                debug_log(f"ERROR: Export shortcuts failed: {e}")
            except Exception:
                pass

    def _import_shortcuts(self):
        """Import shortcuts from a JSON file and merge into presets, then refresh palette."""
        try:
            from tkinter import filedialog
        except Exception:
            filedialog = None
        file_path = None
        try:
            if filedialog:
                file_path = filedialog.askopenfilename(
                    title="Import Shortcuts",
                    filetypes=[("Shortcut files", "*.shortcuts.json"), ("JSON", "*.json"), ("All files", "*.*")]
                )
        except Exception:
            file_path = None
        if not file_path:
            return
        try:
            import json
            with open(file_path, 'r') as f:
                data = json.load(f)
            # Track counts for feedback
            added_osc = 0
            added_midi = 0
            added_tts = 0
            # Merge OSC (support both shortcut list and presets dict)
            try:
                if not hasattr(self, 'osc_presets'):
                    self.osc_presets = {}
                if isinstance(data.get('osc_presets'), dict):
                    for nm, p in data.get('osc_presets', {}).items():
                        self.osc_presets[str(nm)] = {
                            'ip': str(p.get('ip', '127.0.0.1')),
                            'port': int(p.get('port', 8000)),
                            'address': str(p.get('address', '/')),
                            'args': list(p.get('args', []))
                        }
                        added_osc += 1
                for s in list(data.get('osc_shortcuts', []) or []):
                    nm = str(s.get('name')) if s.get('name') else f"OSC {s.get('address','/')}"
                    self.osc_presets[nm] = {
                        'ip': str(s.get('ip', '127.0.0.1')),
                        'port': int(s.get('port', 8000)),
                        'address': str(s.get('address', '/')),
                        'args': list(s.get('args', []))
                    }
                    added_osc += 1
            except Exception:
                pass
            # Merge MIDI (support both shortcut list and presets dict)
            try:
                if not hasattr(self, 'midi_presets'):
                    self.midi_presets = {}
                if isinstance(data.get('midi_presets'), dict):
                    for nm, p in data.get('midi_presets', {}).items():
                        self.midi_presets[str(nm)] = {
                            'note': int(p.get('note', 60)),
                            'velocity': int(p.get('velocity', 100)),
                            'channel': int(p.get('channel', 1)),
                            'duration': float(p.get('duration', 0.1)),
                            'label': str(p.get('label', ''))
                        }
                        added_midi += 1
                for s in list(data.get('midi_shortcuts', []) or []):
                    nm = str(s.get('name')) if s.get('name') else f"Note {int(s.get('note',60))} Ch {int(s.get('channel',1))}"
                    self.midi_presets[nm] = {
                        'note': int(s.get('note', 60)),
                        'velocity': int(s.get('velocity', 100)),
                        'channel': int(s.get('channel', 1)),
                        'duration': float(s.get('duration', 0.1)),
                        'label': str(s.get('label', ''))
                    }
                    added_midi += 1
            except Exception:
                pass
            # Merge TTS (support both shortcut list and presets list)
            try:
                if not hasattr(self, 'tts_presets'):
                    self.tts_presets = []
                # Deduplicate by text
                existing_txts = {str(p.get('text','')) for p in self.tts_presets}
                for p in list(data.get('tts_presets', []) or []):
                    txt = str(p.get('text', ''))
                    if txt and txt not in existing_txts:
                        existing_txts.add(txt)
                        self.tts_presets.append({'text': txt, 'device': str(p.get('device', ''))})
                        added_tts += 1
                for s in list(data.get('tts_shortcuts', []) or []):
                    txt = str(s.get('text', ''))
                    if txt and txt not in existing_txts:
                        existing_txts.add(txt)
                        self.tts_presets.append({'text': txt, 'device': str(s.get('device', ''))})
                        added_tts += 1
            except Exception:
                pass
            # Persist presets in settings and refresh palette
            try:
                if isinstance(getattr(self, 'settings', None), dict):
                    self.settings['osc_presets'] = getattr(self, 'osc_presets', {})
                    self.settings['midi_presets'] = getattr(self, 'midi_presets', {})
                    self.settings['tts_presets'] = getattr(self, 'tts_presets', [])
                    self._save_settings()
            except Exception:
                pass
            try:
                # Show presets so imported shortcuts appear in the palette immediately
                self.show_presets_in_palette = True
                # Ensure palette is visible, then refresh items
                if str(getattr(self, 'monitor_mode', 'monitor')) != 'palette':
                    self._show_palette()
                # Small delay to ensure palette UI is constructed before populate
                try:
                    self.root.after(10, self._refresh_palette)
                except Exception:
                    self._refresh_palette()
                # Feedback on counts
                total_added = int(added_osc + added_midi + added_tts)
                self._show_status(f"Imported {total_added} shortcuts ({added_osc} OSC, {added_midi} MIDI, {added_tts} TTS)")
            except Exception:
                pass
        except Exception as e:
            try:
                debug_log(f"ERROR: Import shortcuts failed: {e}")
            except Exception:
                pass
    
    @staticmethod
    def _format_time(seconds):
        """Format seconds as MM:SS.mmm"""
        td = timedelta(seconds=seconds)
        total_seconds = int(td.total_seconds())
        millis = int((seconds - total_seconds) * 1000)
        mins = total_seconds // 60
        secs = total_seconds % 60
        return f"{mins}:{secs:02d}.{millis:03d}"


def run_gui():
    """Launch the timeline editor GUI."""
    root = tk.Tk()
    app = TimelineEditorGUI(root)
    root.mainloop()


if __name__ == "__main__":
    run_gui()
