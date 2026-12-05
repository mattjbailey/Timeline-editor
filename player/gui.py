"""
Timeline Player GUI

Professional cue-based playback system with:
- Cue list management
- GO/STOP/PANIC controls
- Trigger support (OSC, MIDI, Timecode)
- Primary/Backup redundancy
- Matching look and feel with Timeline Editor
"""
"""
Timeline Player GUI

Professional cue-based playback system with:
- Cue list management
- GO/STOP/PANIC controls
- Trigger support (OSC, MIDI, Timecode)
- Primary/Backup redundancy
- Matching look and feel with Timeline Editor
"""


import tkinter as tk
from tkinter import ttk, messagebox, filedialog
import os
import sys
import json
import threading
import time
import socket
import base64
from typing import Optional, Dict, List, Any

# Add parent to path for shared imports
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from shared.settings import SettingsManager, TIMELINE_DEFAULTS
from shared.theme import get_theme, apply_theme_to_tk, Theme, LIGHT_THEME, DARK_THEME
from shared.cuesheet import Cuesheet, Cue, Trigger, TriggerType, CueState
from shared.artnet import ArtNetSender
from shared.osc_io import OSCClient, OSCServer, osc_available
from shared.midi_io import MIDISender, MIDIReceiver, get_midi_outputs, get_midi_inputs, midi_available
from shared.timecode import Timecode, format_time_display
from shared.audio import AudioPlayer, get_audio_devices, audio_available

# Video playback support (optional - requires VLC)
try:
    from shared.video_player import VideoPlayer, VideoPreviewFrame, get_monitors, is_video_file, get_media_formats, get_media_duration
    HAS_VIDEO = True
except ImportError:
    HAS_VIDEO = False
    VideoPlayer = None
    VideoPreviewFrame = None
    get_monitors = lambda: []
    is_video_file = lambda x: False
    get_media_formats = lambda: [("Audio files", "*.wav;*.mp3;*.flac;*.ogg;*.m4a;*.aac")]
    get_media_duration = None

# Import timeline format for loading .timeline files
try:
    from timeline.format import load_timeline
except ImportError:
    def load_timeline(path):
        """Fallback timeline loader."""
        import gzip
        if path.endswith('.gz'):
            with gzip.open(path, 'rt', encoding='utf-8') as f:
                return json.load(f)
        else:
            with open(path, 'r', encoding='utf-8') as f:
                return json.load(f)

# LTC decoder for SMPTE timecode input
try:
    from timeline.ltc_decoder_smart import SmartLTCDecoder
    HAS_LTC_DECODER = True
except ImportError:
    HAS_LTC_DECODER = False
    SmartLTCDecoder = None

# Audio input for SMPTE/LTC
try:
    import sounddevice as sd
    import numpy as np
    HAS_SOUNDDEVICE = True
except ImportError:
    HAS_SOUNDDEVICE = False
    sd = None
    np = None

# MIDI input for MTC (mido is optional)
try:
    import mido
    HAS_MIDO = True
except ImportError:
    HAS_MIDO = False
    mido = None

# Lighting Designer imports for effect playback
try:
    from lighting_designer.effect_engine import create_effect_engine, EffectParameters
    from lighting_designer.models import LightingProject, EffectLayer
    from lighting_designer.artnet import get_artnet_output
    from shared.effect_executor import EffectExecutor
    HAS_LIGHTING_ENGINE = True
except ImportError:
    HAS_LIGHTING_ENGINE = False
    create_effect_engine = None
    EffectParameters = None
    LightingProject = None
    EffectLayer = None
    get_artnet_output = None
    EffectExecutor = None


# =============================================================================
# HELPER FUNCTIONS
# =============================================================================

def get_network_interfaces():
    """
    Get available network interfaces/IP addresses.
    
    Returns:
        List of IP addresses available on this machine.
    """
    interfaces = ['0.0.0.0']  # Always include "all interfaces"
    
    try:
        # Get hostname and all associated IPs
        hostname = socket.gethostname()
        host_ips = socket.gethostbyname_ex(hostname)[2]
        for ip in host_ips:
            if ip not in interfaces:
                interfaces.append(ip)
    except Exception:
        pass
    
    # Also try to get interfaces by connecting to an external address
    # This finds the default route interface
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.settimeout(0.1)
        s.connect(('8.8.8.8', 80))
        local_ip = s.getsockname()[0]
        s.close()
        if local_ip not in interfaces:
            interfaces.append(local_ip)
    except Exception:
        pass
    
    # Always add localhost
    if '127.0.0.1' not in interfaces:
        interfaces.append('127.0.0.1')
    
    return interfaces


def bind_mousewheel_to_canvas(canvas, widget=None):
    """
    Bind mouse wheel scrolling to a canvas.
    
    Args:
        canvas: The tk.Canvas to scroll
        widget: Optional widget to bind events on (defaults to canvas)
    """
    target = widget or canvas
    
    def _on_mousewheel(event):
        # Windows uses event.delta, Linux uses event.num
        if event.delta:
            canvas.yview_scroll(int(-1 * (event.delta / 120)), "units")
        elif event.num == 4:
            canvas.yview_scroll(-1, "units")
        elif event.num == 5:
            canvas.yview_scroll(1, "units")
    
    # Bind to canvas and all children
    def _bind_to_widget(w):
        w.bind("<MouseWheel>", _on_mousewheel)  # Windows
        w.bind("<Button-4>", _on_mousewheel)    # Linux scroll up
        w.bind("<Button-5>", _on_mousewheel)    # Linux scroll down
    
    _bind_to_widget(target)
    
    # Also bind to the canvas itself
    if widget:
        _bind_to_widget(canvas)
    
    # Bind when entering/leaving to handle focus
    def _bind_children(event):
        for child in canvas.winfo_children():
            _bind_to_widget(child)
            for subchild in child.winfo_children():
                _bind_to_widget(subchild)
    
    canvas.bind("<Enter>", _bind_children)


# =============================================================================
# DIALOG CLASSES
# =============================================================================

class CueEditorDialog:
    """Dialog for editing cue properties."""
    
    def __init__(self, parent, cue: Cue, theme, on_save=None, settings=None, cuesheet=None, cue_index: int = -1):
        self.parent = parent
        self.cue = cue
        self.theme = theme
        self.on_save = on_save
        self.settings = settings
        self.cuesheet = cuesheet  # For duplicate cue number validation
        self.cue_index = cue_index  # Index of this cue (to exclude self when checking duplicates)
        self.result = None
        
        self._create_dialog()
    
    def _create_dialog(self):
        """Create the dialog window."""
        self.dialog = tk.Toplevel(self.parent)
        self.dialog.title(f"Edit Cue {self.cue.number}")
        self.dialog.geometry("550x750")
        self.dialog.minsize(500, 600)
        self.dialog.transient(self.parent)
        self.dialog.grab_set()
        self.dialog.configure(bg=self.theme.bg)
        
        # Main container with scrollbar
        canvas = tk.Canvas(self.dialog, bg=self.theme.bg, highlightthickness=0)
        scrollbar = ttk.Scrollbar(self.dialog, orient="vertical", command=canvas.yview)
        self.main_frame = tk.Frame(canvas, bg=self.theme.bg, padx=20, pady=20)
        
        self.main_frame.bind("<Configure>", 
            lambda e: canvas.configure(scrollregion=canvas.bbox("all")))
        
        canvas.create_window((0, 0), window=self.main_frame, anchor="nw", width=520)
        canvas.configure(yscrollcommand=scrollbar.set)
        
        canvas.pack(side="left", fill="both", expand=True)
        scrollbar.pack(side="right", fill="y")
        
        # Enable mouse wheel scrolling
        bind_mousewheel_to_canvas(canvas, self.main_frame)
        
        # Build form sections
        self._create_basic_section()
        self._create_timeline_section()
        self._create_timing_section()
        self._create_triggers_section()
        self._create_outputs_section()
        self._create_buttons()
        
        # Center dialog
        self.dialog.update_idletasks()
        x = self.parent.winfo_x() + (self.parent.winfo_width() - 550) // 2
        y = self.parent.winfo_y() + (self.parent.winfo_height() - 750) // 2
        self.dialog.geometry(f"+{x}+{y}")
    
    def _create_section_header(self, text: str):
        """Create a section header."""
        frame = tk.Frame(self.main_frame, bg=self.theme.bg)
        frame.pack(fill="x", pady=(15, 5))
        
        tk.Label(frame, text=text, font=("Segoe UI", 10, "bold"),
                 bg=self.theme.bg, fg=self.theme.fg).pack(anchor="w")
        
        # Separator line
        sep = tk.Frame(frame, height=1, bg=self.theme.entry_border)
        sep.pack(fill="x", pady=(5, 0))
        
        return frame
    
    def _create_field(self, label: str, var, field_type="entry", width=30, **kwargs):
        """Create a labeled form field."""
        frame = tk.Frame(self.main_frame, bg=self.theme.bg)
        frame.pack(fill="x", pady=5)
        
        tk.Label(frame, text=label, width=15, anchor="w",
                 bg=self.theme.bg, fg=self.theme.fg).pack(side="left")
        
        if field_type == "entry":
            widget = tk.Entry(frame, textvariable=var, width=width,
                             bg=self.theme.entry_bg, fg=self.theme.entry_fg,
                             insertbackground=self.theme.fg)
            widget.pack(side="left", fill="x", expand=True)
        elif field_type == "spinbox":
            widget = tk.Spinbox(frame, textvariable=var, width=10,
                               bg=self.theme.entry_bg, fg=self.theme.entry_fg,
                               **kwargs)
            widget.pack(side="left")
        elif field_type == "check":
            widget = tk.Checkbutton(frame, variable=var,
                                   bg=self.theme.bg, fg=self.theme.fg,
                                   activebackground=self.theme.bg,
                                   selectcolor=self.theme.entry_bg)
            widget.pack(side="left")
        elif field_type == "combo":
            widget = ttk.Combobox(frame, textvariable=var, width=width-3, **kwargs)
            widget.pack(side="left", fill="x", expand=True)
        
        return frame
    
    def _create_basic_section(self):
        """Create basic info section."""
        self._create_section_header("Basic Information")
        
        # Cue number
        self.number_var = tk.StringVar(value=self.cue.number)
        self._create_field("Cue Number:", self.number_var)
        
        # Cue name
        self.name_var = tk.StringVar(value=self.cue.name)
        self._create_field("Name:", self.name_var)
        
        # Description
        self.desc_var = tk.StringVar(value=self.cue.description)
        self._create_field("Description:", self.desc_var)
        
        # Color picker
        self.color_var = tk.StringVar(value=self.cue.color or "#000000")
        color_frame = tk.Frame(self.main_frame, bg=self.theme.bg)
        color_frame.pack(fill="x", pady=5)
        
        tk.Label(color_frame, text="Color:", width=15, anchor="w",
                 bg=self.theme.bg, fg=self.theme.fg).pack(side="left")
        
        self.color_preview = tk.Frame(color_frame, width=30, height=20, bg=self.cue.color or "#000000")
        self.color_preview.pack(side="left", padx=(0, 5))
        self.color_preview.pack_propagate(False)
        
        # Color choices (black first as default)
        colors = ["#000000", "#3498db", "#2ecc71", "#e74c3c", "#9b59b6", "#f39c12", 
                  "#1abc9c", "#e91e63", "#00bcd4", "#ff5722", "#795548"]
        self._color_buttons = []
        current_color = (self.cue.color or "#000000").lower()
        for c in colors:
            # Highlight current color with raised relief
            relief = "solid" if c.lower() == current_color else "flat"
            bd = 2 if c.lower() == current_color else 0
            btn = tk.Button(color_frame, width=2, bg=c, relief=relief, bd=bd,
                           command=lambda col=c: self._set_color(col))
            btn.pack(side="left", padx=1)
            self._color_buttons.append((btn, c))
    
    def _set_color(self, color: str):
        """Set the cue color."""
        self.color_var.set(color)
        self.color_preview.configure(bg=color)
        # Update button highlights
        for btn, c in self._color_buttons:
            if c.lower() == color.lower():
                btn.configure(relief="solid", bd=2)
            else:
                btn.configure(relief="flat", bd=0)
    
    def _create_timeline_section(self):
        """Create timeline/audio file section."""
        self._create_section_header("Content File")
        
        # Cue type selector
        type_frame = tk.Frame(self.main_frame, bg=self.theme.bg)
        type_frame.pack(fill="x", pady=5)
        
        tk.Label(type_frame, text="Type:", width=15, anchor="w",
                 bg=self.theme.bg, fg=self.theme.fg).pack(side="left")
        
        # Determine initial type based on what's set
        initial_type = "timeline"
        if getattr(self.cue, 'audio_path', None) and not self.cue.timeline_path:
            initial_type = "audio"
        
        self.cue_type_var = tk.StringVar(value=initial_type)
        type_combo = ttk.Combobox(type_frame, textvariable=self.cue_type_var,
                                   values=["timeline", "audio"], state="readonly", width=15)
        type_combo.pack(side="left")
        type_combo.bind("<<ComboboxSelected>>", self._on_cue_type_change)
        
        # Container frame for file path (stays in position)
        self.file_container = tk.Frame(self.main_frame, bg=self.theme.bg)
        self.file_container.pack(fill="x", pady=5)
        
        # Timeline path frame (inside container)
        self.timeline_var = tk.StringVar(value=self.cue.timeline_path or "")
        
        self.timeline_frame = tk.Frame(self.file_container, bg=self.theme.bg)
        
        tk.Label(self.timeline_frame, text="Timeline:", width=15, anchor="w",
                 bg=self.theme.bg, fg=self.theme.fg).pack(side="left")
        
        tk.Entry(self.timeline_frame, textvariable=self.timeline_var,
                 bg=self.theme.entry_bg, fg=self.theme.entry_fg,
                 insertbackground=self.theme.fg).pack(side="left", fill="x", expand=True)
        
        tk.Button(self.timeline_frame, text="Browse...", command=self._browse_timeline,
                  bg=self.theme.button_bg, fg=self.theme.button_fg,
                  relief="flat").pack(side="left", padx=(5, 0))
        
        # Audio path frame (inside container)
        self.audio_var = tk.StringVar(value=getattr(self.cue, 'audio_path', None) or "")
        
        self.audio_frame = tk.Frame(self.file_container, bg=self.theme.bg)
        
        tk.Label(self.audio_frame, text="Audio File:", width=15, anchor="w",
                 bg=self.theme.bg, fg=self.theme.fg).pack(side="left")
        
        tk.Entry(self.audio_frame, textvariable=self.audio_var,
                 bg=self.theme.entry_bg, fg=self.theme.entry_fg,
                 insertbackground=self.theme.fg).pack(side="left", fill="x", expand=True)
        
        tk.Button(self.audio_frame, text="Browse...", command=self._browse_audio,
                  bg=self.theme.button_bg, fg=self.theme.button_fg,
                  relief="flat").pack(side="left", padx=(5, 0))
        
        # Show/hide based on type
        self._on_cue_type_change(None)
    
    def _on_cue_type_change(self, event):
        """Handle cue type change."""
        cue_type = self.cue_type_var.get()
        # Hide both first
        self.timeline_frame.pack_forget()
        self.audio_frame.pack_forget()
        # Show the appropriate one
        if cue_type == "timeline":
            self.timeline_frame.pack(fill="x", in_=self.file_container)
        else:
            self.audio_frame.pack(fill="x", in_=self.file_container)
    
    def _browse_timeline(self):
        """Browse for timeline file."""
        path = filedialog.askopenfilename(
            title="Select Timeline",
            filetypes=[("Timeline files", "*.timeline"), ("All files", "*.*")]
        )
        if path:
            self.timeline_var.set(path)
    
    def _browse_audio(self):
        """Browse for audio file."""
        path = filedialog.askopenfilename(
            title="Select Audio File",
            filetypes=[
                ("Audio files", "*.wav *.mp3 *.ogg *.flac *.aiff *.aif"),
                ("WAV files", "*.wav"),
                ("MP3 files", "*.mp3"),
                ("All files", "*.*")
            ]
        )
        if path:
            self.audio_var.set(path)
            # Auto-set cue name to audio filename if name is empty or default
            current_name = self.name_var.get().strip()
            if not current_name or current_name == "(unnamed)" or current_name == "New Cue":
                # Use filename without extension as cue name
                filename = os.path.basename(path)
                name_without_ext = os.path.splitext(filename)[0]
                self.name_var.set(name_without_ext)
    
    def _create_timing_section(self):
        """Create timing options section."""
        self._create_section_header("Timing Options")
        
        # Pre-roll
        self.preroll_var = tk.DoubleVar(value=self.cue.pre_roll)
        self._create_field("Pre-roll (sec):", self.preroll_var, "spinbox",
                          from_=0, to=60, increment=0.5)
        
        # Post-hold
        self.posthold_var = tk.DoubleVar(value=self.cue.post_hold)
        self._create_field("Post-hold (sec):", self.posthold_var, "spinbox",
                          from_=0, to=60, increment=0.5)
        
        # Auto-follow
        self.autofollow_var = tk.BooleanVar(value=self.cue.auto_follow)
        self._create_field("Auto-follow:", self.autofollow_var, "check")
        
        # Auto-follow delay
        self.followdelay_var = tk.DoubleVar(value=self.cue.auto_follow_delay)
        self._create_field("Follow delay (sec):", self.followdelay_var, "spinbox",
                          from_=0, to=60, increment=0.5)
        
        # Stop at end
        self.stopatend_var = tk.BooleanVar(value=self.cue.stop_at_end)
        self._create_field("Stop at end:", self.stopatend_var, "check")
        
        # Intensity
        self.intensity_var = tk.DoubleVar(value=self.cue.intensity * 100)
        self._create_field("Intensity (%):", self.intensity_var, "spinbox",
                          from_=0, to=100, increment=5)
        
        # Fade times
        self.fadein_var = tk.DoubleVar(value=self.cue.fade_in)
        self._create_field("Fade in (sec):", self.fadein_var, "spinbox",
                          from_=0, to=30, increment=0.5)
        
        self.fadeout_var = tk.DoubleVar(value=self.cue.fade_out)
        self._create_field("Fade out (sec):", self.fadeout_var, "spinbox",
                          from_=0, to=30, increment=0.5)
    
    def _create_triggers_section(self):
        """Create triggers section."""
        self._create_section_header("Input Triggers")
        
        # Triggers list
        self.triggers_frame = tk.Frame(self.main_frame, bg=self.theme.bg)
        self.triggers_frame.pack(fill="x", pady=5)
        
        # Show existing triggers
        self._triggers_list = list(self.cue.triggers)  # Copy
        self._refresh_triggers_list()
        
        # Add trigger buttons
        btn_frame = tk.Frame(self.main_frame, bg=self.theme.bg)
        btn_frame.pack(fill="x", pady=5)
        
        tk.Button(btn_frame, text="+ OSC", command=lambda: self._add_trigger("osc"),
                  bg=self.theme.button_bg, fg=self.theme.button_fg,
                  relief="flat", padx=10).pack(side="left", padx=2)
        tk.Button(btn_frame, text="+ MIDI", command=lambda: self._add_trigger("midi"),
                  bg=self.theme.button_bg, fg=self.theme.button_fg,
                  relief="flat", padx=10).pack(side="left", padx=2)
        tk.Button(btn_frame, text="+ Timecode", command=lambda: self._add_trigger("timecode"),
                  bg=self.theme.button_bg, fg=self.theme.button_fg,
                  relief="flat", padx=10).pack(side="left", padx=2)
    
    def _refresh_triggers_list(self):
        """Refresh the triggers display."""
        for widget in self.triggers_frame.winfo_children():
            widget.destroy()
        
        if not self._triggers_list:
            tk.Label(self.triggers_frame, text="No triggers defined",
                     bg=self.theme.bg, fg=self.theme.panel_fg,
                     font=("Segoe UI", 9, "italic")).pack(anchor="w")
            return
        
        for i, trig in enumerate(self._triggers_list):
            row = tk.Frame(self.triggers_frame, bg=self.theme.panel_bg, padx=5, pady=3)
            row.pack(fill="x", pady=2)
            
            # Trigger description
            desc = self._get_trigger_description(trig)
            tk.Label(row, text=desc, bg=self.theme.panel_bg, fg=self.theme.fg,
                     anchor="w").pack(side="left", fill="x", expand=True)
            
            # Edit button
            tk.Button(row, text="Edit", command=lambda idx=i: self._edit_trigger(idx),
                      bg=self.theme.button_bg, fg=self.theme.button_fg,
                      relief="flat", padx=5).pack(side="left", padx=2)
            
            # Delete button
            tk.Button(row, text="✕", command=lambda idx=i: self._delete_trigger(idx),
                      bg=self.theme.error, fg="#ffffff",
                      relief="flat", padx=5).pack(side="left")
    
    def _get_trigger_description(self, trig: dict) -> str:
        """Get human-readable trigger description."""
        t = trig.get('type', 'unknown')
        if t == 'timecode':
            return f"⏱ Timecode: {trig.get('timecode', '--:--:--:--')}"
        elif t == 'midi_note':
            return f"🎹 MIDI Note: {trig.get('midi_note', 0)} Ch {trig.get('midi_channel', 0)+1}"
        elif t == 'midi_cc':
            return f"🎛 MIDI CC: {trig.get('midi_cc', 0)}={trig.get('midi_cc_value', 0)} Ch {trig.get('midi_channel', 0)+1}"
        elif t == 'midi_program':
            return f"🎹 MIDI Program: {trig.get('midi_program', 0)} Ch {trig.get('midi_channel', 0)+1}"
        elif t == 'osc':
            return f"📡 OSC: {trig.get('osc_address', '/unknown')}"
        return f"Unknown trigger: {t}"
    
    def _add_trigger(self, trigger_type: str):
        """Add a new trigger."""
        if trigger_type == "osc":
            dialog = OSCTriggerDialog(self.dialog, None, self.theme)
        elif trigger_type == "midi":
            dialog = MIDITriggerDialog(self.dialog, None, self.theme)
        elif trigger_type == "timecode":
            dialog = TimecodeTriggerDialog(self.dialog, None, self.theme)
        else:
            return
        
        self.dialog.wait_window(dialog.dialog)
        if dialog.result:
            self._triggers_list.append(dialog.result)
            self._refresh_triggers_list()
    
    def _edit_trigger(self, index: int):
        """Edit existing trigger."""
        trig = self._triggers_list[index]
        t = trig.get('type', '')
        
        if t == 'osc':
            dialog = OSCTriggerDialog(self.dialog, trig, self.theme)
        elif t in ('midi_note', 'midi_cc', 'midi_program'):
            dialog = MIDITriggerDialog(self.dialog, trig, self.theme)
        elif t == 'timecode':
            dialog = TimecodeTriggerDialog(self.dialog, trig, self.theme)
        else:
            return
        
        self.dialog.wait_window(dialog.dialog)
        if dialog.result:
            self._triggers_list[index] = dialog.result
            self._refresh_triggers_list()
    
    def _delete_trigger(self, index: int):
        """Delete a trigger."""
        if messagebox.askyesno("Delete Trigger", "Delete this trigger?", parent=self.dialog):
            self._triggers_list.pop(index)
            self._refresh_triggers_list()
    
    def _create_outputs_section(self):
        """Create outputs section."""
        self._create_section_header("Output Actions")
        
        # Outputs list
        self.outputs_frame = tk.Frame(self.main_frame, bg=self.theme.bg)
        self.outputs_frame.pack(fill="x", pady=5)
        
        self._outputs_list = list(self.cue.outputs)
        self._refresh_outputs_list()
        
        # Add output buttons
        btn_frame = tk.Frame(self.main_frame, bg=self.theme.bg)
        btn_frame.pack(fill="x", pady=5)
        
        tk.Button(btn_frame, text="+ OSC Output", command=lambda: self._add_output("osc"),
                  bg=self.theme.button_bg, fg=self.theme.button_fg,
                  relief="flat", padx=10).pack(side="left", padx=2)
        tk.Button(btn_frame, text="+ MIDI Output", command=lambda: self._add_output("midi"),
                  bg=self.theme.button_bg, fg=self.theme.button_fg,
                  relief="flat", padx=10).pack(side="left", padx=2)
    
    def _refresh_outputs_list(self):
        """Refresh outputs display."""
        for widget in self.outputs_frame.winfo_children():
            widget.destroy()
        
        if not self._outputs_list:
            tk.Label(self.outputs_frame, text="No output actions defined",
                     bg=self.theme.bg, fg=self.theme.panel_fg,
                     font=("Segoe UI", 9, "italic")).pack(anchor="w")
            return
        
        for i, out in enumerate(self._outputs_list):
            row = tk.Frame(self.outputs_frame, bg=self.theme.panel_bg, padx=5, pady=3)
            row.pack(fill="x", pady=2)
            
            desc = self._get_output_description(out)
            tk.Label(row, text=desc, bg=self.theme.panel_bg, fg=self.theme.fg,
                     anchor="w").pack(side="left", fill="x", expand=True)
            
            tk.Button(row, text="Edit", command=lambda idx=i: self._edit_output(idx),
                      bg=self.theme.button_bg, fg=self.theme.button_fg,
                      relief="flat", padx=5).pack(side="left", padx=2)
            
            tk.Button(row, text="✕", command=lambda idx=i: self._delete_output(idx),
                      bg=self.theme.error, fg="#ffffff",
                      relief="flat", padx=5).pack(side="left")
    
    def _get_output_description(self, out: dict) -> str:
        """Get human-readable output description."""
        t = out.get('type', 'unknown')
        when = out.get('when', 'start').upper()
        if t == 'osc':
            return f"[{when}] 📡 OSC: {out.get('osc_address', '/')} → {out.get('osc_ip', '')}:{out.get('osc_port', '')}"
        elif t == 'midi_note':
            return f"[{when}] 🎹 MIDI Note: {out.get('midi_note', 0)} Ch {out.get('midi_channel', 0)+1}"
        return f"[{when}] Unknown: {t}"
    
    def _add_output(self, output_type: str):
        """Add a new output."""
        # Get defaults from settings if available
        defaults = {}
        if self.settings:
            defaults = {
                'osc_output_ip': self.settings.get('osc_output_ip', '127.0.0.1'),
                'osc_output_port': self.settings.get('osc_output_port', 8000)
            }
        
        if output_type == "osc":
            dialog = OSCOutputDialog(self.dialog, None, self.theme, defaults)
        elif output_type == "midi":
            dialog = MIDIOutputDialog(self.dialog, None, self.theme)
        else:
            return
        
        self.dialog.wait_window(dialog.dialog)
        if dialog.result:
            self._outputs_list.append(dialog.result)
            self._refresh_outputs_list()
    
    def _edit_output(self, index: int):
        """Edit existing output."""
        out = self._outputs_list[index]
        t = out.get('type', '')
        
        if t == 'osc':
            dialog = OSCOutputDialog(self.dialog, out, self.theme)
        elif t in ('midi_note', 'midi_cc'):
            dialog = MIDIOutputDialog(self.dialog, out, self.theme)
        else:
            return
        
        self.dialog.wait_window(dialog.dialog)
        if dialog.result:
            self._outputs_list[index] = dialog.result
            self._refresh_outputs_list()
    
    def _delete_output(self, index: int):
        """Delete an output."""
        if messagebox.askyesno("Delete Output", "Delete this output action?", parent=self.dialog):
            self._outputs_list.pop(index)
            self._refresh_outputs_list()
    
    def _create_buttons(self):
        """Create save/cancel buttons."""
        btn_frame = tk.Frame(self.main_frame, bg=self.theme.bg)
        btn_frame.pack(fill="x", pady=(20, 0))
        
        tk.Button(btn_frame, text="Cancel", command=self._cancel,
                  bg=self.theme.button_bg, fg=self.theme.button_fg,
                  relief="flat", padx=20, pady=5).pack(side="right", padx=5)
        
        tk.Button(btn_frame, text="Save", command=self._save,
                  bg=self.theme.success, fg="#ffffff",
                  relief="flat", padx=20, pady=5).pack(side="right")
    
    def _save(self):
        """Save changes."""
        # Validate cue number for duplicates
        new_number = self.number_var.get().strip()
        if not new_number:
            messagebox.showwarning("Invalid Cue Number", "Cue number cannot be empty.")
            return
        
        if self.cuesheet:
            for i, cue_dict in enumerate(self.cuesheet.cues):
                if i == self.cue_index:
                    continue  # Skip self
                if cue_dict.get('number', '') == new_number:
                    messagebox.showwarning("Duplicate Cue Number", 
                        f"Cue number '{new_number}' already exists.\nPlease use a unique cue number.")
                    return
        
        # Update cue from form
        self.cue.number = new_number
        self.cue.name = self.name_var.get()
        self.cue.description = self.desc_var.get()
        self.cue.color = self.color_var.get()
        
        # Set timeline_path or audio_path based on cue type
        cue_type = self.cue_type_var.get()
        if cue_type == "timeline":
            self.cue.timeline_path = self.timeline_var.get() or None
            self.cue.audio_path = None
        else:
            self.cue.timeline_path = None
            self.cue.audio_path = self.audio_var.get() or None
        
        self.cue.pre_roll = self.preroll_var.get()
        self.cue.post_hold = self.posthold_var.get()
        self.cue.auto_follow = self.autofollow_var.get()
        self.cue.auto_follow_delay = self.followdelay_var.get()
        self.cue.stop_at_end = self.stopatend_var.get()
        self.cue.intensity = self.intensity_var.get() / 100.0
        self.cue.fade_in = self.fadein_var.get()
        self.cue.fade_out = self.fadeout_var.get()
        self.cue.triggers = self._triggers_list
        self.cue.outputs = self._outputs_list
        
        self.result = self.cue
        if self.on_save:
            self.on_save(self.cue)
        self.dialog.destroy()
    
    def _cancel(self):
        """Cancel without saving."""
        self.result = None
        self.dialog.destroy()


class OSCTriggerDialog:
    """Dialog for editing OSC triggers."""
    
    def __init__(self, parent, trigger: dict, theme):
        self.parent = parent
        self.trigger = trigger or {}
        self.theme = theme
        self.result = None
        
        self._create_dialog()
    
    def _create_dialog(self):
        """Create the dialog."""
        self.dialog = tk.Toplevel(self.parent)
        self.dialog.title("OSC Trigger")
        self.dialog.geometry("400x200")
        self.dialog.transient(self.parent)
        self.dialog.grab_set()
        self.dialog.configure(bg=self.theme.bg)
        
        frame = tk.Frame(self.dialog, bg=self.theme.bg, padx=20, pady=20)
        frame.pack(fill="both", expand=True)
        
        # OSC Address
        tk.Label(frame, text="OSC Address:", bg=self.theme.bg, fg=self.theme.fg).grid(
            row=0, column=0, sticky="w", pady=5)
        self.address_var = tk.StringVar(value=self.trigger.get('osc_address', '/cue/go'))
        tk.Entry(frame, textvariable=self.address_var, width=30,
                 bg=self.theme.entry_bg, fg=self.theme.entry_fg).grid(
            row=0, column=1, sticky="ew", pady=5)
        
        # Expected argument (optional)
        tk.Label(frame, text="Expected Arg:", bg=self.theme.bg, fg=self.theme.fg).grid(
            row=1, column=0, sticky="w", pady=5)
        args = self.trigger.get('osc_args', [])
        self.arg_var = tk.StringVar(value=str(args[0]) if args else "")
        tk.Entry(frame, textvariable=self.arg_var, width=30,
                 bg=self.theme.entry_bg, fg=self.theme.entry_fg).grid(
            row=1, column=1, sticky="ew", pady=5)
        
        tk.Label(frame, text="(leave empty to match any)", bg=self.theme.bg,
                 fg=self.theme.panel_fg, font=("Segoe UI", 8)).grid(
            row=2, column=1, sticky="w")
        
        # Enabled
        self.enabled_var = tk.BooleanVar(value=self.trigger.get('enabled', True))
        tk.Checkbutton(frame, text="Enabled", variable=self.enabled_var,
                       bg=self.theme.bg, fg=self.theme.fg,
                       selectcolor=self.theme.entry_bg).grid(
            row=3, column=0, columnspan=2, sticky="w", pady=10)
        
        frame.columnconfigure(1, weight=1)
        
        # Buttons
        btn_frame = tk.Frame(frame, bg=self.theme.bg)
        btn_frame.grid(row=4, column=0, columnspan=2, sticky="e", pady=(20, 0))
        
        tk.Button(btn_frame, text="Cancel", command=self._cancel,
                  bg=self.theme.button_bg, fg=self.theme.button_fg,
                  relief="flat", padx=15).pack(side="right", padx=5)
        tk.Button(btn_frame, text="Save", command=self._save,
                  bg=self.theme.success, fg="#ffffff",
                  relief="flat", padx=15).pack(side="right")
    
    def _save(self):
        """Save trigger."""
        args = []
        if self.arg_var.get().strip():
            try:
                args = [float(self.arg_var.get())]
            except ValueError:
                args = [self.arg_var.get()]
        
        self.result = {
            'type': 'osc',
            'osc_address': self.address_var.get(),
            'osc_args': args if args else None,
            'enabled': self.enabled_var.get()
        }
        self.dialog.destroy()
    
    def _cancel(self):
        self.result = None
        self.dialog.destroy()


class MIDITriggerDialog:
    """Dialog for editing MIDI triggers."""
    
    def __init__(self, parent, trigger: dict, theme):
        self.parent = parent
        self.trigger = trigger or {}
        self.theme = theme
        self.result = None
        
        self._create_dialog()
    
    def _create_dialog(self):
        """Create the dialog."""
        self.dialog = tk.Toplevel(self.parent)
        self.dialog.title("MIDI Trigger")
        self.dialog.geometry("400x300")
        self.dialog.transient(self.parent)
        self.dialog.grab_set()
        self.dialog.configure(bg=self.theme.bg)
        
        frame = tk.Frame(self.dialog, bg=self.theme.bg, padx=20, pady=20)
        frame.pack(fill="both", expand=True)
        
        # Trigger type
        tk.Label(frame, text="Type:", bg=self.theme.bg, fg=self.theme.fg).grid(
            row=0, column=0, sticky="w", pady=5)
        
        current_type = self.trigger.get('type', 'midi_note')
        self.type_var = tk.StringVar(value=current_type)
        type_combo = ttk.Combobox(frame, textvariable=self.type_var, width=20,
                                   values=['midi_note', 'midi_cc', 'midi_program'],
                                   state='readonly')
        type_combo.grid(row=0, column=1, sticky="w", pady=5)
        type_combo.bind('<<ComboboxSelected>>', self._on_type_change)
        
        # Channel
        tk.Label(frame, text="Channel (1-16):", bg=self.theme.bg, fg=self.theme.fg).grid(
            row=1, column=0, sticky="w", pady=5)
        self.channel_var = tk.IntVar(value=self.trigger.get('midi_channel', 0) + 1)
        tk.Spinbox(frame, textvariable=self.channel_var, from_=1, to=16, width=10,
                   bg=self.theme.entry_bg, fg=self.theme.entry_fg).grid(
            row=1, column=1, sticky="w", pady=5)
        
        # Note (for note triggers)
        self.note_label = tk.Label(frame, text="Note (0-127):", bg=self.theme.bg, fg=self.theme.fg)
        self.note_label.grid(row=2, column=0, sticky="w", pady=5)
        self.note_var = tk.IntVar(value=self.trigger.get('midi_note', 60))
        self.note_spin = tk.Spinbox(frame, textvariable=self.note_var, from_=0, to=127, width=10,
                                    bg=self.theme.entry_bg, fg=self.theme.entry_fg)
        self.note_spin.grid(row=2, column=1, sticky="w", pady=5)
        
        # CC Number (for CC triggers)
        self.cc_label = tk.Label(frame, text="CC Number:", bg=self.theme.bg, fg=self.theme.fg)
        self.cc_var = tk.IntVar(value=self.trigger.get('midi_cc', 0))
        self.cc_spin = tk.Spinbox(frame, textvariable=self.cc_var, from_=0, to=127, width=10,
                                  bg=self.theme.entry_bg, fg=self.theme.entry_fg)
        
        # CC Value
        self.ccval_label = tk.Label(frame, text="CC Value:", bg=self.theme.bg, fg=self.theme.fg)
        self.ccval_var = tk.IntVar(value=self.trigger.get('midi_cc_value', 127))
        self.ccval_spin = tk.Spinbox(frame, textvariable=self.ccval_var, from_=0, to=127, width=10,
                                     bg=self.theme.entry_bg, fg=self.theme.entry_fg)
        
        # Program (for program change)
        self.prog_label = tk.Label(frame, text="Program (0-127):", bg=self.theme.bg, fg=self.theme.fg)
        self.prog_var = tk.IntVar(value=self.trigger.get('midi_program', 0))
        self.prog_spin = tk.Spinbox(frame, textvariable=self.prog_var, from_=0, to=127, width=10,
                                    bg=self.theme.entry_bg, fg=self.theme.entry_fg)
        
        # Velocity threshold
        tk.Label(frame, text="Velocity Threshold:", bg=self.theme.bg, fg=self.theme.fg).grid(
            row=5, column=0, sticky="w", pady=5)
        self.vel_var = tk.IntVar(value=self.trigger.get('midi_velocity_threshold', 1))
        tk.Spinbox(frame, textvariable=self.vel_var, from_=0, to=127, width=10,
                   bg=self.theme.entry_bg, fg=self.theme.entry_fg).grid(
            row=5, column=1, sticky="w", pady=5)
        
        # Enabled
        self.enabled_var = tk.BooleanVar(value=self.trigger.get('enabled', True))
        tk.Checkbutton(frame, text="Enabled", variable=self.enabled_var,
                       bg=self.theme.bg, fg=self.theme.fg,
                       selectcolor=self.theme.entry_bg).grid(
            row=6, column=0, columnspan=2, sticky="w", pady=10)
        
        # Buttons
        btn_frame = tk.Frame(frame, bg=self.theme.bg)
        btn_frame.grid(row=7, column=0, columnspan=2, sticky="e", pady=(10, 0))
        
        tk.Button(btn_frame, text="Cancel", command=self._cancel,
                  bg=self.theme.button_bg, fg=self.theme.button_fg,
                  relief="flat", padx=15).pack(side="right", padx=5)
        tk.Button(btn_frame, text="Save", command=self._save,
                  bg=self.theme.success, fg="#ffffff",
                  relief="flat", padx=15).pack(side="right")
        
        self._on_type_change(None)
    
    def _on_type_change(self, event):
        """Update visible fields based on type."""
        t = self.type_var.get()
        
        # Hide all optional fields
        self.cc_label.grid_forget()
        self.cc_spin.grid_forget()
        self.ccval_label.grid_forget()
        self.ccval_spin.grid_forget()
        self.prog_label.grid_forget()
        self.prog_spin.grid_forget()
        
        if t == 'midi_note':
            self.note_label.grid(row=2, column=0, sticky="w", pady=5)
            self.note_spin.grid(row=2, column=1, sticky="w", pady=5)
        elif t == 'midi_cc':
            self.note_label.grid_forget()
            self.note_spin.grid_forget()
            self.cc_label.grid(row=2, column=0, sticky="w", pady=5)
            self.cc_spin.grid(row=2, column=1, sticky="w", pady=5)
            self.ccval_label.grid(row=3, column=0, sticky="w", pady=5)
            self.ccval_spin.grid(row=3, column=1, sticky="w", pady=5)
        elif t == 'midi_program':
            self.note_label.grid_forget()
            self.note_spin.grid_forget()
            self.prog_label.grid(row=2, column=0, sticky="w", pady=5)
            self.prog_spin.grid(row=2, column=1, sticky="w", pady=5)
    
    def _save(self):
        """Save trigger."""
        t = self.type_var.get()
        self.result = {
            'type': t,
            'midi_channel': self.channel_var.get() - 1,
            'enabled': self.enabled_var.get(),
            'midi_velocity_threshold': self.vel_var.get()
        }
        
        if t == 'midi_note':
            self.result['midi_note'] = self.note_var.get()
        elif t == 'midi_cc':
            self.result['midi_cc'] = self.cc_var.get()
            self.result['midi_cc_value'] = self.ccval_var.get()
        elif t == 'midi_program':
            self.result['midi_program'] = self.prog_var.get()
        
        self.dialog.destroy()
    
    def _cancel(self):
        self.result = None
        self.dialog.destroy()


class TimecodeTriggerDialog:
    """Dialog for editing timecode triggers."""
    
    def __init__(self, parent, trigger: dict, theme):
        self.parent = parent
        self.trigger = trigger or {}
        self.theme = theme
        self.result = None
        
        self._create_dialog()
    
    def _create_dialog(self):
        """Create the dialog."""
        self.dialog = tk.Toplevel(self.parent)
        self.dialog.title("Timecode Trigger")
        self.dialog.geometry("400x250")
        self.dialog.transient(self.parent)
        self.dialog.grab_set()
        self.dialog.configure(bg=self.theme.bg)
        
        frame = tk.Frame(self.dialog, bg=self.theme.bg, padx=20, pady=20)
        frame.pack(fill="both", expand=True)
        
        # Timecode
        tk.Label(frame, text="Timecode (HH:MM:SS:FF):", bg=self.theme.bg, 
                 fg=self.theme.fg).grid(row=0, column=0, sticky="w", pady=5)
        
        tc_frame = tk.Frame(frame, bg=self.theme.bg)
        tc_frame.grid(row=0, column=1, sticky="w", pady=5)
        
        # Parse existing timecode
        tc = self.trigger.get('timecode', '00:00:00:00')
        parts = tc.split(':') if tc else ['00', '00', '00', '00']
        while len(parts) < 4:
            parts.append('00')
        
        self.hour_var = tk.StringVar(value=parts[0])
        self.min_var = tk.StringVar(value=parts[1])
        self.sec_var = tk.StringVar(value=parts[2])
        self.frame_var = tk.StringVar(value=parts[3])
        
        entry_opts = {'width': 3, 'bg': self.theme.entry_bg, 'fg': self.theme.entry_fg,
                      'font': ('Consolas', 12), 'justify': 'center'}
        
        tk.Entry(tc_frame, textvariable=self.hour_var, **entry_opts).pack(side="left")
        tk.Label(tc_frame, text=":", bg=self.theme.bg, fg=self.theme.fg, 
                 font=('Consolas', 12)).pack(side="left")
        tk.Entry(tc_frame, textvariable=self.min_var, **entry_opts).pack(side="left")
        tk.Label(tc_frame, text=":", bg=self.theme.bg, fg=self.theme.fg,
                 font=('Consolas', 12)).pack(side="left")
        tk.Entry(tc_frame, textvariable=self.sec_var, **entry_opts).pack(side="left")
        tk.Label(tc_frame, text=":", bg=self.theme.bg, fg=self.theme.fg,
                 font=('Consolas', 12)).pack(side="left")
        tk.Entry(tc_frame, textvariable=self.frame_var, **entry_opts).pack(side="left")
        
        # Tolerance
        tk.Label(frame, text="Tolerance (sec):", bg=self.theme.bg, 
                 fg=self.theme.fg).grid(row=1, column=0, sticky="w", pady=5)
        self.tolerance_var = tk.DoubleVar(value=self.trigger.get('timecode_tolerance', 0.5))
        tk.Spinbox(frame, textvariable=self.tolerance_var, from_=0.1, to=5.0, 
                   increment=0.1, width=10, bg=self.theme.entry_bg, 
                   fg=self.theme.entry_fg).grid(row=1, column=1, sticky="w", pady=5)
        
        tk.Label(frame, text="(how close incoming TC must be to trigger)",
                 bg=self.theme.bg, fg=self.theme.panel_fg,
                 font=("Segoe UI", 8)).grid(row=2, column=1, sticky="w")
        
        # Enabled
        self.enabled_var = tk.BooleanVar(value=self.trigger.get('enabled', True))
        tk.Checkbutton(frame, text="Enabled", variable=self.enabled_var,
                       bg=self.theme.bg, fg=self.theme.fg,
                       selectcolor=self.theme.entry_bg).grid(
            row=3, column=0, columnspan=2, sticky="w", pady=10)
        
        # Buttons
        btn_frame = tk.Frame(frame, bg=self.theme.bg)
        btn_frame.grid(row=4, column=0, columnspan=2, sticky="e", pady=(20, 0))
        
        tk.Button(btn_frame, text="Cancel", command=self._cancel,
                  bg=self.theme.button_bg, fg=self.theme.button_fg,
                  relief="flat", padx=15).pack(side="right", padx=5)
        tk.Button(btn_frame, text="Save", command=self._save,
                  bg=self.theme.success, fg="#ffffff",
                  relief="flat", padx=15).pack(side="right")
    
    def _save(self):
        """Save trigger."""
        tc = f"{self.hour_var.get().zfill(2)}:{self.min_var.get().zfill(2)}:{self.sec_var.get().zfill(2)}:{self.frame_var.get().zfill(2)}"
        
        self.result = {
            'type': 'timecode',
            'timecode': tc,
            'timecode_tolerance': self.tolerance_var.get(),
            'enabled': self.enabled_var.get()
        }
        self.dialog.destroy()
    
    def _cancel(self):
        self.result = None
        self.dialog.destroy()


class TimecodeSettingsDialog:
    """Dialog for configuring timecode lanes (per-lane SMPTE/MTC sources)."""
    
    def __init__(self, parent, lanes: List[Dict], theme, on_save=None):
        self.parent = parent
        self.lanes = [dict(lane) for lane in lanes]  # Copy
        self.theme = theme
        self.on_save = on_save
        self.result = None
        
        self._create_dialog()
    
    def _create_dialog(self):
        """Create the dialog."""
        self.dialog = tk.Toplevel(self.parent)
        self.dialog.title("Timecode Settings")
        self.dialog.geometry("700x500")
        self.dialog.transient(self.parent)
        self.dialog.grab_set()
        self.dialog.configure(bg=self.theme.bg)
        
        # Main container with scrollbar
        canvas = tk.Canvas(self.dialog, bg=self.theme.bg, highlightthickness=0)
        scrollbar = ttk.Scrollbar(self.dialog, orient="vertical", command=canvas.yview)
        self.main_frame = tk.Frame(canvas, bg=self.theme.bg, padx=20, pady=20)
        
        self.main_frame.bind("<Configure>", 
            lambda e: canvas.configure(scrollregion=canvas.bbox("all")))
        
        canvas.create_window((0, 0), window=self.main_frame, anchor="nw")
        canvas.configure(yscrollcommand=scrollbar.set)
        
        canvas.pack(side="left", fill="both", expand=True)
        scrollbar.pack(side="right", fill="y")
        
        # Enable mouse wheel scrolling
        bind_mousewheel_to_canvas(canvas, self.main_frame)
        
        # Header
        tk.Label(self.main_frame, text="Timecode Input Configuration",
                 font=("Segoe UI", 12, "bold"),
                 bg=self.theme.bg, fg=self.theme.fg).pack(anchor="w")
        
        tk.Label(self.main_frame, text="Configure SMPTE (LTC) or MTC (MIDI Timecode) inputs for trigger listening.",
                 font=("Segoe UI", 9), bg=self.theme.bg, 
                 fg=self.theme.panel_fg).pack(anchor="w", pady=(0, 15))
        
        # Lanes list
        self.lanes_frame = tk.Frame(self.main_frame, bg=self.theme.bg)
        self.lanes_frame.pack(fill="x", expand=True)
        
        self._refresh_lanes_list()
        
        # Add lane button
        btn_frame = tk.Frame(self.main_frame, bg=self.theme.bg)
        btn_frame.pack(fill="x", pady=15)
        
        tk.Button(btn_frame, text="+ Add Timecode Lane", 
                  command=self._add_lane,
                  bg=self.theme.button_bg, fg=self.theme.button_fg,
                  relief="flat", padx=15).pack(side="left")
        
        # Dialog buttons
        dialog_btn_frame = tk.Frame(self.main_frame, bg=self.theme.bg)
        dialog_btn_frame.pack(fill="x", pady=(20, 0))
        
        tk.Button(dialog_btn_frame, text="Cancel", command=self._cancel,
                  bg=self.theme.button_bg, fg=self.theme.button_fg,
                  relief="flat", padx=20).pack(side="right", padx=5)
        tk.Button(dialog_btn_frame, text="Save", command=self._save,
                  bg=self.theme.success, fg="#ffffff",
                  relief="flat", padx=20).pack(side="right")
        
        # Center dialog
        self.dialog.update_idletasks()
        x = self.parent.winfo_x() + (self.parent.winfo_width() - 700) // 2
        y = self.parent.winfo_y() + (self.parent.winfo_height() - 500) // 2
        self.dialog.geometry(f"+{x}+{y}")
    
    def _refresh_lanes_list(self):
        """Refresh the lanes list display."""
        for widget in self.lanes_frame.winfo_children():
            widget.destroy()
        
        if not self.lanes:
            tk.Label(self.lanes_frame, text="No timecode lanes configured.",
                     bg=self.theme.bg, fg=self.theme.panel_fg,
                     font=("Segoe UI", 9, "italic")).pack(anchor="w", pady=10)
            tk.Label(self.lanes_frame, 
                     text="Add a lane to receive SMPTE/LTC or MTC for trigger listening.",
                     bg=self.theme.bg, fg=self.theme.panel_fg,
                     font=("Segoe UI", 9)).pack(anchor="w")
            return
        
        for i, lane in enumerate(self.lanes):
            self._create_lane_row(i, lane)
    
    def _create_lane_row(self, index: int, lane: Dict):
        """Create a lane configuration row."""
        source = lane.get('source', 'smpte')
        is_master = lane.get('is_master', False)
        
        # Lane frame with border
        color = "#87CEFA" if source == "smpte" else "#9370DB"
        
        row = tk.Frame(self.lanes_frame, bg=self.theme.panel_bg, padx=15, pady=10,
                      highlightbackground=color, highlightthickness=2 if is_master else 1)
        row.pack(fill="x", pady=5)
        
        # Lane header with name and master indicator
        header = tk.Frame(row, bg=self.theme.panel_bg)
        header.pack(fill="x")
        
        source_label = "SMPTE/LTC" if source == "smpte" else "MTC/MIDI"
        master_str = " ★ MASTER" if is_master else ""
        
        tk.Label(header, text=f"Lane {index + 1}: {lane.get('name', 'Timecode')} [{source_label}]{master_str}",
                 font=("Segoe UI", 10, "bold"),
                 bg=self.theme.panel_bg, fg=self.theme.fg).pack(side="left")
        
        # Buttons
        btn_style = {'bg': self.theme.button_bg, 'fg': self.theme.button_fg, 
                     'relief': 'flat', 'padx': 8}
        
        tk.Button(header, text="✕", command=lambda idx=index: self._delete_lane(idx),
                  bg=self.theme.error, fg="#ffffff", relief='flat', padx=8).pack(side="right")
        tk.Button(header, text="Edit", command=lambda idx=index: self._edit_lane(idx),
                  **btn_style).pack(side="right", padx=5)
        
        # Lane details
        details = tk.Frame(row, bg=self.theme.panel_bg)
        details.pack(fill="x", pady=(5, 0))
        
        device = lane.get('device', 'Auto')
        fps = lane.get('frame_rate', 30)
        
        tk.Label(details, text=f"Device: {device[:40]}...", anchor="w",
                 bg=self.theme.panel_bg, fg=self.theme.panel_fg,
                 font=("Segoe UI", 9)).pack(side="left")
        tk.Label(details, text=f"  |  {fps} fps",
                 bg=self.theme.panel_bg, fg=self.theme.panel_fg,
                 font=("Segoe UI", 9)).pack(side="left")
    
    def _add_lane(self):
        """Add a new timecode lane."""
        # Default lane config
        new_lane = {
            'name': f"Timecode {len(self.lanes) + 1}",
            'source': 'smpte',
            'device': 'Auto',
            'frame_rate': 30.0,
            'is_master': len(self.lanes) == 0  # First lane is master by default
        }
        
        dialog = TimecodeLaneDialog(self.dialog, new_lane, self.theme, is_new=True)
        self.dialog.wait_window(dialog.dialog)
        
        if dialog.result:
            # If new lane is master, clear other masters
            if dialog.result.get('is_master'):
                for lane in self.lanes:
                    lane['is_master'] = False
            self.lanes.append(dialog.result)
            self._refresh_lanes_list()
    
    def _edit_lane(self, index: int):
        """Edit an existing lane."""
        dialog = TimecodeLaneDialog(self.dialog, self.lanes[index], self.theme, is_new=False)
        self.dialog.wait_window(dialog.dialog)
        
        if dialog.result:
            # If edited lane is master, clear other masters
            if dialog.result.get('is_master'):
                for i, lane in enumerate(self.lanes):
                    if i != index:
                        lane['is_master'] = False
            self.lanes[index] = dialog.result
            self._refresh_lanes_list()
    
    def _delete_lane(self, index: int):
        """Delete a lane."""
        if messagebox.askyesno("Delete Lane", 
                               f"Delete timecode lane {index + 1}?",
                               parent=self.dialog):
            self.lanes.pop(index)
            self._refresh_lanes_list()
    
    def _save(self):
        """Save and close."""
        self.result = self.lanes
        if self.on_save:
            self.on_save(self.lanes)
        self.dialog.destroy()
    
    def _cancel(self):
        """Cancel and close."""
        self.result = None
        self.dialog.destroy()


class TimecodeLaneDialog:
    """Dialog for editing a single timecode lane configuration."""
    
    def __init__(self, parent, lane: Dict, theme, is_new: bool = False):
        self.parent = parent
        self.lane = dict(lane)  # Copy
        self.theme = theme
        self.is_new = is_new
        self.result = None
        
        self._create_dialog()
    
    def _create_dialog(self):
        """Create the dialog."""
        title = "Add Timecode Lane" if self.is_new else "Edit Timecode Lane"
        self.dialog = tk.Toplevel(self.parent)
        self.dialog.title(title)
        self.dialog.geometry("450x400")
        self.dialog.transient(self.parent)
        self.dialog.grab_set()
        self.dialog.configure(bg=self.theme.bg)
        
        frame = tk.Frame(self.dialog, bg=self.theme.bg, padx=20, pady=20)
        frame.pack(fill="both", expand=True)
        
        row = 0
        
        # Lane name
        tk.Label(frame, text="Lane Name:", bg=self.theme.bg, 
                 fg=self.theme.fg).grid(row=row, column=0, sticky="w", pady=5)
        self.name_var = tk.StringVar(value=self.lane.get('name', 'Timecode'))
        tk.Entry(frame, textvariable=self.name_var, width=30,
                 bg=self.theme.entry_bg, fg=self.theme.entry_fg).grid(
            row=row, column=1, sticky="w", pady=5)
        row += 1
        
        # Source type
        tk.Label(frame, text="Source Type:", bg=self.theme.bg,
                 fg=self.theme.fg).grid(row=row, column=0, sticky="w", pady=5)
        
        source_frame = tk.Frame(frame, bg=self.theme.bg)
        source_frame.grid(row=row, column=1, sticky="w", pady=5)
        
        self.source_var = tk.StringVar(value=self.lane.get('source', 'smpte'))
        tk.Radiobutton(source_frame, text="SMPTE (LTC Audio)", 
                       variable=self.source_var, value="smpte",
                       bg=self.theme.bg, fg=self.theme.fg,
                       selectcolor=self.theme.entry_bg,
                       command=self._update_device_list).pack(side="left", padx=(0, 15))
        tk.Radiobutton(source_frame, text="MTC (MIDI)", 
                       variable=self.source_var, value="mtc",
                       bg=self.theme.bg, fg=self.theme.fg,
                       selectcolor=self.theme.entry_bg,
                       command=self._update_device_list).pack(side="left")
        row += 1
        
        # Device selection
        tk.Label(frame, text="Input Device:", bg=self.theme.bg,
                 fg=self.theme.fg).grid(row=row, column=0, sticky="w", pady=5)
        self.device_var = tk.StringVar(value=self.lane.get('device', 'Auto'))
        self.device_combo = ttk.Combobox(frame, textvariable=self.device_var, 
                                          width=35, state='readonly')
        self.device_combo.grid(row=row, column=1, sticky="w", pady=5)
        row += 1
        
        # Frame rate
        tk.Label(frame, text="Frame Rate:", bg=self.theme.bg,
                 fg=self.theme.fg).grid(row=row, column=0, sticky="w", pady=5)
        
        fps_frame = tk.Frame(frame, bg=self.theme.bg)
        fps_frame.grid(row=row, column=1, sticky="w", pady=5)
        
        self.fps_var = tk.StringVar(value=str(self.lane.get('frame_rate', 30)))
        for rate in ["24", "25", "29.97", "30"]:
            tk.Radiobutton(fps_frame, text=rate, variable=self.fps_var, value=rate,
                           bg=self.theme.bg, fg=self.theme.fg,
                           selectcolor=self.theme.entry_bg).pack(side="left", padx=5)
        row += 1
        
        # Master lane
        self.master_var = tk.BooleanVar(value=self.lane.get('is_master', False))
        tk.Checkbutton(frame, text="Master lane (drives trigger timecode)",
                       variable=self.master_var,
                       bg=self.theme.bg, fg=self.theme.fg,
                       selectcolor=self.theme.entry_bg).grid(
            row=row, column=0, columnspan=2, sticky="w", pady=(15, 5))
        row += 1
        
        tk.Label(frame, text="The master lane's timecode is used for trigger matching.",
                 bg=self.theme.bg, fg=self.theme.panel_fg,
                 font=("Segoe UI", 8)).grid(row=row, column=0, columnspan=2, sticky="w")
        row += 1
        
        # Status info
        status_text = ""
        if not HAS_SOUNDDEVICE:
            status_text += "⚠ sounddevice not available (SMPTE disabled)\n"
        if not HAS_LTC_DECODER:
            status_text += "⚠ LTC decoder not available (SMPTE disabled)\n"
        if not HAS_MIDO:
            status_text += "⚠ mido not available (MTC may be limited)\n"
        
        if status_text:
            tk.Label(frame, text=status_text.strip(),
                     bg=self.theme.bg, fg=self.theme.warning,
                     font=("Segoe UI", 8)).grid(row=row, column=0, columnspan=2, 
                                                  sticky="w", pady=(15, 0))
            row += 1
        
        # Buttons
        btn_frame = tk.Frame(frame, bg=self.theme.bg)
        btn_frame.grid(row=row + 1, column=0, columnspan=2, sticky="e", pady=(20, 0))
        
        tk.Button(btn_frame, text="Cancel", command=self._cancel,
                  bg=self.theme.button_bg, fg=self.theme.button_fg,
                  relief="flat", padx=15).pack(side="right", padx=5)
        tk.Button(btn_frame, text="Save", command=self._save,
                  bg=self.theme.success, fg="#ffffff",
                  relief="flat", padx=15).pack(side="right")
        
        # Initial device list
        self._update_device_list()
        
        # Center dialog
        self.dialog.update_idletasks()
        x = self.parent.winfo_x() + (self.parent.winfo_width() - 450) // 2
        y = self.parent.winfo_y() + (self.parent.winfo_height() - 400) // 2
        self.dialog.geometry(f"+{x}+{y}")
    
    def _update_device_list(self):
        """Update device list based on selected source type."""
        source = self.source_var.get()
        devices = ["Auto"]
        
        if source == "smpte":
            # Audio input devices
            if HAS_SOUNDDEVICE:
                try:
                    device_info = sd.query_devices()
                    for i, d in enumerate(device_info):
                        if d['max_input_channels'] > 0:
                            devices.append(f"{i}: {d['name']}")
                except Exception as e:
                    print(f"Error querying audio devices: {e}")
        else:  # mtc
            # MIDI input devices
            if midi_available():
                try:
                    midi_inputs = get_midi_inputs()
                    for port in midi_inputs:
                        devices.append(port)
                except Exception as e:
                    print(f"Error querying MIDI devices: {e}")
            
            if HAS_MIDO:
                try:
                    for i, name in enumerate(mido.get_input_names()):
                        if name not in devices:
                            devices.append(name)
                except Exception as e:
                    print(f"Error querying mido devices: {e}")
        
        self.device_combo['values'] = devices
        
        # Try to keep current selection if valid
        current = self.device_var.get()
        if current not in devices:
            self.device_var.set("Auto")
    
    def _save(self):
        """Save lane configuration."""
        try:
            fps = float(self.fps_var.get())
        except ValueError:
            fps = 30.0
        
        self.result = {
            'name': self.name_var.get().strip() or 'Timecode',
            'source': self.source_var.get(),
            'device': self.device_var.get(),
            'frame_rate': fps,
            'is_master': self.master_var.get()
        }
        self.dialog.destroy()
    
    def _cancel(self):
        self.result = None
        self.dialog.destroy()


class OSCOutputDialog:
    """Dialog for editing OSC output actions."""
    
    def __init__(self, parent, output: dict, theme, defaults: dict = None):
        self.parent = parent
        self.output = output or {}
        self.theme = theme
        self.defaults = defaults or {}
        self.result = None
        
        self._create_dialog()
    
    def _create_dialog(self):
        """Create the dialog."""
        self.dialog = tk.Toplevel(self.parent)
        self.dialog.title("OSC Output")
        self.dialog.geometry("400x300")
        self.dialog.transient(self.parent)
        self.dialog.grab_set()
        self.dialog.configure(bg=self.theme.bg)
        
        frame = tk.Frame(self.dialog, bg=self.theme.bg, padx=20, pady=20)
        frame.pack(fill="both", expand=True)
        
        # When
        tk.Label(frame, text="When:", bg=self.theme.bg, fg=self.theme.fg).grid(
            row=0, column=0, sticky="w", pady=5)
        self.when_var = tk.StringVar(value=self.output.get('when', 'start'))
        when_combo = ttk.Combobox(frame, textvariable=self.when_var, width=15,
                                   values=['start', 'end'], state='readonly')
        when_combo.grid(row=0, column=1, sticky="w", pady=5)
        
        # Target IP - use default from settings if no output value
        default_ip = self.defaults.get('osc_output_ip', '127.0.0.1')
        tk.Label(frame, text="Target IP:", bg=self.theme.bg, fg=self.theme.fg).grid(
            row=1, column=0, sticky="w", pady=5)
        self.ip_var = tk.StringVar(value=self.output.get('osc_ip', default_ip))
        tk.Entry(frame, textvariable=self.ip_var, width=20,
                 bg=self.theme.entry_bg, fg=self.theme.entry_fg).grid(
            row=1, column=1, sticky="w", pady=5)
        
        # Target Port - use default from settings if no output value
        default_port = self.defaults.get('osc_output_port', 8000)
        tk.Label(frame, text="Target Port:", bg=self.theme.bg, fg=self.theme.fg).grid(
            row=2, column=0, sticky="w", pady=5)
        self.port_var = tk.IntVar(value=self.output.get('osc_port', default_port))
        tk.Entry(frame, textvariable=self.port_var, width=10,
                 bg=self.theme.entry_bg, fg=self.theme.entry_fg).grid(
            row=2, column=1, sticky="w", pady=5)
        
        # Address
        tk.Label(frame, text="OSC Address:", bg=self.theme.bg, fg=self.theme.fg).grid(
            row=3, column=0, sticky="w", pady=5)
        self.address_var = tk.StringVar(value=self.output.get('osc_address', '/cue/fired'))
        tk.Entry(frame, textvariable=self.address_var, width=25,
                 bg=self.theme.entry_bg, fg=self.theme.entry_fg).grid(
            row=3, column=1, sticky="w", pady=5)
        
        # Arguments
        tk.Label(frame, text="Arguments:", bg=self.theme.bg, fg=self.theme.fg).grid(
            row=4, column=0, sticky="w", pady=5)
        args = self.output.get('osc_args', [])
        self.args_var = tk.StringVar(value=', '.join(str(a) for a in args) if args else "")
        tk.Entry(frame, textvariable=self.args_var, width=25,
                 bg=self.theme.entry_bg, fg=self.theme.entry_fg).grid(
            row=4, column=1, sticky="w", pady=5)
        tk.Label(frame, text="(comma-separated)", bg=self.theme.bg,
                 fg=self.theme.panel_fg, font=("Segoe UI", 8)).grid(
            row=5, column=1, sticky="w")
        
        # Enabled
        self.enabled_var = tk.BooleanVar(value=self.output.get('enabled', True))
        tk.Checkbutton(frame, text="Enabled", variable=self.enabled_var,
                       bg=self.theme.bg, fg=self.theme.fg,
                       selectcolor=self.theme.entry_bg).grid(
            row=6, column=0, columnspan=2, sticky="w", pady=10)
        
        # Buttons
        btn_frame = tk.Frame(frame, bg=self.theme.bg)
        btn_frame.grid(row=7, column=0, columnspan=2, sticky="e", pady=(10, 0))
        
        tk.Button(btn_frame, text="Cancel", command=self._cancel,
                  bg=self.theme.button_bg, fg=self.theme.button_fg,
                  relief="flat", padx=15).pack(side="right", padx=5)
        tk.Button(btn_frame, text="Save", command=self._save,
                  bg=self.theme.success, fg="#ffffff",
                  relief="flat", padx=15).pack(side="right")
    
    def _save(self):
        """Save output."""
        args = []
        if self.args_var.get().strip():
            for a in self.args_var.get().split(','):
                a = a.strip()
                try:
                    args.append(float(a) if '.' in a else int(a))
                except ValueError:
                    args.append(a)
        
        self.result = {
            'type': 'osc',
            'when': self.when_var.get(),
            'osc_ip': self.ip_var.get(),
            'osc_port': self.port_var.get(),
            'osc_address': self.address_var.get(),
            'osc_args': args,
            'enabled': self.enabled_var.get()
        }
        self.dialog.destroy()
    
    def _cancel(self):
        self.result = None
        self.dialog.destroy()


class MIDIOutputDialog:
    """Dialog for editing MIDI output actions."""
    
    def __init__(self, parent, output: dict, theme):
        self.parent = parent
        self.output = output or {}
        self.theme = theme
        self.result = None
        
        self._create_dialog()
    
    def _create_dialog(self):
        """Create the dialog."""
        self.dialog = tk.Toplevel(self.parent)
        self.dialog.title("MIDI Output")
        self.dialog.geometry("400x300")
        self.dialog.transient(self.parent)
        self.dialog.grab_set()
        self.dialog.configure(bg=self.theme.bg)
        
        frame = tk.Frame(self.dialog, bg=self.theme.bg, padx=20, pady=20)
        frame.pack(fill="both", expand=True)
        
        # When
        tk.Label(frame, text="When:", bg=self.theme.bg, fg=self.theme.fg).grid(
            row=0, column=0, sticky="w", pady=5)
        self.when_var = tk.StringVar(value=self.output.get('when', 'start'))
        when_combo = ttk.Combobox(frame, textvariable=self.when_var, width=15,
                                   values=['start', 'end'], state='readonly')
        when_combo.grid(row=0, column=1, sticky="w", pady=5)
        
        # Type
        tk.Label(frame, text="Type:", bg=self.theme.bg, fg=self.theme.fg).grid(
            row=1, column=0, sticky="w", pady=5)
        self.type_var = tk.StringVar(value=self.output.get('type', 'midi_note'))
        type_combo = ttk.Combobox(frame, textvariable=self.type_var, width=15,
                                   values=['midi_note', 'midi_cc'], state='readonly')
        type_combo.grid(row=1, column=1, sticky="w", pady=5)
        
        # Channel
        tk.Label(frame, text="Channel (1-16):", bg=self.theme.bg, fg=self.theme.fg).grid(
            row=2, column=0, sticky="w", pady=5)
        self.channel_var = tk.IntVar(value=self.output.get('midi_channel', 0) + 1)
        tk.Spinbox(frame, textvariable=self.channel_var, from_=1, to=16, width=10,
                   bg=self.theme.entry_bg, fg=self.theme.entry_fg).grid(
            row=2, column=1, sticky="w", pady=5)
        
        # Note
        tk.Label(frame, text="Note (0-127):", bg=self.theme.bg, fg=self.theme.fg).grid(
            row=3, column=0, sticky="w", pady=5)
        self.note_var = tk.IntVar(value=self.output.get('midi_note', 60))
        tk.Spinbox(frame, textvariable=self.note_var, from_=0, to=127, width=10,
                   bg=self.theme.entry_bg, fg=self.theme.entry_fg).grid(
            row=3, column=1, sticky="w", pady=5)
        
        # Velocity
        tk.Label(frame, text="Velocity (0-127):", bg=self.theme.bg, fg=self.theme.fg).grid(
            row=4, column=0, sticky="w", pady=5)
        self.velocity_var = tk.IntVar(value=self.output.get('midi_velocity', 100))
        tk.Spinbox(frame, textvariable=self.velocity_var, from_=0, to=127, width=10,
                   bg=self.theme.entry_bg, fg=self.theme.entry_fg).grid(
            row=4, column=1, sticky="w", pady=5)
        
        # Enabled
        self.enabled_var = tk.BooleanVar(value=self.output.get('enabled', True))
        tk.Checkbutton(frame, text="Enabled", variable=self.enabled_var,
                       bg=self.theme.bg, fg=self.theme.fg,
                       selectcolor=self.theme.entry_bg).grid(
            row=5, column=0, columnspan=2, sticky="w", pady=10)
        
        # Buttons
        btn_frame = tk.Frame(frame, bg=self.theme.bg)
        btn_frame.grid(row=6, column=0, columnspan=2, sticky="e", pady=(10, 0))
        
        tk.Button(btn_frame, text="Cancel", command=self._cancel,
                  bg=self.theme.button_bg, fg=self.theme.button_fg,
                  relief="flat", padx=15).pack(side="right", padx=5)
        tk.Button(btn_frame, text="Save", command=self._save,
                  bg=self.theme.success, fg="#ffffff",
                  relief="flat", padx=15).pack(side="right")
    
    def _save(self):
        """Save output."""
        self.result = {
            'type': self.type_var.get(),
            'when': self.when_var.get(),
            'midi_channel': self.channel_var.get() - 1,
            'midi_note': self.note_var.get(),
            'midi_velocity': self.velocity_var.get(),
            'enabled': self.enabled_var.get()
        }
        self.dialog.destroy()
    
    def _cancel(self):
        self.result = None
        self.dialog.destroy()


class RedundancySettingsDialog:
    """Dialog for configuring primary/backup redundancy settings."""
    
    def __init__(self, parent, settings: dict, theme, on_save):
        """
        Args:
            parent: Parent window
            settings: Dict with current settings
            theme: Theme object
            on_save: Callback(settings_dict) when saved
        """
        self.parent = parent
        self.settings = settings or {}
        self.theme = theme
        self.on_save = on_save
        
        self._create_dialog()
    
    def _create_dialog(self):
        """Create the dialog."""
        self.dialog = tk.Toplevel(self.parent)
        self.dialog.title("Redundancy Settings")
        self.dialog.transient(self.parent)
        self.dialog.grab_set()
        self.dialog.configure(bg=self.theme.bg)
        
        # Create canvas with scrollbar for scrolling
        canvas_frame = tk.Frame(self.dialog, bg=self.theme.bg)
        canvas_frame.pack(fill="both", expand=True)
        
        canvas = tk.Canvas(canvas_frame, bg=self.theme.bg, highlightthickness=0)
        scrollbar = ttk.Scrollbar(canvas_frame, orient="vertical", command=canvas.yview)
        
        # Main frame inside canvas with padding
        frame = tk.Frame(canvas, bg=self.theme.bg, padx=20, pady=20)
        
        # Create window in canvas
        canvas_window = canvas.create_window((0, 0), window=frame, anchor="nw")
        
        # Configure scrolling
        def configure_scroll(event):
            canvas.configure(scrollregion=canvas.bbox("all"))
            # Make canvas window width match canvas width
            canvas.itemconfig(canvas_window, width=event.width)
        
        def on_mousewheel(event):
            canvas.yview_scroll(int(-1 * (event.delta / 120)), "units")
        
        canvas.bind("<Configure>", configure_scroll)
        canvas.bind_all("<MouseWheel>", on_mousewheel)
        
        # Pack canvas and scrollbar
        canvas.pack(side="left", fill="both", expand=True)
        scrollbar.pack(side="right", fill="y")
        canvas.configure(yscrollcommand=scrollbar.set)
        
        row = 0
        
        # Enable redundancy
        self.enabled_var = tk.BooleanVar(value=self.settings.get('enabled', False))
        tk.Checkbutton(frame, text="Enable Redundancy System", variable=self.enabled_var,
                       bg=self.theme.bg, fg=self.theme.fg, selectcolor=self.theme.entry_bg,
                       font=("Segoe UI", 10, "bold"),
                       command=self._on_enable_toggle).grid(
            row=row, column=0, columnspan=2, sticky="w", pady=(0, 15))
        row += 1
        
        # Mode selection
        tk.Label(frame, text="Mode:", bg=self.theme.bg, fg=self.theme.fg).grid(
            row=row, column=0, sticky="w", pady=5)
        self.mode_var = tk.StringVar(value=self.settings.get('mode', 'standalone'))
        mode_frame = tk.Frame(frame, bg=self.theme.bg)
        mode_frame.grid(row=row, column=1, sticky="w", pady=5)
        
        def on_mode_change():
            """Auto-enable/disable redundancy based on mode selection."""
            mode = self.mode_var.get()
            if mode in ('primary', 'backup'):
                self.enabled_var.set(True)
            else:
                self.enabled_var.set(False)
            self._on_enable_toggle()
        
        tk.Radiobutton(mode_frame, text="Standalone", variable=self.mode_var,
                       value="standalone", bg=self.theme.bg, fg=self.theme.fg,
                       selectcolor=self.theme.entry_bg, command=on_mode_change).pack(side="left", padx=(0, 10))
        tk.Radiobutton(mode_frame, text="Primary", variable=self.mode_var,
                       value="primary", bg=self.theme.bg, fg=self.theme.fg,
                       selectcolor=self.theme.entry_bg, command=on_mode_change).pack(side="left", padx=(0, 10))
        tk.Radiobutton(mode_frame, text="Backup", variable=self.mode_var,
                       value="backup", bg=self.theme.bg, fg=self.theme.fg,
                       selectcolor=self.theme.entry_bg, command=on_mode_change).pack(side="left")
        row += 1
        
        # Separator
        ttk.Separator(frame, orient="horizontal").grid(
            row=row, column=0, columnspan=2, sticky="ew", pady=15)
        row += 1
        
        # Partner settings section
        tk.Label(frame, text="Partner Configuration", bg=self.theme.bg, fg=self.theme.fg,
                 font=("Segoe UI", 10, "bold")).grid(
            row=row, column=0, columnspan=2, sticky="w", pady=(0, 10))
        row += 1
        
        # Partner IP
        tk.Label(frame, text="Partner IP Address:", bg=self.theme.bg, fg=self.theme.fg).grid(
            row=row, column=0, sticky="w", pady=5)
        self.partner_ip_var = tk.StringVar(value=self.settings.get('partner_ip', ''))
        self.partner_ip_entry = tk.Entry(frame, textvariable=self.partner_ip_var, width=20,
                                          bg=self.theme.entry_bg, fg=self.theme.entry_fg)
        self.partner_ip_entry.grid(row=row, column=1, sticky="w", pady=5)
        row += 1
        
        # Sync Port (our listen port)
        tk.Label(frame, text="Listen Port:", bg=self.theme.bg, fg=self.theme.fg).grid(
            row=row, column=0, sticky="w", pady=5)
        self.sync_port_var = tk.IntVar(value=self.settings.get('sync_port', 9999))
        tk.Spinbox(frame, textvariable=self.sync_port_var, from_=1024, to=65535, width=10,
                   bg=self.theme.entry_bg, fg=self.theme.entry_fg).grid(
            row=row, column=1, sticky="w", pady=5)
        row += 1
        
        # Partner Port (port partner listens on - for same-machine testing)
        tk.Label(frame, text="Partner Port:", bg=self.theme.bg, fg=self.theme.fg).grid(
            row=row, column=0, sticky="w", pady=5)
        self.partner_port_var = tk.IntVar(value=self.settings.get('partner_port', 9999))
        tk.Spinbox(frame, textvariable=self.partner_port_var, from_=1024, to=65535, width=10,
                   bg=self.theme.entry_bg, fg=self.theme.entry_fg).grid(
            row=row, column=1, sticky="w", pady=5)
        tk.Label(frame, text="(Use different port for same-machine testing)", 
                 bg=self.theme.bg, fg=self.theme.panel_fg, font=("Segoe UI", 8)).grid(
            row=row, column=1, sticky="e", pady=5, padx=(100, 0))
        row += 1
        
        # Network Interface (for multi-homed systems)
        tk.Label(frame, text="Network Interface:", bg=self.theme.bg, fg=self.theme.fg).grid(
            row=row, column=0, sticky="w", pady=5)
        interfaces = get_network_interfaces()
        self.interface_var = tk.StringVar(value=self.settings.get('interface', '0.0.0.0'))
        interface_combo = ttk.Combobox(frame, textvariable=self.interface_var, width=18,
                                        values=interfaces)
        interface_combo.grid(row=row, column=1, sticky="w", pady=5)
        tk.Label(frame, text="(Bind to specific interface for sync)", 
                 bg=self.theme.bg, fg=self.theme.panel_fg, font=("Segoe UI", 8)).grid(
            row=row, column=1, sticky="e", pady=5, padx=(100, 0))
        row += 1
        
        # Separator
        ttk.Separator(frame, orient="horizontal").grid(
            row=row, column=0, columnspan=2, sticky="ew", pady=15)
        row += 1
        
        # Failover settings section
        tk.Label(frame, text="Failover Configuration", bg=self.theme.bg, fg=self.theme.fg,
                 font=("Segoe UI", 10, "bold")).grid(
            row=row, column=0, columnspan=2, sticky="w", pady=(0, 10))
        row += 1
        
        # Failover timeout
        tk.Label(frame, text="Failover Timeout (ms):", bg=self.theme.bg, fg=self.theme.fg).grid(
            row=row, column=0, sticky="w", pady=5)
        self.timeout_var = tk.IntVar(value=int(self.settings.get('failover_timeout', 1.0) * 1000))
        tk.Spinbox(frame, textvariable=self.timeout_var, from_=100, to=10000, increment=100, width=10,
                   bg=self.theme.entry_bg, fg=self.theme.entry_fg).grid(
            row=row, column=1, sticky="w", pady=5)
        row += 1
        
        # Auto-takeover checkbox
        self.auto_takeover_var = tk.BooleanVar(value=self.settings.get('auto_takeover', True))
        tk.Checkbutton(frame, text="Auto-takeover on heartbeat loss", variable=self.auto_takeover_var,
                       bg=self.theme.bg, fg=self.theme.fg, selectcolor=self.theme.entry_bg).grid(
            row=row, column=0, columnspan=2, sticky="w", pady=5)
        row += 1
        
        # Auto-release checkbox
        self.auto_release_var = tk.BooleanVar(value=self.settings.get('auto_release', True))
        tk.Checkbutton(frame, text="Auto-release when primary recovers", variable=self.auto_release_var,
                       bg=self.theme.bg, fg=self.theme.fg, selectcolor=self.theme.entry_bg).grid(
            row=row, column=0, columnspan=2, sticky="w", pady=5)
        row += 1
        
        # Separator
        ttk.Separator(frame, orient="horizontal").grid(
            row=row, column=0, columnspan=2, sticky="ew", pady=15)
        row += 1
        
        # File Sync settings section
        tk.Label(frame, text="File Sync Configuration", bg=self.theme.bg, fg=self.theme.fg,
                 font=("Segoe UI", 10, "bold")).grid(
            row=row, column=0, columnspan=2, sticky="w", pady=(0, 10))
        row += 1
        
        # Home folder
        tk.Label(frame, text="Home Folder:", bg=self.theme.bg, fg=self.theme.fg).grid(
            row=row, column=0, sticky="w", pady=5)
        
        home_folder_frame = tk.Frame(frame, bg=self.theme.bg)
        home_folder_frame.grid(row=row, column=1, sticky="ew", pady=5)
        
        self.home_folder_var = tk.StringVar(value=self.settings.get('home_folder', ''))
        self.home_folder_entry = tk.Entry(home_folder_frame, textvariable=self.home_folder_var, width=25,
                                           bg=self.theme.entry_bg, fg=self.theme.entry_fg)
        self.home_folder_entry.pack(side="left", fill="x", expand=True)
        
        tk.Button(home_folder_frame, text="Browse...", command=self._browse_home_folder,
                  bg=self.theme.button_bg, fg=self.theme.button_fg,
                  relief="flat", padx=5).pack(side="left", padx=(5, 0))
        row += 1
        
        tk.Label(frame, text="Timeline and audio files will be synced from this folder", 
                 bg=self.theme.bg, fg=self.theme.panel_fg, font=("Segoe UI", 8)).grid(
            row=row, column=0, columnspan=2, sticky="w", pady=(0, 10))
        row += 1
        
        # Status indicator
        self.status_frame = tk.Frame(frame, bg=self.theme.bg)
        self.status_frame.grid(row=row, column=0, columnspan=2, sticky="w", pady=(15, 0))
        self.status_label = tk.Label(self.status_frame, text="", bg=self.theme.bg,
                                      font=("Segoe UI", 9, "italic"))
        self.status_label.pack(side="left")
        row += 1
        
        # Unbind mousewheel when dialog closes
        def on_close():
            canvas.unbind_all("<MouseWheel>")
            self.dialog.destroy()
        
        self._on_close = on_close  # Store for buttons to use
        
        # Buttons
        btn_frame = tk.Frame(frame, bg=self.theme.bg)
        btn_frame.grid(row=row, column=0, columnspan=2, sticky="e", pady=(20, 0))
        
        tk.Button(btn_frame, text="Cancel", command=on_close,
                  bg=self.theme.button_bg, fg=self.theme.button_fg,
                  relief="flat", padx=15).pack(side="right", padx=5)
        tk.Button(btn_frame, text="Save", command=self._save,
                  bg=self.theme.success, fg="#ffffff",
                  relief="flat", padx=15).pack(side="right")
        
        # Initial state update
        self._on_enable_toggle()
        
        # Size dialog after all widgets are added
        self.dialog.update_idletasks()
        frame_width = frame.winfo_reqwidth() + 40  # Add padding for scrollbar
        frame_height = frame.winfo_reqheight()
        
        # Limit height to 600px max, width to 500px
        dialog_width = min(frame_width, 500)
        dialog_height = min(frame_height + 20, 600)
        
        # Center on parent
        x = self.parent.winfo_x() + (self.parent.winfo_width() - dialog_width) // 2
        y = self.parent.winfo_y() + (self.parent.winfo_height() - dialog_height) // 2
        self.dialog.geometry(f"{dialog_width}x{dialog_height}+{x}+{y}")
        
        self.dialog.protocol("WM_DELETE_WINDOW", on_close)
        # Store canvas reference for cleanup
        self._canvas = canvas
    
    def _browse_home_folder(self):
        """Browse for home folder."""
        from tkinter import filedialog
        folder = filedialog.askdirectory(
            title="Select Home Folder for File Sync",
            initialdir=self.home_folder_var.get() or os.path.expanduser("~")
        )
        if folder:
            self.home_folder_var.set(folder)
    
    def _on_enable_toggle(self):
        """Handle enable checkbox toggle."""
        enabled = self.enabled_var.get()
        state = "normal" if enabled else "disabled"
        
        # Update visual feedback
        if enabled:
            self.status_label.configure(text="Redundancy will be enabled on save",
                                        fg=self.theme.success)
        else:
            self.status_label.configure(text="Redundancy disabled (standalone mode)",
                                        fg=self.theme.panel_fg)
    
    def _save(self):
        """Save settings and close dialog."""
        # Validate partner IP if enabled and not standalone
        if self.enabled_var.get() and self.mode_var.get() != 'standalone':
            partner_ip = self.partner_ip_var.get().strip()
            if not partner_ip:
                messagebox.showerror("Validation Error",
                                    "Partner IP address is required when redundancy is enabled.")
                return
            # Basic IP validation
            parts = partner_ip.split('.')
            if len(parts) != 4:
                messagebox.showerror("Validation Error",
                                    "Invalid IP address format. Use format: 192.168.1.100")
                return
            try:
                for part in parts:
                    num = int(part)
                    if num < 0 or num > 255:
                        raise ValueError()
            except ValueError:
                messagebox.showerror("Validation Error",
                                    "Invalid IP address. Each octet must be 0-255.")
                return
        
        # Build settings dict
        result = {
            'enabled': self.enabled_var.get(),
            'mode': self.mode_var.get(),
            'partner_ip': self.partner_ip_var.get().strip(),
            'sync_port': self.sync_port_var.get(),
            'partner_port': self.partner_port_var.get(),
            'interface': self.interface_var.get(),
            'failover_timeout': self.timeout_var.get() / 1000.0,  # Convert to seconds
            'auto_takeover': self.auto_takeover_var.get(),
            'auto_release': self.auto_release_var.get(),
            'home_folder': self.home_folder_var.get().strip()
        }
        
        self.on_save(result)
        self._on_close()  # Use shared close function to unbind mousewheel


class RemoteControlSettingsDialog:
    """Dialog for configuring web remote control settings."""
    
    def __init__(self, parent, settings: dict, theme, on_save):
        """
        Args:
            parent: Parent window
            settings: Dict with current settings
            theme: Theme object
            on_save: Callback(settings_dict) when saved
        """
        self.parent = parent
        self.settings = settings or {}
        self.theme = theme
        self.on_save = on_save
        
        self._create_dialog()
    
    def _create_dialog(self):
        """Create the dialog."""
        self.dialog = tk.Toplevel(self.parent)
        self.dialog.title("Remote Control Settings")
        self.dialog.transient(self.parent)
        self.dialog.grab_set()
        self.dialog.configure(bg=self.theme.bg)
        
        # Main frame with padding
        frame = tk.Frame(self.dialog, bg=self.theme.bg, padx=20, pady=20)
        frame.pack(fill="both", expand=True)
        
        row = 0
        
        # Enable remote control
        self.enabled_var = tk.BooleanVar(value=self.settings.get('enabled', False))
        tk.Checkbutton(frame, text="Enable Web Remote Control", variable=self.enabled_var,
                       bg=self.theme.bg, fg=self.theme.fg, selectcolor=self.theme.entry_bg,
                       font=("Segoe UI", 10, "bold"),
                       command=self._on_enable_toggle).grid(
            row=row, column=0, columnspan=2, sticky="w", pady=(0, 15))
        row += 1
        
        # Separator
        ttk.Separator(frame, orient="horizontal").grid(
            row=row, column=0, columnspan=2, sticky="ew", pady=10)
        row += 1
        
        # Server settings section
        tk.Label(frame, text="Server Configuration", bg=self.theme.bg, fg=self.theme.fg,
                 font=("Segoe UI", 10, "bold")).grid(
            row=row, column=0, columnspan=2, sticky="w", pady=(0, 10))
        row += 1
        
        # Port
        tk.Label(frame, text="Port:", bg=self.theme.bg, fg=self.theme.fg).grid(
            row=row, column=0, sticky="w", pady=5)
        self.port_var = tk.IntVar(value=self.settings.get('port', 8080))
        self.port_spinbox = tk.Spinbox(frame, textvariable=self.port_var, from_=1024, to=65535, width=10,
                                        bg=self.theme.entry_bg, fg=self.theme.entry_fg)
        self.port_spinbox.grid(row=row, column=1, sticky="w", pady=5)
        row += 1
        
        # PIN
        tk.Label(frame, text="PIN:", bg=self.theme.bg, fg=self.theme.fg).grid(
            row=row, column=0, sticky="w", pady=5)
        self.pin_var = tk.StringVar(value=self.settings.get('pin', '1234'))
        self.pin_entry = tk.Entry(frame, textvariable=self.pin_var, width=15,
                                   bg=self.theme.entry_bg, fg=self.theme.entry_fg, show="*")
        self.pin_entry.grid(row=row, column=1, sticky="w", pady=5)
        
        # Show/hide PIN toggle
        self.show_pin_var = tk.BooleanVar(value=False)
        tk.Checkbutton(frame, text="Show", variable=self.show_pin_var,
                       bg=self.theme.bg, fg=self.theme.panel_fg, selectcolor=self.theme.entry_bg,
                       command=self._toggle_pin_visibility).grid(
            row=row, column=1, sticky="e", padx=(80, 0))
        row += 1
        
        # Separator
        ttk.Separator(frame, orient="horizontal").grid(
            row=row, column=0, columnspan=2, sticky="ew", pady=15)
        row += 1
        
        # Status/URL display
        self.status_frame = tk.Frame(frame, bg=self.theme.bg)
        self.status_frame.grid(row=row, column=0, columnspan=2, sticky="ew", pady=(0, 10))
        
        tk.Label(self.status_frame, text="Access URL:", bg=self.theme.bg, fg=self.theme.fg).pack(anchor="w")
        
        # URL display frame with copy button
        url_row = tk.Frame(self.status_frame, bg=self.theme.bg)
        url_row.pack(fill="x", pady=5)
        
        self.url_label = tk.Label(url_row, text="", bg=self.theme.entry_bg, fg=self.theme.entry_fg,
                                   font=("Consolas", 10), padx=10, pady=5, relief="sunken")
        self.url_label.pack(side="left", fill="x", expand=True)
        
        self.copy_btn = tk.Button(url_row, text="📋 Copy", command=self._copy_url,
                                   bg=self.theme.button_bg, fg=self.theme.button_fg,
                                   relief="flat", padx=10)
        self.copy_btn.pack(side="right", padx=(5, 0))
        
        # QR code display
        self.qr_frame = tk.Frame(self.status_frame, bg=self.theme.bg)
        self.qr_frame.pack(pady=(8, 4))
        self.qr_label = tk.Label(self.qr_frame, bg="#ffffff", padx=4, pady=4)
        self.qr_label.pack()
        self._qr_photo = None  # Keep reference to prevent GC
        
        self.status_label = tk.Label(self.status_frame, text="", bg=self.theme.bg,
                                      font=("Segoe UI", 9, "italic"))
        self.status_label.pack(anchor="w")
        row += 1
        
        # Instructions
        instructions = tk.Label(frame, 
                                text="Connect from any device on the same network.\n"
                                     "Scan the QR code or enter the URL in a browser.",
                                bg=self.theme.bg, fg=self.theme.panel_fg, 
                                font=("Segoe UI", 9),
                                justify="left")
        instructions.grid(row=row, column=0, columnspan=2, sticky="w", pady=(0, 10))
        row += 1
        
        # Buttons
        btn_frame = tk.Frame(frame, bg=self.theme.bg)
        btn_frame.grid(row=row, column=0, columnspan=2, sticky="e", pady=(10, 0))
        
        tk.Button(btn_frame, text="Cancel", command=self.dialog.destroy,
                  bg=self.theme.button_bg, fg=self.theme.button_fg,
                  relief="flat", padx=15).pack(side="right", padx=5)
        tk.Button(btn_frame, text="Save", command=self._save,
                  bg=self.theme.success, fg="#ffffff",
                  relief="flat", padx=15).pack(side="right")
        
        # Initial state update
        self._on_enable_toggle()
        self._update_url()
        
        # Size and center dialog
        self.dialog.update_idletasks()
        width = 420
        height = max(self.dialog.winfo_reqheight(), 520)
        
        x = self.parent.winfo_x() + (self.parent.winfo_width() - width) // 2
        y = self.parent.winfo_y() + (self.parent.winfo_height() - height) // 2
        self.dialog.geometry(f"{width}x{height}+{x}+{y}")
    
    def _toggle_pin_visibility(self):
        """Toggle PIN visibility."""
        if self.show_pin_var.get():
            self.pin_entry.configure(show="")
        else:
            self.pin_entry.configure(show="*")
    
    def _on_enable_toggle(self):
        """Handle enable checkbox toggle."""
        enabled = self.enabled_var.get()
        state = "normal" if enabled else "disabled"
        
        self.port_spinbox.configure(state=state)
        self.pin_entry.configure(state=state)
        
        if enabled:
            self.status_label.configure(text="Remote control will be enabled on save",
                                        fg=self.theme.success)
        else:
            self.status_label.configure(text="Remote control disabled",
                                        fg=self.theme.panel_fg)
    
    def _copy_url(self):
        """Copy the access URL to clipboard."""
        url = self.url_label.cget("text")
        if url:
            self.dialog.clipboard_clear()
            self.dialog.clipboard_append(url)
            # Visual feedback
            original_text = self.copy_btn.cget("text")
            self.copy_btn.configure(text="✓ Copied!")
            self.dialog.after(1500, lambda: self.copy_btn.configure(text=original_text))
    
    def _update_url(self):
        """Update the URL display and QR code."""
        import socket
        try:
            # Get local IP
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            s.connect(('8.8.8.8', 80))
            local_ip = s.getsockname()[0]
            s.close()
            url = f"http://{local_ip}:{self.port_var.get()}"
        except:
            url = f"http://localhost:{self.port_var.get()}"
        
        self.url_label.configure(text=url)
        
        # Generate QR code
        try:
            import segno
            import io
            qr = segno.make(url)
            buf = io.BytesIO()
            qr.save(buf, kind="ppm", scale=4, border=1)
            buf.seek(0)
            self._qr_photo = tk.PhotoImage(data=buf.getvalue())
            self.qr_label.configure(image=self._qr_photo)
        except Exception:
            self.qr_label.configure(image="", text="QR unavailable")
    
    def _save(self):
        """Save settings and close dialog."""
        # Validate PIN
        pin = self.pin_var.get().strip()
        if self.enabled_var.get() and len(pin) < 4:
            from tkinter import messagebox
            messagebox.showerror("Validation Error",
                                "PIN must be at least 4 characters.")
            return
        
        # Build settings dict
        result = {
            'enabled': self.enabled_var.get(),
            'port': self.port_var.get(),
            'pin': pin
        }
        
        self.on_save(result)
        self.dialog.destroy()


# =============================================================================
# MAIN APPLICATION CLASS
# =============================================================================

class TimelinePlayerGUI:
    """Main Timeline Player application."""
    
    VERSION = "1.0.0"
    
    _PLAYER_API_KEY = "aptr_bI8N53HlCy_BkGoESUlHV4y17J4Y4x_2CW_QqT99oK4"

    def __init__(self):
        """Initialize the player."""
        # Appertini client and logger (set by player_main.py after construction)
        self._appertini_client = None
        self._logger = None
        self._is_licensed = False

        # Settings
        self.settings = SettingsManager(
            "~/.timeline_player_settings.json",
            defaults=TIMELINE_DEFAULTS
        )
        
        # Current theme
        theme_name = self.settings.get('theme', 'light')
        self.theme: Theme = get_theme(theme_name)
        self._setup_theme_colors()
        
        # Cuesheet
        self.cuesheet: Optional[Cuesheet] = None
        self.current_cue_index: int = -1
        self.armed_cue_index: int = -1
        self._played_cues: set = set()  # Track which cues have been played
        self._next_cue_index: int = 0  # Index of next cue to be triggered
        
        # Playback state
        self.is_playing = False
        self._is_paused = False
        self.is_locked = False  # Lock mode for show
        
        # Playback engine state
        self.timeline_data: Optional[List[Dict]] = None
        self.audio_file: Optional[str] = None
        self.audio_duration: float = 0.0
        self.playhead_pos: float = 0.0
        self._playback_thread: Optional[threading.Thread] = None
        self._stop_playback = threading.Event()
        self._playback_start_time: float = 0.0
        self._audio_muted: bool = False  # Audio mute state
        self._is_paused: bool = False  # Pause state for OSC control
        
        # Markers loaded from timeline
        self.midi_markers: List[Dict] = []
        self.osc_markers: List[Dict] = []
        self.tts_markers: List[Dict] = []
        self.smpte_markers: List[Dict] = []
        
        # Lighting effects state (loaded from embedded data in .meta)
        self.lighting_effects: List[Dict] = []  # Effect definitions from timeline
        self._lighting_project: Optional[Any] = None  # LightingProject from embedded data
        self._effect_engine: Optional[Any] = None  # EffectEngine for playback
        self._effect_executor: Optional[Any] = None  # EffectExecutor for shared effect logic
        self._active_lighting_effects: Dict[str, Dict] = {}  # Currently running effects {effect_id: effect_data}
        
        # Session priority settings (loaded from .meta file)
        self._session_priority_enabled: bool = False
        self._session_priorities: Dict[int, int] = {}
        self._session_enabled: Dict[int, bool] = {}  # Track enabled/disabled sessions
        
        # Per-lane timecode state
        # Each lane has: {source: 'smpte'|'mtc', device: str, frame_rate: float, is_master: bool}
        self.timecode_lanes: List[Dict] = []  # Lane configurations
        self.timecode_lane_listeners: Dict[int, Dict] = {}  # Per-lane listener state
        self.timecode_master_lane: int = -1  # Index of master lane (-1 = none)
        self.timecode_lane_values: Dict[int, Dict] = {}  # Current timecode per lane
        
        # I/O Activity tracking
        self._artnet_packet_count: int = 0
        self._last_artnet_universe: int = -1
        self._last_osc_message: str = "--"
        self._last_midi_message: str = "--"
        
        # Trigger listening state
        self._triggers_armed: bool = False
        self._last_trigger_received: str = "--"
        
        # Track unsaved changes
        self._dirty: bool = False
        
        # File modification tracking for external changes
        self._file_mtimes: Dict[str, float] = {}  # path -> mtime
        self._file_check_interval: int = 3000  # ms between checks
        
        # I/O components (initialized later)
        self.artnet_sender: Optional[ArtNetSender] = None
        self.osc_client: Optional[OSCClient] = None
        self.osc_server: Optional[OSCServer] = None
        self.midi_sender: Optional[MIDISender] = None
        self.midi_receiver: Optional[MIDIReceiver] = None
        self.audio_player: Optional[AudioPlayer] = None
        
        # Video player (separate from audio - for video files with embedded audio)
        self._video_player: Optional[Any] = None  # VideoPlayer instance
        self.video_file: Optional[str] = None  # Current video file path
        self.media_type: str = "audio"  # "audio" or "video"
        self._video_enabled: bool = self.settings.get('video_enabled', True)
        self._video_output_monitor: int = self.settings.get('video_output_monitor', 0)
        self._video_fullscreen_on_play: bool = self.settings.get('video_fullscreen_on_play', True)
        self._video_force_fullscreen: bool = self.settings.get('video_force_fullscreen', True)  # Ignore per-timeline setting
        self._video_show_preview: bool = self.settings.get('video_show_preview', False)
        self._video_preview_window = None
        self._video_preview_frame = None
        self._video_preview_visible = False
        self._last_monitor_count: int = 0  # track for hotplug detection
        
        # Redundancy system state
        self._redundancy_enabled: bool = False
        self._redundancy_mode: str = "standalone"  # "standalone", "primary", "backup"
        self._redundancy_partner_ip: str = ""
        self._redundancy_sync_port: int = 9999  # Port we listen on
        self._redundancy_partner_port: int = 9999  # Port partner listens on (different for same-machine testing)
        self._redundancy_interface: str = "0.0.0.0"  # Network interface to bind to
        self._redundancy_failover_timeout: float = 1.0  # seconds
        self._redundancy_auto_takeover: bool = True
        self._redundancy_auto_release: bool = True
        
        # Redundancy runtime state
        self._redundancy_socket: Optional[socket.socket] = None
        self._redundancy_heartbeat_thread: Optional[threading.Thread] = None
        self._redundancy_monitor_thread: Optional[threading.Thread] = None
        self._redundancy_stop_event = threading.Event()
        self._redundancy_last_heartbeat: float = 0.0
        self._redundancy_partner_state: Dict[str, Any] = {}
        self._redundancy_is_active: bool = True  # True = outputs enabled
        self._redundancy_partner_connected: bool = False
        self._redundancy_takeover_time: Optional[float] = None
        self._redundancy_last_playing_state: Optional[Dict[str, Any]] = None  # Last state when partner was playing
        
        # File sync state
        self._sync_home_folder: str = ""  # Home folder for file sync
        self._sync_state: str = "idle"  # "idle", "checking", "syncing", "synced", "error"
        self._sync_progress: float = 0.0  # 0.0 to 1.0
        self._sync_files_total: int = 0
        self._sync_files_done: int = 0
        self._sync_current_file: str = ""
        self._sync_manifest: Dict[str, str] = {}  # filename -> checksum
        self._sync_thread: Optional[threading.Thread] = None
        self._sync_cuesheet_relpath: Optional[str] = None  # Relative path of cuesheet from primary
        self._sync_file_chunks: Dict[str, Dict[int, bytes]] = {}  # Buffer for out-of-order chunks: {relpath: {chunk_num: data}}
        self._sync_file_info: Dict[str, int] = {}  # Track expected total chunks per file: {relpath: total_chunks}
        
        # Web Remote Control state
        self._remote_control_enabled: bool = self.settings.get('remote_control_enabled', False)
        self._remote_control_port: int = self.settings.get('remote_control_port', 8080)
        self._remote_control_pin: str = self.settings.get('remote_control_pin', '1234')
        self._web_remote: Optional[Any] = None  # WebRemoteServer instance
        
        # Build GUI
        self._create_window()
        self._create_menu()
        self._create_main_layout()
        self._create_transport()
        self._create_status_bar()
        
        # Apply theme
        self._apply_theme()
        
        # Initialize I/O
        self._init_io()
        
        # Apply initial fader values to audio/video systems (sliders don't fire callback on creation)
        self._apply_initial_fader_values()
        
        # Update redundancy status indicator
        self._update_redundancy_status()
        
        # Load last cuesheet
        self._load_last_cuesheet()

        # Show license dialog on startup if unregistered
        self.root.after(500, self._check_license_on_startup)
        
        # Create black fullscreen window on secondary monitor at startup if enabled
        self._create_startup_fullscreen_window()
        
        # Start polling for monitor hotplug (detect 2nd monitor connect/disconnect)
        self._start_monitor_hotplug_poll()
        
        # Keyboard bindings
        self._setup_bindings()
    
    def _setup_theme_colors(self):
        """Set up color attributes from theme."""
        self._c_bg = self.theme.bg
        self._c_fg = self.theme.fg
        self._c_panel_bg = self.theme.panel_bg
        self._c_panel_fg = self.theme.panel_fg
        self._c_button_bg = self.theme.button_bg
        self._c_button_fg = self.theme.button_fg
        self._c_entry_bg = self.theme.entry_bg
        self._c_entry_fg = self.theme.entry_fg
        self._c_select_bg = self.theme.select_bg
        self._c_select_fg = self.theme.select_fg
        self._c_highlight = self.theme.highlight
    
    def _create_window(self):
        """Create the main window."""
        self.root = tk.Tk()
        self.root.title("Timeline Player")
        self.root.geometry("1200x800")
        self.root.minsize(800, 600)
        
        # Restore window geometry if saved and valid, otherwise maximize
        saved_geometry = self.settings.get('window_geometry', None)
        saved_state = self.settings.get('window_state', 'zoomed')
        
        if saved_geometry and self._is_geometry_valid(saved_geometry):
            # Restore saved position and size
            try:
                self.root.geometry(saved_geometry)
                if saved_state == 'zoomed':
                    self.root.state('zoomed')
                elif saved_state == 'normal':
                    self.root.state('normal')
            except Exception as e:
                print(f"[Window] Could not restore geometry: {e}")
                # Fall back to maximized
                try:
                    self.root.state("zoomed")
                except Exception:
                    pass
        else:
            # Default: maximize on primary monitor
            try:
                self.root.state("zoomed")
            except Exception:
                pass
        
        # Use 'clam' ttk theme for better color customization (Windows default themes ignore background colors)
        style = ttk.Style()
        style.theme_use('clam')
        
        # Disable default Treeview selection highlighting so our tag colors (running=amber, next=green) show through
        style.map("Treeview",
                 background=[],
                 foreground=[])
        
        # Configure Combobox for dark mode compatibility
        self._configure_combobox_style()
        
        # Set icon if available
        icon_path = os.path.join(os.path.dirname(__file__), '..', 'assets', 'icon_player.ico')
        if not os.path.exists(icon_path):
            icon_path = os.path.join(os.path.dirname(__file__), '..', 'assets', 'icon.ico')
        if os.path.exists(icon_path):
            try:
                self.root.iconbitmap(icon_path)
            except Exception:
                pass
        
        # Configure grid
        self.root.grid_rowconfigure(0, weight=1)
        self.root.grid_columnconfigure(0, weight=1)
    
    def _is_geometry_valid(self, geometry: str) -> bool:
        """Check if the saved geometry is still valid (monitor still connected)."""
        try:
            # Parse geometry string: "widthxheight+x+y"
            import re
            match = re.match(r'(\d+)x(\d+)([+-]\d+)([+-]\d+)', geometry)
            if not match:
                return False
            
            width = int(match.group(1))
            height = int(match.group(2))
            x = int(match.group(3))
            y = int(match.group(4))
            
            # Get screen dimensions
            screen_width = self.root.winfo_screenwidth()
            screen_height = self.root.winfo_screenheight()
            
            # Check if window is at least partially visible on any screen
            # For multi-monitor, this is a simplified check
            # Window center point should be within reasonable bounds
            center_x = x + width // 2
            center_y = y + height // 2
            
            # Allow for multi-monitor setups - accept positions within 2x screen dimensions
            # This handles most dual/triple monitor setups
            if -screen_width <= center_x <= screen_width * 3 and -screen_height <= center_y <= screen_height * 3:
                return True
            
            return False
        except Exception as e:
            print(f"[Window] Geometry validation error: {e}")
            return False
    
    def _save_window_geometry(self):
        """Save current window geometry and state to settings."""
        try:
            # Get current window state
            state = self.root.state()
            self.settings.set('window_state', state)
            
            # Get geometry (even if maximized, so we have it for restore)
            geometry = self.root.geometry()
            self.settings.set('window_geometry', geometry)
            
            print(f"[Window] Saved geometry: {geometry}, state: {state}")
        except Exception as e:
            print(f"[Window] Could not save geometry: {e}")
    
    def _center_dialog_on_parent(self, dialog):
        """Center a dialog on the same monitor as the main window."""
        dialog.update_idletasks()
        
        # Get parent window position and size
        parent_x = self.root.winfo_x()
        parent_y = self.root.winfo_y()
        parent_width = self.root.winfo_width()
        parent_height = self.root.winfo_height()
        
        # Get dialog size
        dialog_width = dialog.winfo_reqwidth()
        dialog_height = dialog.winfo_reqheight()
        
        # Calculate center position relative to parent
        x = parent_x + (parent_width - dialog_width) // 2
        y = parent_y + (parent_height - dialog_height) // 2
        
        # Ensure dialog stays on screen
        x = max(0, x)
        y = max(0, y)
        
        dialog.geometry(f"+{x}+{y}")
    
    def _create_menu(self):
        """Create the menu bar."""
        self.menubar = tk.Menu(self.root)
        self.root.config(menu=self.menubar)
        
        # File menu
        file_menu = tk.Menu(self.menubar, tearoff=0)
        self.menubar.add_cascade(label="File", menu=file_menu)
        file_menu.add_command(label="New Cuesheet", command=self._new_cuesheet, accelerator="Ctrl+N")
        file_menu.add_command(label="Open Cuesheet...", command=self._open_cuesheet, accelerator="Ctrl+O")
        
        # Recent files submenu
        self._recent_files_menu = tk.Menu(file_menu, tearoff=0)
        file_menu.add_cascade(label="Open Recent", menu=self._recent_files_menu)
        self._update_recent_files_menu()
        
        file_menu.add_separator()
        file_menu.add_command(label="Save Cuesheet", command=self._save_cuesheet, accelerator="Ctrl+S")
        file_menu.add_command(label="Save Cuesheet As...", command=self._save_cuesheet_as, accelerator="Ctrl+Shift+S")
        file_menu.add_separator()
        file_menu.add_command(label="Exit", command=self._on_close)
        
        # Edit menu
        edit_menu = tk.Menu(self.menubar, tearoff=0)
        self.menubar.add_cascade(label="Edit", menu=edit_menu)
        edit_menu.add_command(label="Add Cue...", command=self._add_cue, accelerator="Ctrl+A")
        edit_menu.add_command(label="Edit Cue...", command=self._edit_cue, accelerator="Enter")
        edit_menu.add_command(label="Delete Cue", command=self._delete_cue, accelerator="Delete")
        edit_menu.add_separator()
        edit_menu.add_command(label="Move Cue Up", command=lambda: self._move_cue(-1))
        edit_menu.add_command(label="Move Cue Down", command=lambda: self._move_cue(1))
        
        # View menu
        view_menu = tk.Menu(self.menubar, tearoff=0)
        self.menubar.add_cascade(label="View", menu=view_menu)
        self.theme_var = tk.StringVar(value=self.settings.get('theme', 'light'))
        view_menu.add_radiobutton(label="Light Theme", variable=self.theme_var, 
                                  value="light", command=self._change_theme)
        view_menu.add_radiobutton(label="Dark Theme", variable=self.theme_var,
                                  value="dark", command=self._change_theme)
        view_menu.add_separator()
        self.lock_var = tk.BooleanVar(value=False)
        view_menu.add_checkbutton(label="Lock Mode (Show)", variable=self.lock_var,
                                  command=self._toggle_lock)
        view_menu.add_separator()
        self.expand_cues_var = tk.BooleanVar(value=self.settings.get('expand_cues_by_default', False))
        view_menu.add_checkbutton(label="Expand All Cues by Default", variable=self.expand_cues_var,
                                  command=self._toggle_expand_cues)
        view_menu.add_separator()
        self._video_preview_var = tk.BooleanVar(value=self._video_show_preview)
        view_menu.add_checkbutton(label="Show Video Preview", variable=self._video_preview_var,
                                  command=self._toggle_video_preview)
        
        # Settings menu
        settings_menu = tk.Menu(self.menubar, tearoff=0)
        self.menubar.add_cascade(label="Settings", menu=settings_menu)
        settings_menu.add_command(label="Network...", command=self._show_network_settings)
        settings_menu.add_command(label="MIDI...", command=self._show_midi_settings)
        settings_menu.add_command(label="OSC...", command=self._show_osc_settings)
        settings_menu.add_command(label="Audio...", command=self._show_audio_settings)
        settings_menu.add_command(label="Video...", command=self._show_video_settings)
        settings_menu.add_command(label="Timecode...", command=self._show_timecode_settings)
        settings_menu.add_separator()
        # Auto-advance toggle
        self._auto_advance_var = tk.BooleanVar(value=self.settings.get('auto_advance', True))
        settings_menu.add_checkbutton(label="Auto-Advance to Next Cue", 
                                       variable=self._auto_advance_var,
                                       command=self._toggle_auto_advance)
        settings_menu.add_separator()
        settings_menu.add_command(label="Redundancy...", command=self._show_redundancy_settings)
        settings_menu.add_command(label="Remote Control...", command=self._show_remote_control_settings)
        
        # Help menu
        help_menu = tk.Menu(self.menubar, tearoff=0)
        self.menubar.add_cascade(label="Help", menu=help_menu)
        help_menu.add_command(label="User Manual...", command=self._show_user_manual)
        help_menu.add_separator()
        help_menu.add_command(label="OSC Commands...", command=self._show_osc_commands_help)
        help_menu.add_command(label="Keyboard Shortcuts...", command=self._show_keyboard_shortcuts)
        help_menu.add_separator()
        help_menu.add_command(label="License...", command=self._show_register)
        help_menu.add_command(label="About...", command=self._show_about)
    
    def _create_main_layout(self):
        """Create the main layout."""
        # Main container
        self.main_frame = tk.Frame(self.root, bg=self._c_bg)
        self.main_frame.grid(row=0, column=0, sticky="nsew")
        self.main_frame.grid_rowconfigure(0, weight=1)
        self.main_frame.grid_columnconfigure(0, weight=1)
        self.main_frame.grid_columnconfigure(1, weight=2)
        
        # Left panel - Cue list
        self._create_cue_list_panel()
        
        # Right panel - Current cue info and preview
        self._create_cue_info_panel()
    
    def _create_cue_list_panel(self):
        """Create the cue list panel."""
        panel = tk.Frame(self.main_frame, bg=self._c_panel_bg, padx=10, pady=10)
        panel.grid(row=0, column=0, sticky="nsew", padx=(10, 5), pady=10)
        panel.grid_rowconfigure(1, weight=1)
        panel.grid_columnconfigure(0, weight=1)
        
        # Header
        header = tk.Frame(panel, bg=self._c_panel_bg)
        header.grid(row=0, column=0, sticky="ew", pady=(0, 10))
        
        tk.Label(header, text="CUE LIST", font=("Segoe UI", 12, "bold"),
                 bg=self._c_panel_bg, fg=self._c_panel_fg).pack(side="left")
        
        # Add cue button
        add_btn = tk.Button(header, text="+ Add", command=self._add_cue,
                           bg=self._c_button_bg, fg=self._c_button_fg,
                           relief="flat", padx=10)
        add_btn.pack(side="right")
        
        # Cue list treeview - now with tree structure for expandable markers
        tree_frame = tk.Frame(panel, bg=self._c_panel_bg)
        tree_frame.grid(row=1, column=0, sticky="nsew")
        tree_frame.grid_rowconfigure(0, weight=1)
        tree_frame.grid_columnconfigure(0, weight=1)
        
        columns = ("state", "time", "name", "type", "content")
        self.cue_tree = ttk.Treeview(tree_frame, columns=columns, show="tree headings",
                                      selectmode="browse")
        
        # Tree column (for expand/collapse and cue number)
        self.cue_tree.heading("#0", text="#", anchor="w")
        self.cue_tree.column("#0", width=70, minwidth=60)
        
        self.cue_tree.heading("state", text="State")
        self.cue_tree.heading("time", text="Time")
        self.cue_tree.heading("name", text="Name")
        self.cue_tree.heading("type", text="Type")
        self.cue_tree.heading("content", text="Content")
        
        self.cue_tree.column("state", width=80, minwidth=60)
        self.cue_tree.column("time", width=140, minwidth=120)
        self.cue_tree.column("name", width=150, minwidth=80)
        self.cue_tree.column("type", width=60, minwidth=50)
        self.cue_tree.column("content", width=200, minwidth=100)
        
        self.cue_tree.grid(row=0, column=0, sticky="nsew")
        
        # Configure treeview tags (theme-aware)
        self._configure_treeview_tags()
        
        # Scrollbar
        scrollbar = ttk.Scrollbar(tree_frame, orient="vertical", command=self.cue_tree.yview)
        scrollbar.grid(row=0, column=1, sticky="ns")
        self.cue_tree.configure(yscrollcommand=scrollbar.set)
        
        # Enable mouse wheel scrolling on treeview
        def _on_tree_mousewheel(event):
            self.cue_tree.yview_scroll(int(-1 * (event.delta / 120)), "units")
        self.cue_tree.bind("<MouseWheel>", _on_tree_mousewheel)
        
        # Bind events
        self.cue_tree.bind("<Double-1>", self._on_tree_double_click)
        self.cue_tree.bind("<Button-3>", self._show_cue_context_menu)
        self.cue_tree.bind("<<TreeviewSelect>>", self._on_cue_select)
        self.cue_tree.bind("<<TreeviewOpen>>", self._on_cue_expand)
        
        # Drag and drop for reordering cues
        self._drag_data = {"item": None, "start_y": 0}
        self.cue_tree.bind("<ButtonPress-1>", self._on_drag_start)
        self.cue_tree.bind("<B1-Motion>", self._on_drag_motion)
        self.cue_tree.bind("<ButtonRelease-1>", self._on_drag_end)
        
        # Track which cues have been expanded (markers loaded)
        self._expanded_cues: set = set()
        # Cache loaded markers per cue
        self._cue_markers_cache: Dict[int, List[Dict]] = {}
        # Track the standby item (what GO will play) - set by navigation buttons
        self._standby_item: str = "cue_0"
        
        self.cue_list_panel = panel
    
    def _on_tree_double_click(self, event):
        """
        Handle double-click:
        - On cue row: Play that cue from the beginning
        - On marker row: Jump playhead to that marker's time
        """
        item = self.cue_tree.identify_row(event.y)
        print(f"[Player] _on_tree_double_click: event.y={event.y}, identified item={item}")
        if not item:
            print("[Player] _on_tree_double_click: No item identified, returning")
            return "break"  # Prevent default behavior
        
        if item.startswith("marker_"):
            # Double-click on marker - jump to that time
            print(f"[Player] _on_tree_double_click: Marker double-click, jumping to marker")
            self._jump_to_marker(item)
        elif item.startswith("cue_"):
            # Backup systems in standby cannot manually trigger cues
            if self._redundancy_mode == 'backup' and not self._redundancy_is_active:
                print("[Player] _on_tree_double_click: Backup in standby, ignoring")
                return "break"
            # Double-click on cue - select and play it from the beginning
            # Update standby item so GO will fire this cue if needed
            self._standby_item = item
            self.cue_tree.selection_set(item)
            self.cue_tree.focus(item)
            self.cue_tree.see(item)  # Ensure the cue is visible
            # Extract cue index and play directly (always from start)
            try:
                cue_index = int(item.replace("cue_", ""))
                print(f"[Player] _on_tree_double_click: Playing cue index {cue_index} from item '{item}'")
                # Small delay to ensure UI updates before playback starts
                self.root.after(10, lambda idx=cue_index: self._play_cue(idx))
            except ValueError:
                print(f"[Player] _on_tree_double_click: ValueError extracting index from '{item}'")
                pass
        else:
            print(f"[Player] _on_tree_double_click: Unknown item type '{item}'")
        
        return "break"  # Prevent tree from toggling expand/collapse
    
    def _on_drag_start(self, event):
        """Start drag operation for cue reordering."""
        item = self.cue_tree.identify_row(event.y)
        region = self.cue_tree.identify_region(event.x, event.y)
        # Only allow dragging parent cues, not markers, and only from the cell area
        if item and item.startswith("cue_") and region in ("cell", "tree"):
            self._drag_data["item"] = item
            self._drag_data["start_y"] = event.y
            self._drag_data["dragging"] = False
            self._drag_data["last_target"] = None
        else:
            self._drag_data["item"] = None
    
    def _on_drag_motion(self, event):
        """Handle drag motion - show visual feedback."""
        if not self._drag_data.get("item"):
            return
        
        # Only start visual drag if moved enough
        if abs(event.y - self._drag_data["start_y"]) < 15:
            return
        
        if not self._drag_data.get("dragging"):
            self._drag_data["dragging"] = True
        
        # Change cursor to indicate dragging
        self.cue_tree.configure(cursor="hand2")
        
        # Track the row we're hovering over
        target = self.cue_tree.identify_row(event.y)
        if target and target.startswith("cue_") and target != self._drag_data["item"]:
            self._drag_data["last_target"] = target
            # Visual feedback - select the target
            self.cue_tree.selection_set(target)
    
    def _on_drag_end(self, event):
        """End drag operation - reorder cues if valid drop."""
        self.cue_tree.configure(cursor="")  # Reset cursor
        
        if not self._drag_data.get("item"):
            return
        
        # Check if we actually dragged (not just clicked)
        if not self._drag_data.get("dragging"):
            self._drag_data["item"] = None
            return
        
        source_item = self._drag_data["item"]
        # Try to get target from current position, or use last valid target
        target_item = self.cue_tree.identify_row(event.y)
        if not target_item or not target_item.startswith("cue_"):
            target_item = self._drag_data.get("last_target")
        
        # Reset drag data
        self._drag_data["item"] = None
        self._drag_data["dragging"] = False
        self._drag_data["last_target"] = None
        
        # Validate drop target
        if not target_item or not target_item.startswith("cue_"):
            return
        if target_item == source_item:
            return
        
        # Get cue indices
        try:
            source_idx = int(source_item.replace("cue_", ""))
            target_idx = int(target_item.replace("cue_", ""))
        except ValueError:
            return
        
        # Reorder cues in the cuesheet
        if self.cuesheet and 0 <= source_idx < len(self.cuesheet.cues):
            # Remove the cue from its current position
            cue = self.cuesheet.cues.pop(source_idx)
            
            # Adjust target index if source was before target
            if source_idx < target_idx:
                target_idx -= 1
            
            # Insert at new position
            self.cuesheet.cues.insert(target_idx, cue)
            
            # Renumber all cues in order
            for i, cue_dict in enumerate(self.cuesheet.cues):
                cue_dict['number'] = str(i + 1)
            
            # Mark as dirty and refresh
            self._mark_dirty()
            self._refresh_cue_list()
            
            # Re-select the moved cue
            new_item = f"cue_{target_idx}"
            if self.cue_tree.exists(new_item):
                self.cue_tree.selection_set(new_item)
                self.cue_tree.see(new_item)

    def _create_cue_info_panel(self):
        """Create the cue info/preview panel."""
        panel = tk.Frame(self.main_frame, bg=self._c_bg, padx=10, pady=10)
        panel.grid(row=0, column=1, sticky="nsew", padx=(5, 10), pady=10)
        panel.grid_columnconfigure(0, weight=1)
        # Don't give weight to any row - let them size naturally
        
        # Current cue display (large)
        current_frame = tk.Frame(panel, bg=self._c_panel_bg, padx=20, pady=20)
        current_frame.grid(row=0, column=0, sticky="ew", pady=(0, 10))
        current_frame.grid_columnconfigure(1, weight=1)
        
        tk.Label(current_frame, text="CURRENT", font=("Segoe UI", 10),
                 bg=self._c_panel_bg, fg=self._c_panel_fg).grid(row=0, column=0, sticky="w")
        
        self.current_cue_label = tk.Label(current_frame, text="No cue running",
                                          font=("Segoe UI", 24, "bold"),
                                          bg=self._c_panel_bg, fg=self._c_fg)
        self.current_cue_label.grid(row=1, column=0, columnspan=2, sticky="w", pady=(5, 0))
        
        self.current_state_label = tk.Label(current_frame, text="STANDBY",
                                            font=("Segoe UI", 12),
                                            bg=self._c_panel_bg, fg=self.theme.cue_standby)
        self.current_state_label.grid(row=0, column=1, sticky="e")
        
        # Progress bar
        self.progress_frame = tk.Frame(current_frame, bg=self._c_panel_bg)
        self.progress_frame.grid(row=2, column=0, columnspan=2, sticky="ew", pady=(10, 0))
        
        self.progress_bar = ttk.Progressbar(self.progress_frame, mode='determinate', length=400)
        self.progress_bar.pack(fill="x", expand=True)
        
        # Time display row with elapsed, remaining, and total
        time_row = tk.Frame(self.progress_frame, bg=self._c_panel_bg)
        time_row.pack(fill="x", pady=(5, 0))
        
        self.time_label = tk.Label(time_row, text="00:00",
                                   font=("Segoe UI", 10), bg=self._c_panel_bg, fg=self._c_panel_fg)
        self.time_label.pack(side="left")
        
        self.time_remaining_label = tk.Label(time_row, text="-00:00",
                                              font=("Segoe UI", 10, "bold"), bg=self._c_panel_bg, fg=self.theme.warning)
        self.time_remaining_label.pack(side="right")
        
        self.time_total_label = tk.Label(time_row, text="/ 00:00",
                                          font=("Segoe UI", 10), bg=self._c_panel_bg, fg=self._c_panel_fg)
        self.time_total_label.pack(side="right", padx=(0, 10))
        
        # Next cue display
        next_frame = tk.Frame(panel, bg=self._c_panel_bg, padx=20, pady=15)
        next_frame.grid(row=1, column=0, sticky="ew", pady=(0, 10))
        
        tk.Label(next_frame, text="NEXT", font=("Segoe UI", 10),
                 bg=self._c_panel_bg, fg=self._c_panel_fg).pack(anchor="w")
        
        self.next_cue_label = tk.Label(next_frame, text="---",
                                       font=("Segoe UI", 16),
                                       bg=self._c_panel_bg, fg=self._c_fg)
        self.next_cue_label.pack(anchor="w", pady=(5, 0))
        
        # Timecode display
        tc_frame = tk.Frame(panel, bg=self._c_panel_bg, padx=20, pady=15)
        tc_frame.grid(row=2, column=0, sticky="ew", pady=(0, 10))
        
        tk.Label(tc_frame, text="TIMECODE", font=("Segoe UI", 10),
                 bg=self._c_panel_bg, fg=self._c_panel_fg).pack(anchor="w")
        
        self.timecode_label = tk.Label(tc_frame, text="--:--:--:--",
                                       font=("Consolas", 32, "bold"),
                                       bg=self._c_panel_bg, fg=self._c_highlight)
        self.timecode_label.pack(anchor="w", pady=(5, 0))
        
        # I/O Activity Monitor
        activity_frame = tk.Frame(panel, bg=self._c_panel_bg, padx=20, pady=15)
        activity_frame.grid(row=3, column=0, sticky="ew", pady=(0, 10))
        
        tk.Label(activity_frame, text="I/O ACTIVITY", font=("Segoe UI", 10),
                 bg=self._c_panel_bg, fg=self._c_panel_fg).pack(anchor="w")
        
        # Art-Net activity
        artnet_row = tk.Frame(activity_frame, bg=self._c_panel_bg)
        artnet_row.pack(fill="x", pady=(5, 2))
        tk.Label(artnet_row, text="Art-Net:", font=("Segoe UI", 9, "bold"),
                 bg=self._c_panel_bg, fg=self._c_panel_fg, width=8, anchor="w").pack(side="left")
        self.artnet_activity_label = tk.Label(artnet_row, text="--",
                                              font=("Consolas", 9),
                                              bg=self._c_panel_bg, fg=self._c_panel_fg)
        self.artnet_activity_label.pack(side="left", fill="x", expand=True)
        
        # OSC activity
        osc_row = tk.Frame(activity_frame, bg=self._c_panel_bg)
        osc_row.pack(fill="x", pady=2)
        tk.Label(osc_row, text="OSC:", font=("Segoe UI", 9, "bold"),
                 bg=self._c_panel_bg, fg=self._c_panel_fg, width=8, anchor="w").pack(side="left")
        self.osc_activity_label = tk.Label(osc_row, text="--",
                                           font=("Consolas", 9),
                                           bg=self._c_panel_bg, fg=self._c_panel_fg)
        self.osc_activity_label.pack(side="left", fill="x", expand=True)
        
        # MIDI activity
        midi_row = tk.Frame(activity_frame, bg=self._c_panel_bg)
        midi_row.pack(fill="x", pady=2)
        tk.Label(midi_row, text="MIDI:", font=("Segoe UI", 9, "bold"),
                 bg=self._c_panel_bg, fg=self._c_panel_fg, width=8, anchor="w").pack(side="left")
        self.midi_activity_label = tk.Label(midi_row, text="--",
                                            font=("Consolas", 9),
                                            bg=self._c_panel_bg, fg=self._c_panel_fg)
        self.midi_activity_label.pack(side="left", fill="x", expand=True)
        
        # Packet counter
        counter_row = tk.Frame(activity_frame, bg=self._c_panel_bg)
        counter_row.pack(fill="x", pady=(5, 0))
        tk.Label(counter_row, text="Packets:", font=("Segoe UI", 9, "bold"),
                 bg=self._c_panel_bg, fg=self._c_panel_fg, width=8, anchor="w").pack(side="left")
        self.packet_counter_label = tk.Label(counter_row, text="0",
                                             font=("Consolas", 9),
                                             bg=self._c_panel_bg, fg=self.theme.success)
        self.packet_counter_label.pack(side="left")
        
        # Trigger Listening Section
        trigger_frame = tk.Frame(panel, bg=self._c_panel_bg, padx=20, pady=15)
        trigger_frame.grid(row=4, column=0, sticky="ew", pady=(0, 10))
        
        trigger_header = tk.Frame(trigger_frame, bg=self._c_panel_bg)
        trigger_header.pack(fill="x")
        
        tk.Label(trigger_header, text="TRIGGER LISTENING", font=("Segoe UI", 10),
                 bg=self._c_panel_bg, fg=self._c_panel_fg).pack(side="left")
        
        self.arm_btn = tk.Button(trigger_header, text="ARM",
                                 command=self._toggle_trigger_listening,
                                 font=("Segoe UI", 9, "bold"),
                                 bg=self._c_button_bg, fg=self._c_button_fg,
                                 relief='flat', padx=10, cursor='hand2')
        self.arm_btn.pack(side="right")
        
        # Trigger status indicator
        self.trigger_status_label = tk.Label(trigger_frame, text="DISARMED",
                                             font=("Segoe UI", 10, "bold"),
                                             bg=self._c_panel_bg, fg=self.theme.warning)
        self.trigger_status_label.pack(anchor="w", pady=(5, 0))
        
        # Last trigger received
        trigger_last_row = tk.Frame(trigger_frame, bg=self._c_panel_bg)
        trigger_last_row.pack(fill="x", pady=(5, 0))
        tk.Label(trigger_last_row, text="Last:", font=("Segoe UI", 9),
                 bg=self._c_panel_bg, fg=self._c_panel_fg, width=5, anchor="w").pack(side="left")
        self.trigger_last_label = tk.Label(trigger_last_row, text="--",
                                           font=("Consolas", 9),
                                           bg=self._c_panel_bg, fg=self._c_panel_fg)
        self.trigger_last_label.pack(side="left", fill="x", expand=True)
        
        # I/O Status
        io_frame = tk.Frame(panel, bg=self._c_panel_bg, padx=20, pady=15)
        io_frame.grid(row=5, column=0, sticky="sew")
        
        tk.Label(io_frame, text="I/O STATUS", font=("Segoe UI", 10),
                 bg=self._c_panel_bg, fg=self._c_panel_fg).pack(anchor="w")
        
        self.io_status_label = tk.Label(io_frame, text="Art-Net: Ready | OSC: Ready | MIDI: Ready",
                                        font=("Segoe UI", 9),
                                        bg=self._c_panel_bg, fg=self._c_panel_fg)
        self.io_status_label.pack(anchor="w", pady=(5, 0))
        
        self.cue_info_panel = panel
    
    def _create_transport(self):
        """Create the transport bar - touchscreen-friendly tiles at the bottom."""
        # Outer container for status strip + transport buttons
        transport_container = tk.Frame(self.root, bg=self.theme.transport_bg)
        transport_container.grid(row=2, column=0, sticky="sew")
        
        # Redundancy status strip at top of transport bar (hidden by default)
        self.redundancy_strip = tk.Frame(transport_container, bg=self.theme.transport_bg, height=8)
        self.redundancy_strip.pack(fill="x", side="top")
        self.redundancy_strip.pack_propagate(False)  # Keep fixed height
        
        # Main transport frame for buttons
        transport = tk.Frame(transport_container, bg=self.theme.transport_bg)
        transport.pack(fill="both", expand=True)
        
        # Configure transport to expand buttons across full width
        transport.grid_columnconfigure(0, weight=2)  # Prev
        transport.grid_columnconfigure(1, weight=2)  # Stop
        transport.grid_columnconfigure(2, weight=2)  # Pause
        transport.grid_columnconfigure(3, weight=3)  # GO (wider)
        transport.grid_columnconfigure(4, weight=2)  # Next
        transport.grid_columnconfigure(5, weight=2)  # Panic
        transport.grid_columnconfigure(6, weight=1)  # Mute
        transport.grid_columnconfigure(7, weight=1)  # Master fader
        transport.grid_columnconfigure(8, weight=1)  # Sub fader
        
        # Common tile style - tall buttons for touch
        tile_height = 80
        
        # Previous (navigates markers and cues)
        self.prev_btn = tk.Button(transport, text="◀◀\nPREV", 
                                  bg="#606060", fg="#ffffff",
                                  font=("Segoe UI", 14, "bold"),
                                  relief='flat', cursor='hand2',
                                  activebackground="#707070", activeforeground="#ffffff")
        self.prev_btn.grid(row=0, column=0, sticky="nsew", padx=1, pady=1)
        self.prev_btn.configure(height=3)
        self.prev_btn.bind("<ButtonRelease-1>", lambda e: self._prev_cue())
        self.prev_btn.bind("<Button-3>", lambda e: self._prev_cue())
        
        # Stop (double-click resets to first cue)
        self.stop_btn = tk.Button(transport, text="⏹\nSTOP",
                                  command=self._on_stop_click,
                                  bg=self.theme.transport_stop, fg="#ffffff",
                                  font=("Segoe UI", 14, "bold"),
                                  relief='flat', cursor='hand2',
                                  activebackground="#b71c1c", activeforeground="#ffffff")
        self.stop_btn.grid(row=0, column=1, sticky="nsew", padx=1, pady=1)
        self.stop_btn.configure(height=3)
        self.stop_btn.bind("<Button-3>", lambda e: self._on_stop_click())
        self._last_stop_time = 0.0  # Track for double-stop detection
        
        # Pause
        self.pause_btn = tk.Button(transport, text="⏸\nPAUSE",
                                  command=self._toggle_pause,
                                  bg="#606060", fg="#ffffff",
                                  font=("Segoe UI", 14, "bold"),
                                  relief='flat', cursor='hand2',
                                  activebackground="#707070", activeforeground="#ffffff")
        self.pause_btn.grid(row=0, column=2, sticky="nsew", padx=1, pady=1)
        self.pause_btn.configure(height=3)
        
        # GO (big button - most prominent)
        self.go_btn = tk.Button(transport, text="▶  GO",
                                command=self._go,
                                bg=self.theme.transport_play, fg="#ffffff",
                                font=("Segoe UI", 24, "bold"),
                                relief='flat', cursor='hand2',
                                activebackground="#1b5e20", activeforeground="#ffffff")
        self.go_btn.grid(row=0, column=3, sticky="nsew", padx=1, pady=1)
        self.go_btn.configure(height=2)
        self.go_btn.bind("<Button-3>", lambda e: self._go())
        
        # Next (navigates markers and cues)
        self.next_btn = tk.Button(transport, text="▶▶\nNEXT",
                                  bg="#606060", fg="#ffffff",
                                  font=("Segoe UI", 14, "bold"),
                                  relief='flat', cursor='hand2',
                                  activebackground="#707070", activeforeground="#ffffff")
        self.next_btn.grid(row=0, column=4, sticky="nsew", padx=1, pady=1)
        self.next_btn.configure(height=3)
        self.next_btn.bind("<ButtonRelease-1>", lambda e: self._next_cue())
        self.next_btn.bind("<Button-3>", lambda e: self._next_cue())
        
        # Panic button - requires 2 second hold to trigger
        self.panic_btn = tk.Button(transport, text="⚠\nPANIC",
                                   bg=self.theme.error, fg="#ffffff",
                                   font=("Segoe UI", 14, "bold"),
                                   relief='flat', cursor='hand2',
                                   activebackground="#b71c1c", activeforeground="#ffffff")
        self.panic_btn.bind("<ButtonPress-1>", self._on_panic_press)
        self.panic_btn.bind("<ButtonRelease-1>", self._on_panic_release)
        self.panic_btn.bind("<Button-3>", self._show_panic_context_menu)
        self._panic_press_start_time = None
        self._panic_hold_job = None
        self.panic_btn.grid(row=0, column=5, sticky="nsew", padx=1, pady=1)
        self.panic_btn.configure(height=3)
        
        # Mute button - requires 2 second hold to toggle
        self.mute_btn = tk.Button(transport, text="🔊\nMUTE",
                                  bg="#505050", fg="#ffffff",
                                  font=("Segoe UI", 12, "bold"),
                                  relief='flat', cursor='hand2',
                                  activebackground="#606060", activeforeground="#ffffff")
        self.mute_btn.bind("<ButtonPress-1>", self._on_mute_press)
        self.mute_btn.bind("<ButtonRelease-1>", self._on_mute_release)
        self.mute_btn.bind("<Button-3>", self._show_mute_context_menu)
        self._mute_press_start_time = None
        self._mute_hold_job = None
        self.mute_btn.grid(row=0, column=6, sticky="nsew", padx=1, pady=1)
        self.mute_btn.configure(height=3)
        
        # Master fader frame
        self.fader_frame = tk.Frame(transport, bg=self.theme.transport_bg)
        self.fader_frame.grid(row=0, column=7, sticky="nsew", padx=5, pady=5)
        
        # Determine fader text color based on theme
        fader_fg = "#ffffff" if self.theme.bg.lower() in ('#1e1e1e', '#252526', '#2d2d2d') else "#000000"
        trough_color = "#333333" if self.theme.bg.lower() in ('#1e1e1e', '#252526', '#2d2d2d') else "#cccccc"
        
        self.fader_title_label = tk.Label(self.fader_frame, text="MASTER", font=("Segoe UI", 9, "bold"),
                 bg=self.theme.transport_bg, fg=fader_fg)
        self.fader_title_label.pack(side="top")
        
        # Restore master fader from settings if available
        master_fader_val = int(self.settings.get('master_fader_level', 100))
        self.intensity_var = tk.IntVar(value=master_fader_val)
        self.intensity_slider = tk.Scale(self.fader_frame, from_=100, to=0,
                                         variable=self.intensity_var,
                                         orient="vertical",
                                         command=self._on_intensity_change,
                                         bg=self.theme.transport_bg,
                                         fg=fader_fg,
                                         highlightthickness=0,
                                         troughcolor=trough_color,
                                         activebackground="#555555",
                                         length=60, width=20)
        self.intensity_slider.pack(side="top", fill="y", expand=True)
        
        self.intensity_label = tk.Label(self.fader_frame, text=f"{master_fader_val}%",
                                        font=("Segoe UI", 9),
                                        bg=self.theme.transport_bg, fg=fader_fg)
        self.intensity_label.pack(side="top")
        
        # Audio volume fader frame
        self.sub_fader_frame = tk.Frame(transport, bg=self.theme.transport_bg)
        self.sub_fader_frame.grid(row=0, column=8, sticky="nsew", padx=5, pady=5)
        
        self.sub_fader_title_label = tk.Label(self.sub_fader_frame, text="AUDIO", font=("Segoe UI", 9, "bold"),
                 bg=self.theme.transport_bg, fg=fader_fg)
        self.sub_fader_title_label.pack(side="top")
        
        # Restore audio fader from settings if available
        audio_fader_val = int(self.settings.get('audio_fader_level', 100))
        self.sub_intensity_var = tk.IntVar(value=audio_fader_val)
        self.sub_intensity_slider = tk.Scale(self.sub_fader_frame, from_=100, to=0,
                                         variable=self.sub_intensity_var,
                                         orient="vertical",
                                         command=self._on_sub_intensity_change,
                                         bg=self.theme.transport_bg,
                                         fg=fader_fg,
                                         highlightthickness=0,
                                         troughcolor=trough_color,
                                         activebackground="#555555",
                                         length=60, width=20)
        self.sub_intensity_slider.pack(side="top", fill="y", expand=True)
        
        self.sub_intensity_label = tk.Label(self.sub_fader_frame, text=f"{audio_fader_val}%",
                                        font=("Segoe UI", 9),
                                        bg=self.theme.transport_bg, fg=fader_fg)
        self.sub_intensity_label.pack(side="top")
        
        self.lock_indicator = tk.Label(transport, text="", bg=self.theme.transport_bg)  # Hidden
        
        self.transport_frame = transport
    
    def _create_status_bar(self):
        """Create the status bar."""
        status = tk.Frame(self.root, bg=self._c_panel_bg, pady=5)
        status.grid(row=1, column=0, sticky="ew")
        
        # Mode indicator - fixed width to prevent layout shifts
        self.mode_label = tk.Label(status, text="STANDALONE",
                                   font=("Segoe UI", 9, "bold"),
                                   width=20, anchor="w",
                                   bg=self._c_panel_bg, fg=self.theme.panel_fg)
        self.mode_label.pack(side="left", padx=10)
        
        # Redundancy connection indicator - fixed width to prevent layout shifts
        self.redundancy_indicator = tk.Label(status, text="",
                                              font=("Segoe UI", 9),
                                              width=28, anchor="w",
                                              bg=self._c_panel_bg, fg=self.theme.panel_fg)
        self.redundancy_indicator.pack(side="left", padx=(0, 10))
        
        # File sync status indicator
        self.sync_indicator = tk.Label(status, text="",
                                        font=("Segoe UI", 9),
                                        width=20, anchor="w",
                                        bg=self._c_panel_bg, fg=self.theme.panel_fg)
        self.sync_indicator.pack(side="left", padx=(0, 10))
        
        # Release to Primary button - only shown when backup is LIVE
        self.release_btn = tk.Button(status, text="Release to Primary",
                                      font=("Segoe UI", 9, "bold"),
                                      bg="#FF9800", fg="white",
                                      activebackground="#F57C00", activeforeground="white",
                                      command=self._do_release)
        # Don't pack yet - will be shown/hidden by _update_redundancy_status
        
        # Force Failover button - only shown when primary is active and backup is connected
        self.force_failover_btn = tk.Button(status, text="Force Failover",
                                             font=("Segoe UI", 9, "bold"),
                                             bg="#9C27B0", fg="white",
                                             activebackground="#7B1FA2", activeforeground="white")
        self.force_failover_btn.bind("<ButtonPress-1>", self._on_force_failover_press)
        self.force_failover_btn.bind("<ButtonRelease-1>", self._on_force_failover_release)
        self._force_failover_start_time = None
        self._force_failover_job = None
        # Don't pack yet - will be shown/hidden by _update_redundancy_status
        
        # Force Sync button - shown when primary is connected to backup
        self.force_sync_btn = tk.Button(status, text="Force Sync",
                                         font=("Segoe UI", 9, "bold"),
                                         bg="#2196F3", fg="white",
                                         activebackground="#1976D2", activeforeground="white",
                                         command=self._on_force_sync_click)
        # Don't pack yet - will be shown/hidden by _update_redundancy_status
        
        # File name
        self.file_label = tk.Label(status, text="No cuesheet loaded",
                                   font=("Segoe UI", 9),
                                   bg=self._c_panel_bg, fg=self._c_panel_fg)
        self.file_label.pack(side="left", padx=10)
        
        # Status message (for temporary notifications)
        self.status_msg_label = tk.Label(status, text="",
                                         font=("Segoe UI", 9, "italic"),
                                         bg=self._c_panel_bg, fg=self.theme.success)
        self.status_msg_label.pack(side="left", padx=10)
        
        # Remote QR code (small, right side - shown when remote is enabled)
        self._remote_qr_frame = tk.Frame(status, bg=self._c_panel_bg)
        self._remote_qr_label = tk.Label(self._remote_qr_frame, bg="#ffffff", padx=2, pady=2)
        self._remote_qr_label.pack(side="left")
        self._remote_qr_url_label = tk.Label(self._remote_qr_frame, text="",
                                              font=("Consolas", 8),
                                              bg=self._c_panel_bg, fg=self._c_panel_fg)
        self._remote_qr_url_label.pack(side="left", padx=(4, 0))
        self._remote_qr_photo = None
        # Don't pack yet - shown when remote is active

        # Version
        tk.Label(status, text=f"Timeline Player v{self.VERSION}",
                 font=("Segoe UI", 9),
                 bg=self._c_panel_bg, fg=self._c_panel_fg).pack(side="right", padx=10)
        
        self.status_bar = status
        self._status_clear_job = None
    
    def _show_status(self, message: str, duration: int = 3000):
        """Show a temporary status message."""
        # Cancel any pending clear job
        if self._status_clear_job:
            self.root.after_cancel(self._status_clear_job)
        
        self.status_msg_label.configure(text=message)
        
        # Schedule clear
        self._status_clear_job = self.root.after(duration, self._clear_status)
    
    def _clear_status(self):
        """Clear the status message."""
        self.status_msg_label.configure(text="")
        self._status_clear_job = None
    
    def _setup_bindings(self):
        """Set up keyboard bindings."""
        self.root.bind("<space>", lambda e: self._go())
        self.root.bind("<Escape>", lambda e: self._panic())
        self.root.bind("<Control-n>", lambda e: self._new_cuesheet())
        self.root.bind("<Control-o>", lambda e: self._open_cuesheet())
        self.root.bind("<Control-s>", lambda e: self._save_cuesheet())
        self.root.bind("<Control-Shift-S>", lambda e: self._save_cuesheet_as())
        self.root.bind("<Delete>", lambda e: self._delete_cue())
        self.root.bind("<Return>", lambda e: self._edit_cue())
        self.root.bind("<Up>", lambda e: self._select_prev_cue())
        self.root.bind("<Down>", lambda e: self._select_next_cue())
        self.root.bind("<a>", lambda e: self._toggle_trigger_listening())  # Arm/disarm triggers
        
        # Check for file changes when window gains focus
        self.root.bind("<FocusIn>", self._on_focus_in)
        
        # Start periodic file monitoring
        self._start_file_monitoring()
        
        self.root.protocol("WM_DELETE_WINDOW", self._on_close)
    
    def _configure_treeview_tags(self):
        """Configure treeview tags with theme-appropriate colors."""
        if not hasattr(self, 'cue_tree'):
            return
            
        # Determine if we're in dark mode
        is_dark = self.theme.bg.lower() in ('#1e1e1e', '#252526', '#2d2d2d')
        
        if is_dark:
            # Dark theme colors
            parent_bg = "#3d4f5f"
            played_bg = "#2d2d2d"
            played_fg = "#808080"
            fired_bg = "#2d2d2d"
            fired_fg = "#7f8c8d"
            upcoming_bg = "#2c3e50"
        else:
            # Light theme colors
            parent_bg = "#d0dce5"
            played_bg = "#e8e8e8"
            played_fg = "#888888"
            fired_bg = "#e0e0e0"
            fired_fg = "#999999"
            upcoming_bg = "#e3f2fd"
        
        # Parent cue tag - no foreground, let color tag control text color
        self.cue_tree.tag_configure("parent_cue", background=parent_bg, font=("Segoe UI", 10, "bold"))
        
        # Cue state tags - use contrasting text colors
        self.cue_tree.tag_configure("cue_played", background=played_bg, foreground=played_fg)
        self.cue_tree.tag_configure("cue_running", background="#ffc107", foreground="#000000")  # Amber/Yellow, black text
        self.cue_tree.tag_configure("cue_next", background="#2e7d32", foreground="#ffffff")     # Green, white text
        
        # Marker type tags (colors work in both themes)
        self.cue_tree.tag_configure("marker_osc", foreground="#3498db")      # Blue
        self.cue_tree.tag_configure("marker_midi", foreground="#2ecc71")     # Green  
        self.cue_tree.tag_configure("marker_tts", foreground="#e67e22")      # Orange
        self.cue_tree.tag_configure("marker_smpte", foreground="#9b59b6")    # Purple
        self.cue_tree.tag_configure("marker_light", foreground="#e91e63")    # Pink/Magenta for lighting
        self.cue_tree.tag_configure("marker_fired", foreground=fired_fg, background=fired_bg)
        self.cue_tree.tag_configure("marker_upcoming", background=upcoming_bg, foreground=self._c_fg)
        self.cue_tree.tag_configure("marker_next", background="#2e7d32", foreground="#ffffff")  # Green, white text
        self.cue_tree.tag_configure("marker_current", background="#0d47a1", foreground="#ffffff")  # Dark blue, white text
        self.cue_tree.tag_configure("marker_standby", background="#1565c0", foreground="#ffffff")  # Blue, white text
    
    def _apply_theme(self):
        """Apply current theme to all widgets."""
        apply_theme_to_tk(self.root, self.theme)
        
        # Update specific widgets
        self.main_frame.configure(bg=self._c_bg)
        self.cue_list_panel.configure(bg=self._c_panel_bg)
        self.cue_info_panel.configure(bg=self._c_bg)
        self.transport_frame.configure(bg=self.theme.transport_bg)
        self.status_bar.configure(bg=self._c_panel_bg)
        
        # Update treeview tags for new theme
        self._configure_treeview_tags()
        
        # Force ttk Treeview style update
        # NOTE: Do NOT set foreground here - let tag foreground colors work
        # NOTE: We disable selection highlighting so tag colors (running=amber, next=green) show through
        style = ttk.Style()
        style.configure("Treeview", 
                       background=self._c_panel_bg,
                       fieldbackground=self._c_panel_bg)
        style.configure("Treeview.Heading",
                       background=self._c_button_bg,
                       foreground=self._c_fg)
        # Don't override tag backgrounds with selection color - let cue state colors show
        style.map("Treeview",
                 background=[],
                 foreground=[])
        
        # Update Combobox styling for current theme
        self._configure_combobox_style()
        
        # Recursively update all child widgets in panels
        self._update_panel_widgets(self.cue_list_panel, panel_bg=True)
        self._update_panel_widgets(self.cue_info_panel, panel_bg=True)  # Info panel uses panel_bg for nested frames
        self._update_panel_widgets(self.status_bar, panel_bg=True)
        
        # Update master fader colors
        self._update_fader_theme()
    
    def _configure_combobox_style(self):
        """Configure Combobox styling for dark/light mode compatibility."""
        style = ttk.Style()
        
        is_dark = self.theme.bg.lower() in ('#1e1e1e', '#252526', '#2d2d2d')
        
        if is_dark:
            # Dark mode colors
            combo_bg = "#3c3c3c"
            combo_fg = "#ffffff"
            combo_field_bg = "#2d2d2d"
            combo_select_bg = "#0078d4"
            combo_select_fg = "#ffffff"
            arrow_color = "#ffffff"
        else:
            # Light mode colors
            combo_bg = "#ffffff"
            combo_fg = "#000000"
            combo_field_bg = "#ffffff"
            combo_select_bg = "#0078d4"
            combo_select_fg = "#ffffff"
            arrow_color = "#000000"
        
        # Configure the Combobox style
        style.configure("TCombobox",
                       background=combo_bg,
                       foreground=combo_fg,
                       fieldbackground=combo_field_bg,
                       selectbackground=combo_select_bg,
                       selectforeground=combo_select_fg,
                       arrowcolor=arrow_color)
        
        # Configure the dropdown listbox colors via style map
        style.map("TCombobox",
                 fieldbackground=[('readonly', combo_field_bg), ('disabled', combo_bg)],
                 foreground=[('readonly', combo_fg), ('disabled', '#808080')],
                 background=[('readonly', combo_bg), ('disabled', combo_bg)],
                 selectbackground=[('readonly', combo_select_bg)],
                 selectforeground=[('readonly', combo_select_fg)])
        
        # Also configure the dropdown list (requires option_add for the listbox)
        self.root.option_add('*TCombobox*Listbox.background', combo_field_bg)
        self.root.option_add('*TCombobox*Listbox.foreground', combo_fg)
        self.root.option_add('*TCombobox*Listbox.selectBackground', combo_select_bg)
        self.root.option_add('*TCombobox*Listbox.selectForeground', combo_select_fg)
    
    def _update_fader_theme(self):
        """Update master fader and audio fader colors based on current theme."""
        if not hasattr(self, 'fader_frame'):
            return
            
        is_dark = self.theme.bg.lower() in ('#1e1e1e', '#252526', '#2d2d2d')
        fader_fg = "#ffffff" if is_dark else "#000000"
        trough_color = "#333333" if is_dark else "#cccccc"
        
        # Master fader
        self.fader_frame.configure(bg=self.theme.transport_bg)
        self.fader_title_label.configure(bg=self.theme.transport_bg, fg=fader_fg)
        self.intensity_slider.configure(bg=self.theme.transport_bg, fg=fader_fg, troughcolor=trough_color)
        self.intensity_label.configure(bg=self.theme.transport_bg, fg=fader_fg)
        
        # Audio fader
        if hasattr(self, 'sub_fader_frame'):
            self.sub_fader_frame.configure(bg=self.theme.transport_bg)
            self.sub_fader_title_label.configure(bg=self.theme.transport_bg, fg=fader_fg)
            self.sub_intensity_slider.configure(bg=self.theme.transport_bg, fg=fader_fg, troughcolor=trough_color)
            self.sub_intensity_label.configure(bg=self.theme.transport_bg, fg=fader_fg)
        
    def _update_panel_widgets(self, parent, panel_bg=False):
        """Recursively update widget colors for theme change.
        
        Args:
            parent: Parent widget to update children of
            panel_bg: If True, use panel_bg/panel_fg. Otherwise use bg/fg.
        """
        bg_color = self._c_panel_bg if panel_bg else self._c_bg
        fg_color = self._c_panel_fg if panel_bg else self._c_fg
        
        for child in parent.winfo_children():
            widget_class = child.winfo_class()
            
            try:
                if widget_class in ('Frame', 'Labelframe'):
                    child.configure(bg=bg_color)
                    # Recursively process children
                    self._update_panel_widgets(child, panel_bg=panel_bg)
                elif widget_class == 'Label':
                    # Don't override labels with special colors (status indicators, etc.)
                    current_fg = str(child.cget('fg'))
                    # Preserve special colored labels (success, error, highlight, etc.)
                    special_colors = [
                        self.theme.success, self.theme.error, self.theme.warning,
                        self.theme.info, self.theme.highlight, self.theme.cue_standby,
                        self.theme.cue_armed, self.theme.cue_running, self.theme.cue_complete,
                        '#3498db', '#2ecc71', '#e74c3c', '#9b59b6', '#f39c12',  # marker colors
                    ]
                    if current_fg.lower() not in [c.lower() for c in special_colors]:
                        child.configure(bg=bg_color, fg=fg_color)
                    else:
                        child.configure(bg=bg_color)
                elif widget_class == 'Button':
                    # Don't override transport buttons with special colors
                    current_bg = str(child.cget('bg'))
                    transport_colors = ['#404040', '#505050', '#ff9800', 
                                       self.theme.transport_play, self.theme.transport_stop,
                                       self.theme.error]
                    if current_bg.lower() not in [c.lower() for c in transport_colors]:
                        child.configure(bg=self._c_button_bg, fg=self._c_button_fg)
                elif widget_class == 'Entry':
                    child.configure(bg=self._c_entry_bg, fg=self._c_entry_fg)
            except tk.TclError:
                # Some widgets may not support all options
                pass
    
    def _change_theme(self):
        """Change the color theme."""
        theme_name = self.theme_var.get()
        self.settings.set('theme', theme_name, auto_save=True)
        self.theme = get_theme(theme_name)
        self._setup_theme_colors()
        self._apply_theme()
    
    def _toggle_lock(self):
        """Toggle lock mode."""
        self.is_locked = self.lock_var.get()
        if self.is_locked:
            self.lock_indicator.configure(text="🔒")
        else:
            self.lock_indicator.configure(text="🔓")
    
    def _toggle_expand_cues(self):
        """Toggle the expand cues by default setting."""
        value = self.expand_cues_var.get()
        self.settings.set('expand_cues_by_default', value, auto_save=True)
        
        # Immediately expand or collapse all cues based on new setting
        if self.cuesheet:
            for i in range(len(self.cuesheet.cues)):
                cue_id = f"cue_{i}"
                if self.cue_tree.exists(cue_id):
                    if value:
                        # Expand and load markers if not already
                        self.cue_tree.item(cue_id, open=True)
                        if i not in self._expanded_cues:
                            self._expanded_cues.add(i)
                            self._load_cue_markers(i)
                    else:
                        # Collapse
                        self.cue_tree.item(cue_id, open=False)
            
            # Auto-size columns after change
            self._autosize_cue_columns()
    
    def _toggle_video_preview(self):
        """Toggle the video preview window visibility."""
        self._video_show_preview = self._video_preview_var.get()
        self.settings.set('video_show_preview', self._video_show_preview, auto_save=True)
        
        if self._video_show_preview:
            # Show preview window if video is loaded
            if self._video_player and self.video_file:
                self._show_video_preview()
        else:
            # Hide preview window
            if self._video_preview_window and self._video_preview_window.winfo_exists():
                self._video_preview_window.withdraw()
                self._video_preview_visible = False
    
    def _start_file_monitoring(self):
        """Start periodic file modification checking."""
        self._check_file_changes()
        self.root.after(self._file_check_interval, self._start_file_monitoring)
    
    def _on_focus_in(self, event):
        """Handle window focus - check for file changes."""
        # Only respond to root window focus, not child widgets
        if event.widget == self.root:
            self._check_file_changes()
    
    def _update_file_mtimes(self):
        """Update tracked modification times for all timeline files."""
        if not self.cuesheet:
            self._file_mtimes.clear()
            return
        
        for cue_dict in self.cuesheet.cues:
            cue = Cue.from_dict(cue_dict)
            if cue.timeline_path and os.path.exists(cue.timeline_path):
                # Track both timeline file and .meta file
                try:
                    self._file_mtimes[cue.timeline_path] = os.path.getmtime(cue.timeline_path)
                except OSError:
                    pass
                
                meta_path = cue.timeline_path + ".meta"
                if os.path.exists(meta_path):
                    try:
                        self._file_mtimes[meta_path] = os.path.getmtime(meta_path)
                    except OSError:
                        pass
    
    def _check_file_changes(self):
        """Check if any timeline files have changed and refresh if needed."""
        if not self.cuesheet:
            return
        
        changed_cues = set()
        
        for i, cue_dict in enumerate(self.cuesheet.cues):
            cue = Cue.from_dict(cue_dict)
            if not cue.timeline_path:
                continue
            
            # Check timeline file
            if os.path.exists(cue.timeline_path):
                try:
                    current_mtime = os.path.getmtime(cue.timeline_path)
                    stored_mtime = self._file_mtimes.get(cue.timeline_path)
                    if stored_mtime is not None and current_mtime > stored_mtime:
                        changed_cues.add(i)
                        self._file_mtimes[cue.timeline_path] = current_mtime
                    elif stored_mtime is None:
                        self._file_mtimes[cue.timeline_path] = current_mtime
                except OSError:
                    pass
            
            # Check .meta file (where markers are stored)
            meta_path = cue.timeline_path + ".meta"
            if os.path.exists(meta_path):
                try:
                    current_mtime = os.path.getmtime(meta_path)
                    stored_mtime = self._file_mtimes.get(meta_path)
                    if stored_mtime is not None and current_mtime > stored_mtime:
                        changed_cues.add(i)
                        self._file_mtimes[meta_path] = current_mtime
                    elif stored_mtime is None:
                        self._file_mtimes[meta_path] = current_mtime
                except OSError:
                    pass
        
        # Refresh changed cues
        if changed_cues:
            self._refresh_changed_cues(changed_cues)
    
    def _refresh_changed_cues(self, cue_indices: set):
        """Refresh markers for cues whose files have changed."""
        for cue_index in cue_indices:
            cue_id = f"cue_{cue_index}"
            
            # Clear marker cache for this cue
            if cue_index in self._cue_markers_cache:
                del self._cue_markers_cache[cue_index]
            
            # If cue was expanded, reload markers
            if cue_index in self._expanded_cues:
                # Remove old marker children
                for child in self.cue_tree.get_children(cue_id):
                    self.cue_tree.delete(child)
                
                # Reload markers
                self._expanded_cues.discard(cue_index)
                self._expanded_cues.add(cue_index)
                self._load_cue_markers(cue_index)
        
        # Auto-size columns after refresh
        self._autosize_cue_columns()
        
        # Show status message
        count = len(cue_indices)
        if count == 1:
            self._show_status("1 cue updated from external changes")
        else:
            self._show_status(f"{count} cues updated from external changes")
        
        # Trigger file sync to push changes to backup
        self._trigger_file_sync_if_needed()
    
    def _init_io(self):
        """Initialize I/O components."""
        # Art-Net
        target = self.settings.get('artnet_target', '255.255.255.255')
        interface = self.settings.get('network_interface', '0.0.0.0')
        self.artnet_sender = ArtNetSender(target=target, interface=interface)
        
        # OSC Client
        self.osc_client = OSCClient()
        
        # Audio Player
        if audio_available():
            device = self.settings.get('audio_device')
            self.audio_player = AudioPlayer(device_index=device)
        
        # Load timecode lanes from settings
        self.timecode_lanes = self.settings.get('timecode_lanes', [])
        self.timecode_master_lane = -1
        for i, lane in enumerate(self.timecode_lanes):
            if lane.get('is_master'):
                self.timecode_master_lane = i
                break
        
        # Load redundancy settings
        self._redundancy_enabled = self.settings.get('redundancy_enabled', False)
        self._redundancy_mode = self.settings.get('redundancy_mode', 'standalone')
        self._redundancy_partner_ip = self.settings.get('redundancy_partner_ip', '')
        self._redundancy_sync_port = self.settings.get('redundancy_sync_port', 9999)
        self._redundancy_partner_port = self.settings.get('redundancy_partner_port', 9999)
        self._redundancy_interface = self.settings.get('redundancy_interface', '0.0.0.0')
        self._redundancy_failover_timeout = self.settings.get('redundancy_failover_timeout', 1.0)
        self._redundancy_auto_takeover = self.settings.get('redundancy_auto_takeover', True)
        self._redundancy_auto_release = self.settings.get('redundancy_auto_release', True)
        self._sync_home_folder = self.settings.get('redundancy_home_folder', '')
        
        print(f"[Redundancy] Loaded: enabled={self._redundancy_enabled}, mode={self._redundancy_mode}")
        
        # Initialize redundancy if enabled
        if self._redundancy_enabled and self._redundancy_mode != 'standalone':
            print(f"[Redundancy] Auto-starting as {self._redundancy_mode}...")
            self._start_redundancy()
        else:
            # Standalone mode - ensure transport buttons are enabled
            self._update_transport_state()
        
        # Initialize web remote control if enabled
        if self._remote_control_enabled:
            print(f"[Remote] Auto-starting web remote on port {self._remote_control_port}...")
            self._start_web_remote()
        
        self._update_io_status()
    
    def _update_io_status(self):
        """Update I/O status display."""
        parts = []
        
        # Art-Net
        if self.artnet_sender:
            parts.append(f"Art-Net: {self.settings.get('artnet_target', '255.255.255.255')}")
        else:
            parts.append("Art-Net: Off")
        
        # OSC
        if osc_available():
            in_port = self.settings.get('osc_listen_port', 8000)
            out_ip = self.settings.get('osc_output_ip', '127.0.0.1')
            out_port = self.settings.get('osc_output_port', 8000)
            parts.append(f"OSC: In:{in_port} Out:{out_ip}:{out_port}")
        else:
            parts.append("OSC: N/A")
        
        # MIDI
        if midi_available():
            port = self.settings.get('midi_output_port', 'None')
            parts.append(f"MIDI: {port[:20] if port else 'None'}")
        else:
            parts.append("MIDI: N/A")
        
        # Timecode lanes
        if self.timecode_lanes:
            num_lanes = len(self.timecode_lanes)
            master_info = ""
            if self.timecode_master_lane >= 0 and self.timecode_master_lane < num_lanes:
                master_lane = self.timecode_lanes[self.timecode_master_lane]
                source = "LTC" if master_lane.get('source') == 'smpte' else "MTC"
                master_info = f" ({source})"
            parts.append(f"TC: {num_lanes} lane(s){master_info}")
        else:
            parts.append("TC: None")
        
        self.io_status_label.configure(text=" | ".join(parts))
    
    # ========== Trigger Listening ==========
    
    def _toggle_trigger_listening(self):
        """Toggle trigger listening on/off."""
        if self._triggers_armed:
            self._stop_trigger_listening()
        else:
            self._start_trigger_listening()
    
    def _start_trigger_listening(self):
        """Start listening for triggers (OSC, MIDI, Timecode)."""
        if self._triggers_armed:
            return
        
        success = True
        
        # Start OSC server
        if osc_available():
            listen_port = self.settings.get('osc_listen_port', 8000)
            listen_interface = self.settings.get('osc_interface', '0.0.0.0')
            self.osc_server = OSCServer(
                port=listen_port,
                interface=listen_interface,
                callback=self._on_osc_message
            )
            if not self.osc_server.start():
                print(f"Failed to start OSC server on {listen_interface}:{listen_port}")
                success = False
            else:
                print(f"OSC server listening on {listen_interface}:{listen_port}")
        
        # Start MIDI receiver
        if midi_available():
            midi_input_port = self.settings.get('midi_input_port')
            if midi_input_port:
                self.midi_receiver = MIDIReceiver(
                    port_name=midi_input_port,
                    on_note=self._on_midi_note,
                    on_cc=self._on_midi_cc,
                    on_program=self._on_midi_program
                )
                if not self.midi_receiver.start():
                    print(f"Failed to start MIDI receiver on {midi_input_port}")
                    success = False
        
        # Start timecode lane listeners
        for i in range(len(self.timecode_lanes)):
            self._start_timecode_lane_listener(i)
        
        self._triggers_armed = True
        self._update_trigger_status()
        
        print("Trigger listening started")
    
    def _stop_trigger_listening(self):
        """Stop listening for triggers."""
        if not self._triggers_armed:
            return
        
        # Stop OSC server
        if self.osc_server:
            self.osc_server.stop()
            self.osc_server = None
        
        # Stop MIDI receiver
        if self.midi_receiver:
            self.midi_receiver.stop()
            self.midi_receiver = None
        
        # Stop all timecode lane listeners
        self._stop_all_timecode_lane_listeners()
        
        self._triggers_armed = False
        self._update_trigger_status()
        
        print("Trigger listening stopped")
    
    def _update_trigger_status(self):
        """Update trigger status display."""
        if self._triggers_armed:
            self.arm_btn.configure(text="DISARM", bg=self.theme.error)
            self.trigger_status_label.configure(text="ARMED", fg=self.theme.success)
        else:
            self.arm_btn.configure(text="ARM", bg=self._c_button_bg)
            self.trigger_status_label.configure(text="DISARMED", fg=self.theme.warning)
    
    # ========== Timecode Lane Listeners ==========
    
    def _start_timecode_lane_listener(self, lane_idx: int):
        """Start the listener for a specific timecode lane."""
        if lane_idx >= len(self.timecode_lanes):
            return
        
        lane = self.timecode_lanes[lane_idx]
        source = lane.get('source', 'smpte')
        
        if source == 'smpte':
            self._start_smpte_lane_listener(lane_idx)
        elif source == 'mtc':
            self._start_mtc_lane_listener(lane_idx)
    
    def _stop_timecode_lane_listener(self, lane_idx: int):
        """Stop the listener for a specific timecode lane."""
        if lane_idx not in self.timecode_lane_listeners:
            return
        
        listener = self.timecode_lane_listeners[lane_idx]
        listener['running'] = False
        
        # Stop audio stream (SMPTE)
        stream = listener.get('stream')
        if stream:
            try:
                stream.stop()
                stream.close()
            except Exception as e:
                print(f"Error stopping audio stream: {e}")
        
        # Close MIDI port (MTC)
        mido_port = listener.get('mido_port')
        if mido_port:
            try:
                mido_port.close()
            except Exception as e:
                print(f"Error closing MIDI port: {e}")
        
        # Wait for thread
        thread = listener.get('thread')
        if thread and thread.is_alive():
            thread.join(timeout=1.0)
        
        del self.timecode_lane_listeners[lane_idx]
        print(f"Stopped timecode lane {lane_idx} listener")
    
    def _stop_all_timecode_lane_listeners(self):
        """Stop all timecode lane listeners."""
        lane_indices = list(self.timecode_lane_listeners.keys())
        for lane_idx in lane_indices:
            self._stop_timecode_lane_listener(lane_idx)
        self.timecode_lane_listeners.clear()
    
    def _start_smpte_lane_listener(self, lane_idx: int):
        """Start SMPTE/LTC listener for a lane."""
        if not HAS_SOUNDDEVICE or not HAS_LTC_DECODER:
            print(f"SMPTE not available (sounddevice={HAS_SOUNDDEVICE}, ltc={HAS_LTC_DECODER})")
            return
        
        lane = self.timecode_lanes[lane_idx]
        device_str = lane.get('device', 'Auto')
        fps = lane.get('frame_rate', 30)
        
        # Parse device index
        device_idx = None
        if device_str != 'Auto':
            try:
                device_idx = int(device_str.split(':')[0])
            except (ValueError, IndexError):
                pass
        
        # Create decoder
        sample_rate = 48000
        decoder = SmartLTCDecoder(
            sample_rate=sample_rate,
            fps=fps
        )
        
        # Create listener state
        self.timecode_lane_listeners[lane_idx] = {
            'running': True,
            'stream': None,
            'thread': None,
            'decoder': decoder,
            'source': 'smpte',
            'lane_idx': lane_idx
        }
        
        def audio_callback(indata, frames, time_info, status):
            try:
                if status:
                    print(f"SMPTE audio status: {status}")
                
                if not self.timecode_lane_listeners.get(lane_idx, {}).get('running'):
                    return
                
                # Process audio with decoder
                audio = indata[:, 0] if indata.ndim > 1 else indata
                tc = decoder.process(audio.flatten())
                
                if tc and tc.confidence > 0.3:
                    # Update timecode value
                    tc_seconds = tc.hh * 3600 + tc.mm * 60 + tc.ss + tc.ff / fps
                    tc_str = f"{tc.hh:02d}:{tc.mm:02d}:{tc.ss:02d}:{tc.ff:02d}"
                    
                    self.timecode_lane_values[lane_idx] = {
                        'timecode': tc_str,
                        'seconds': tc_seconds,
                        'confidence': tc.confidence
                    }
                    
                    # If this is master lane, update display and check triggers
                    if lane_idx == self.timecode_master_lane:
                        self.root.after(0, lambda: self._update_timecode_display(tc_str))
                        self._check_timecode_trigger(tc_seconds)
            except Exception:
                pass
        
        try:
            stream = sd.InputStream(
                device=device_idx,
                samplerate=sample_rate,
                channels=1,
                dtype='float32',
                blocksize=2048,
                callback=audio_callback
            )
            stream.start()
            
            self.timecode_lane_listeners[lane_idx]['stream'] = stream
            print(f"Started SMPTE listener for lane {lane_idx} (device={device_str}, fps={fps})")
            
        except Exception as e:
            print(f"Failed to start SMPTE stream: {e}")
            if lane_idx in self.timecode_lane_listeners:
                del self.timecode_lane_listeners[lane_idx]
    
    def _start_mtc_lane_listener(self, lane_idx: int):
        """Start MTC (MIDI Timecode) listener for a lane."""
        if not HAS_MIDO:
            print("MTC not available (mido not installed)")
            return
        
        lane = self.timecode_lanes[lane_idx]
        device_str = lane.get('device', 'Auto')
        fps = lane.get('frame_rate', 30)
        
        # Determine MIDI port
        port_name = None
        if device_str != 'Auto':
            port_name = device_str
        else:
            # Use first available input
            try:
                inputs = mido.get_input_names()
                if inputs:
                    port_name = inputs[0]
            except Exception:
                pass
        
        if not port_name:
            print(f"No MIDI input available for MTC lane {lane_idx}")
            return
        
        # Create listener state
        self.timecode_lane_listeners[lane_idx] = {
            'running': True,
            'mido_port': None,
            'thread': None,
            'source': 'mtc',
            'lane_idx': lane_idx,
            'mtc_quarter_frames': [0] * 8,
            'mtc_frame_count': 0
        }
        
        def mtc_listener_thread():
            """Thread to listen for MTC messages."""
            try:
                port = mido.open_input(port_name)
                self.timecode_lane_listeners[lane_idx]['mido_port'] = port
                
                print(f"Started MTC listener for lane {lane_idx} on {port_name}")
                
                while self.timecode_lane_listeners.get(lane_idx, {}).get('running'):
                    try:
                        msg = port.receive(block=True, timeout=0.1)
                        if msg is None:
                            continue
                        
                        # Process MTC Quarter Frame messages
                        if msg.type == 'quarter_frame':
                            self._process_mtc_quarter_frame(lane_idx, msg.frame_type, msg.frame_value)
                        
                        # Process Full Frame (SysEx)
                        elif msg.type == 'sysex' and len(msg.data) >= 8:
                            if msg.data[0:3] == (0x7F, 0x7F, 0x01):  # MTC Full Frame
                                self._process_mtc_full_frame(lane_idx, msg.data)
                    
                    except Exception as e:
                        if self.timecode_lane_listeners.get(lane_idx, {}).get('running'):
                            print(f"MTC receive error: {e}")
                
            except Exception as e:
                print(f"MTC listener error: {e}")
        
        # Start listener thread
        thread = threading.Thread(target=mtc_listener_thread, daemon=True)
        thread.start()
        self.timecode_lane_listeners[lane_idx]['thread'] = thread
    
    def _process_mtc_quarter_frame(self, lane_idx: int, frame_type: int, frame_value: int):
        """Process MTC quarter frame message."""
        if lane_idx not in self.timecode_lane_listeners:
            return
        
        listener = self.timecode_lane_listeners[lane_idx]
        listener['mtc_quarter_frames'][frame_type] = frame_value
        listener['mtc_frame_count'] += 1
        
        # Complete timecode every 8 quarter frames
        if listener['mtc_frame_count'] >= 8:
            listener['mtc_frame_count'] = 0
            
            qf = listener['mtc_quarter_frames']
            frames = (qf[1] << 4) | qf[0]
            seconds = (qf[3] << 4) | qf[2]
            minutes = (qf[5] << 4) | qf[4]
            hours = ((qf[7] & 0x01) << 4) | qf[6]
            fps_type = (qf[7] >> 1) & 0x03
            
            # Determine FPS from type
            fps_map = {0: 24, 1: 25, 2: 29.97, 3: 30}
            fps = fps_map.get(fps_type, 30)
            
            tc_str = f"{hours:02d}:{minutes:02d}:{seconds:02d}:{frames:02d}"
            tc_seconds = hours * 3600 + minutes * 60 + seconds + frames / fps
            
            self.timecode_lane_values[lane_idx] = {
                'timecode': tc_str,
                'seconds': tc_seconds,
                'confidence': 1.0
            }
            
            # If this is master lane, update display and check triggers
            if lane_idx == self.timecode_master_lane:
                self.root.after(0, lambda: self._update_timecode_display(tc_str))
                self._check_timecode_trigger(tc_seconds)
    
    def _process_mtc_full_frame(self, lane_idx: int, data: tuple):
        """Process MTC full frame SysEx message."""
        if len(data) < 8:
            return
        
        # Parse full frame: F0 7F 7F 01 01 hh mm ss ff F7
        hours = data[4] & 0x1F
        minutes = data[5]
        seconds = data[6]
        frames = data[7]
        fps_type = (data[4] >> 5) & 0x03
        
        fps_map = {0: 24, 1: 25, 2: 29.97, 3: 30}
        fps = fps_map.get(fps_type, 30)
        
        tc_str = f"{hours:02d}:{minutes:02d}:{seconds:02d}:{frames:02d}"
        tc_seconds = hours * 3600 + minutes * 60 + seconds + frames / fps
        
        self.timecode_lane_values[lane_idx] = {
            'timecode': tc_str,
            'seconds': tc_seconds,
            'confidence': 1.0
        }
        
        # If this is master lane, update display and check triggers
        if lane_idx == self.timecode_master_lane:
            self.root.after(0, lambda: self._update_timecode_display(tc_str))
            self._check_timecode_trigger(tc_seconds)
    
    def _update_timecode_display(self, tc_str: str):
        """Update the timecode display in the UI."""
        if hasattr(self, 'timecode_label'):
            self.timecode_label.configure(text=tc_str)
    
    def _on_osc_message(self, address: str, *args):
        """Handle incoming OSC message."""
        msg_str = f"OSC: {address} {list(args)}"
        self._last_trigger_received = msg_str
        self.root.after(0, lambda: self._update_trigger_display(msg_str))
        
        # Check global OSC commands first (always work regardless of ARM state)
        if self._handle_global_osc_command(address, args):
            return
        
        # Check if this matches any cue trigger (requires ARM)
        if self._triggers_armed:
            self._check_osc_trigger(address, args)
    
    def _handle_global_osc_command(self, address: str, args) -> bool:
        """
        Handle global OSC commands that always work regardless of ARM state.
        Returns True if the command was handled.
        """
        # Normalize address to lowercase for matching
        addr = address.lower()
        
        # Transport controls
        if addr in ('/player/go', '/timeline/play'):
            print(f"OSC: GO command received")
            self.root.after(0, self._go)
            return True
        
        if addr in ('/player/stop', '/timeline/stop'):
            print(f"OSC: STOP command received")
            self.root.after(0, self._stop)
            return True
        
        if addr in ('/player/pause', '/timeline/pause'):
            print(f"OSC: PAUSE command received")
            self.root.after(0, self._pause_playback)
            return True
        
        if addr == '/player/resume':
            print(f"OSC: RESUME command received")
            self.root.after(0, self._resume_playback)
            return True
        
        if addr == '/player/next':
            print(f"OSC: SELECT NEXT command received")
            self.root.after(0, self._select_next_cue)
            return True
        
        if addr == '/player/previous':
            print(f"OSC: SELECT PREVIOUS command received")
            self.root.after(0, self._select_prev_cue)
            return True
        
        if addr == '/player/stopall':
            print(f"OSC: STOP ALL command received")
            self.root.after(0, self._stop_all)
            return True
        
        # Cue control with arguments
        if addr == '/player/cue/fire':
            if args:
                cue_num = str(args[0])
                print(f"OSC: FIRE CUE {cue_num} command received")
                self.root.after(0, lambda: self._fire_cue_by_number(cue_num))
                return True
        
        if addr == '/player/cue/select':
            if args:
                cue_num = str(args[0])
                print(f"OSC: SELECT CUE {cue_num} command received")
                self.root.after(0, lambda: self._select_cue_by_number(cue_num))
                return True
        
        # Trigger arm/disarm
        if addr == '/player/arm':
            if args and args[0] == 0:
                print(f"OSC: DISARM command received")
                self.root.after(0, self._stop_trigger_listening)
            else:
                print(f"OSC: ARM command received")
                self.root.after(0, self._start_trigger_listening)
            return True
        
        if addr == '/player/disarm':
            print(f"OSC: DISARM command received")
            self.root.after(0, self._stop_trigger_listening)
            return True
        
        # Audio mute control
        if addr == '/player/mute':
            if args and args[0] == 0:
                print(f"OSC: UNMUTE command received")
                self.root.after(0, lambda: self._set_muted(False))
            else:
                print(f"OSC: MUTE command received")
                self.root.after(0, lambda: self._set_muted(True))
            return True
        
        if addr == '/player/unmute':
            print(f"OSC: UNMUTE command received")
            self.root.after(0, lambda: self._set_muted(False))
            return True
        
        return False
    
    def _on_midi_note(self, note: int, velocity: int, channel: int):
        """Handle incoming MIDI note."""
        msg_str = f"MIDI Note: ch{channel+1} n{note} v{velocity}"
        self._last_trigger_received = msg_str
        self.root.after(0, lambda: self._update_trigger_display(msg_str))
        
        # Only trigger on note-on (velocity > 0)
        if velocity > 0:
            self._check_midi_note_trigger(note, velocity, channel)
    
    def _on_midi_cc(self, control: int, value: int, channel: int):
        """Handle incoming MIDI CC."""
        msg_str = f"MIDI CC: ch{channel+1} cc{control}={value}"
        self._last_trigger_received = msg_str
        self.root.after(0, lambda: self._update_trigger_display(msg_str))
        
        self._check_midi_cc_trigger(control, value, channel)
    
    def _on_midi_program(self, program: int, channel: int):
        """Handle incoming MIDI program change."""
        msg_str = f"MIDI Prog: ch{channel+1} p{program}"
        self._last_trigger_received = msg_str
        self.root.after(0, lambda: self._update_trigger_display(msg_str))
        
        self._check_midi_program_trigger(program, channel)
    
    def _update_trigger_display(self, msg: str):
        """Update trigger display in UI (called from main thread)."""
        if hasattr(self, 'trigger_last_label'):
            self.trigger_last_label.configure(text=msg[:60])
    
    def _check_osc_trigger(self, address: str, args):
        """Check if OSC message matches any cue trigger."""
        if not self.cuesheet:
            return
        
        for cue_data in self.cuesheet.cues:
            cue = Cue.from_dict(cue_data)
            for trigger in cue.get_triggers():
                if not trigger.enabled:
                    continue
                if trigger.type != "osc":
                    continue
                if trigger.osc_address and trigger.osc_address == address:
                    # Optional: check arguments match
                    if trigger.osc_args is None or trigger.osc_args == list(args):
                        print(f"OSC trigger matched: {cue.number} {cue.name}")
                        self.root.after(0, lambda c=cue.number: self._fire_cue_by_number(c))
                        return
    
    def _check_midi_note_trigger(self, note: int, velocity: int, channel: int):
        """Check if MIDI note matches any cue trigger."""
        if not self.cuesheet:
            return
        
        for cue_data in self.cuesheet.cues:
            cue = Cue.from_dict(cue_data)
            for trigger in cue.get_triggers():
                if not trigger.enabled:
                    continue
                if trigger.type != "midi_note":
                    continue
                if trigger.midi_note == note and trigger.midi_channel == channel:
                    if velocity >= trigger.midi_velocity_threshold:
                        print(f"MIDI note trigger matched: {cue.number} {cue.name}")
                        self.root.after(0, lambda c=cue.number: self._fire_cue_by_number(c))
                        return
    
    def _check_midi_cc_trigger(self, control: int, value: int, channel: int):
        """Check if MIDI CC matches any cue trigger."""
        if not self.cuesheet:
            return
        
        for cue_data in self.cuesheet.cues:
            cue = Cue.from_dict(cue_data)
            for trigger in cue.get_triggers():
                if not trigger.enabled:
                    continue
                if trigger.type != "midi_cc":
                    continue
                if trigger.midi_cc == control and trigger.midi_channel == channel:
                    # Check if value matches (None = any value)
                    if trigger.midi_cc_value is None or trigger.midi_cc_value == value:
                        print(f"MIDI CC trigger matched: {cue.number} {cue.name}")
                        self.root.after(0, lambda c=cue.number: self._fire_cue_by_number(c))
                        return
    
    def _check_midi_program_trigger(self, program: int, channel: int):
        """Check if MIDI program change matches any cue trigger."""
        if not self.cuesheet:
            return
        
        for cue_data in self.cuesheet.cues:
            cue = Cue.from_dict(cue_data)
            for trigger in cue.get_triggers():
                if not trigger.enabled:
                    continue
                if trigger.type != "midi_program":
                    continue
                if trigger.midi_program == program and trigger.midi_channel == channel:
                    print(f"MIDI program trigger matched: {cue.number} {cue.name}")
                    self.root.after(0, lambda c=cue.number: self._fire_cue_by_number(c))
                    return
    
    def _check_timecode_trigger(self, tc_seconds: float):
        """
        Check if current timecode matches any cue trigger.
        
        Args:
            tc_seconds: Current timecode position in seconds
        """
        if not self.cuesheet or not self._triggers_armed:
            return
        
        for cue_data in self.cuesheet.cues:
            cue = Cue.from_dict(cue_data)
            for trigger in cue.get_triggers():
                if not trigger.enabled:
                    continue
                if trigger.type != "timecode":
                    continue
                if not trigger.timecode:
                    continue
                
                # Parse timecode string to seconds
                try:
                    tc = Timecode.from_string(trigger.timecode)
                    if tc:
                        trigger_seconds = tc.to_seconds()
                        tolerance = trigger.timecode_tolerance or 0.5
                        
                        if abs(tc_seconds - trigger_seconds) <= tolerance:
                            print(f"Timecode trigger matched: {cue.number} {cue.name} at {trigger.timecode}")
                            self.root.after(0, lambda c=cue.number: self._fire_cue_by_number(c))
                            return
                except Exception as e:
                    print(f"Error parsing timecode trigger: {e}")
    
    def _fire_cue_by_number(self, cue_number: str):
        """Fire a specific cue by number."""
        if not self.cuesheet:
            return
        
        # Find the cue index
        for i, cue_data in enumerate(self.cuesheet.cues):
            cue = Cue.from_dict(cue_data)
            if cue.number == cue_number:
                # Select and fire the cue using Treeview methods
                item_id = f"cue_{i}"
                self.cue_tree.selection_set(item_id)
                self.cue_tree.see(item_id)
                self._standby_item = item_id
                print(f"Firing cue {cue_number} (index {i})")
                self._play_cue(i)
                return
        
        print(f"Cue {cue_number} not found")
    
    # ========== Recent Files ==========
    
    def _get_recent_files(self) -> list:
        """Get the list of recent files."""
        return self.settings.get('recent_files', [])
    
    def _add_to_recent_files(self, file_path: str):
        """Add a file to the recent files list."""
        recent = self._get_recent_files()
        
        # Normalize path
        file_path = os.path.normpath(file_path)
        
        # Remove if already in list (will re-add at top)
        recent = [f for f in recent if os.path.normpath(f) != file_path]
        
        # Add to beginning
        recent.insert(0, file_path)
        
        # Keep only last 10 files
        recent = recent[:10]
        
        # Save
        self.settings.set('recent_files', recent, auto_save=True)
        
        # Update menu
        self._update_recent_files_menu()
    
    def _update_recent_files_menu(self):
        """Update the recent files submenu."""
        if not hasattr(self, '_recent_files_menu'):
            return
        
        # Clear existing items
        self._recent_files_menu.delete(0, 'end')
        
        recent = self._get_recent_files()
        
        if not recent:
            self._recent_files_menu.add_command(label="(No recent files)", state='disabled')
            return
        
        # Add recent files
        for i, file_path in enumerate(recent):
            if os.path.exists(file_path):
                # Show abbreviated path with number
                display_name = f"{i+1}. {os.path.basename(file_path)}"
                # Use default argument to capture file_path in closure
                self._recent_files_menu.add_command(
                    label=display_name,
                    command=lambda fp=file_path: self._open_recent_file(fp)
                )
        
        # Add separator and clear option if there are files
        if recent:
            self._recent_files_menu.add_separator()
            self._recent_files_menu.add_command(label="Clear Recent Files", command=self._clear_recent_files)
    
    def _open_recent_file(self, file_path: str):
        """Open a file from the recent files list."""
        if not self._require_license("open files"):
            return
        if self.is_locked:
            return
        
        if not os.path.exists(file_path):
            messagebox.showerror("Error", f"File not found:\n{file_path}")
            # Remove from recent files
            recent = self._get_recent_files()
            recent = [f for f in recent if f != file_path]
            self.settings.set('recent_files', recent, auto_save=True)
            self._update_recent_files_menu()
            return
        
        if self.cuesheet and self._has_unsaved_changes():
            if not messagebox.askyesno("Open Recent", "Discard unsaved changes?"):
                return
        
        self._load_cuesheet_file(file_path)
    
    def _clear_recent_files(self):
        """Clear the recent files list."""
        self.settings.set('recent_files', [], auto_save=True)
        self._update_recent_files_menu()
    
    def _load_last_cuesheet(self):
        """Load the last opened cuesheet."""
        last_file = self.settings.get('last_cuesheet')
        if last_file and os.path.exists(last_file):
            self._load_cuesheet_file(last_file)
    
    # ========== Cuesheet Operations ==========
    
    def _new_cuesheet(self):
        """Create a new cuesheet."""
        if not self._require_license("create new cuesheets"):
            return
        if self.is_locked:
            return
        
        if self.cuesheet and self._has_unsaved_changes():
            if not messagebox.askyesno("New Cuesheet", "Discard unsaved changes?"):
                return
        
        self.cuesheet = Cuesheet(name="Untitled")
        # Initialize cuesheet intensity_master from saved fader value
        master_fader_val = self.settings.get('master_fader_level', 100)
        self.cuesheet.intensity_master = master_fader_val / 100.0
        self._played_cues.clear()  # Reset played state
        self._next_cue_index = 0
        self.current_cue_index = -1
        self._refresh_cue_list()
        self.file_label.configure(text="Untitled (unsaved)")
    
    def _open_cuesheet(self):
        """Open a cuesheet file."""
        if not self._require_license("open files"):
            return
        if self.is_locked:
            return
        
        file_path = filedialog.askopenfilename(
            title="Open Cuesheet",
            filetypes=[("Cuesheet files", "*.cuesheet"), ("All files", "*.*")]
        )
        
        if file_path:
            self._load_cuesheet_file(file_path)
    
    def _load_cuesheet_file(self, file_path: str):
        """Load a cuesheet from file."""
        self._log("INFO", f"Opening cuesheet: {os.path.basename(file_path)}")
        sheet = Cuesheet.load(file_path)
        if sheet:
            self.cuesheet = sheet
            # Initialize cuesheet intensity_master from saved fader value
            master_fader_val = self.settings.get('master_fader_level', 100)
            self.cuesheet.intensity_master = master_fader_val / 100.0
            self._played_cues.clear()  # Reset played state for new cuesheet
            self._next_cue_index = 0
            self.current_cue_index = -1
            self.settings.set('last_cuesheet', file_path, auto_save=True)
            self._add_to_recent_files(file_path)
            
            # Rebase timeline paths to home folder if set
            # This ensures backup systems find timeline files in their local sync folder
            self._rebase_timeline_paths_to_home_folder()
            
            self._refresh_cue_list()
            self.file_label.configure(text=os.path.basename(file_path))
            
            # Trigger file sync if primary and backup is connected
            self._trigger_file_sync_if_needed()
        else:
            messagebox.showerror("Error", f"Failed to load cuesheet:\n{file_path}")
    
    def _rebase_timeline_paths_to_home_folder(self):
        """Rebase all timeline paths in the cuesheet to use the home folder.
        
        When a cuesheet is synced to a backup system, the timeline paths stored
        in the cuesheet may point to the primary's file system. This method
        updates all paths to use the local home folder instead, so the backup
        can find the timeline files in its local sync copy.
        """
        if not self.cuesheet or not self._sync_home_folder:
            return
        
        if not os.path.isdir(self._sync_home_folder):
            return
        
        rebased_count = 0
        for cue in self.cuesheet.cues:
            # Cues may be Cue objects or dicts - handle both
            timeline_path = cue.timeline_path if hasattr(cue, 'timeline_path') else cue.get('timeline_path')
            audio_path = cue.audio_path if hasattr(cue, 'audio_path') else cue.get('audio_path')
            
            if timeline_path:
                # Get just the filename
                timeline_filename = os.path.basename(timeline_path)
                
                # Build new path in home folder
                new_path = os.path.join(self._sync_home_folder, timeline_filename)
                
                # Only update if the file exists in home folder
                if os.path.exists(new_path) and timeline_path != new_path:
                    print(f"[FileSync] Rebasing timeline path: {timeline_path} -> {new_path}")
                    if hasattr(cue, 'timeline_path'):
                        cue.timeline_path = new_path
                    else:
                        cue['timeline_path'] = new_path
                    rebased_count += 1
                elif not os.path.exists(new_path) and not os.path.exists(timeline_path):
                    # File doesn't exist at either location - try home folder anyway
                    print(f"[FileSync] Timeline not found, trying home folder: {new_path}")
                    if hasattr(cue, 'timeline_path'):
                        cue.timeline_path = new_path
                    else:
                        cue['timeline_path'] = new_path
                    rebased_count += 1
            
            # Also rebase audio paths if present
            if audio_path:
                audio_filename = os.path.basename(audio_path)
                new_audio_path = os.path.join(self._sync_home_folder, audio_filename)
                
                if os.path.exists(new_audio_path) and audio_path != new_audio_path:
                    print(f"[FileSync] Rebasing audio path: {audio_path} -> {new_audio_path}")
                    if hasattr(cue, 'audio_path'):
                        cue.audio_path = new_audio_path
                    else:
                        cue['audio_path'] = new_audio_path
                    rebased_count += 1
        
        if rebased_count > 0:
            print(f"[FileSync] Rebased {rebased_count} file path(s) to home folder: {self._sync_home_folder}")
    
    def _save_cuesheet(self):
        """Save current cuesheet."""
        if not self._require_license("save files"):
            return
        if not self.cuesheet:
            return
        
        if self.cuesheet.file_path:
            if self.cuesheet.save():
                self._dirty = False
                name = os.path.basename(self.cuesheet.file_path)
                self.file_label.configure(text=name)
                self._update_player_title()
                
                # Trigger file sync to push changes to backup
                self._trigger_file_sync_if_needed()
        else:
            self._save_cuesheet_as()
    
    def _save_cuesheet_as(self):
        """Save cuesheet with new name."""
        if not self._require_license("save files"):
            return
        if not self.cuesheet:
            self.cuesheet = Cuesheet(name="Untitled")
            # Initialize cuesheet intensity_master from saved fader value
            master_fader_val = self.settings.get('master_fader_level', 100)
            self.cuesheet.intensity_master = master_fader_val / 100.0
        
        file_path = filedialog.asksaveasfilename(
            title="Save Cuesheet",
            defaultextension=".cuesheet",
            filetypes=[("Cuesheet files", "*.cuesheet"), ("All files", "*.*")]
        )
        
        if file_path:
            if self.cuesheet.save(file_path):
                self._dirty = False
                self.settings.set('last_cuesheet', file_path, auto_save=True)
                name = os.path.basename(file_path)
                self.file_label.configure(text=name)
                self._update_player_title()
                
                # Trigger file sync to push changes to backup
                self._trigger_file_sync_if_needed()
    
    def _trigger_file_sync_if_needed(self):
        """Trigger a file sync check if we're primary with a connected backup."""
        if not self._redundancy_enabled:
            return
        if self._redundancy_mode != 'primary':
            return
        if not self._redundancy_partner_connected:
            return
        if not self._sync_home_folder:
            return
        
        # Don't re-trigger if already syncing
        if self._sync_state in ('checking', 'syncing'):
            return
        
        print("[FileSync] File change detected, triggering sync check...")
        self._sync_state = "idle"  # Reset for fresh check
        self.root.after(100, self._start_file_sync_check)
    
    def _has_unsaved_changes(self) -> bool:
        """Check if there are unsaved changes."""
        if not self.cuesheet:
            return False
        # New unsaved file or modified existing file
        return self.cuesheet.file_path is None or self._dirty
    
    def _mark_dirty(self):
        """Mark the cuesheet as having unsaved changes."""
        self._dirty = True
        # Update window title to show unsaved state
        self._update_player_title()
    
    def _refresh_cue_list(self):
        """Refresh the cue list display."""
        # Clear existing
        for item in self.cue_tree.get_children():
            self.cue_tree.delete(item)
        
        # Clear caches
        self._expanded_cues.clear()
        self._cue_markers_cache.clear()
        
        if not self.cuesheet:
            return
        
        print(f"[Player] Refreshing cue list: {len(self.cuesheet.cues)} cues total")
        
        # Add cues as parent rows
        for i, cue_dict in enumerate(self.cuesheet.cues):
            cue = Cue.from_dict(cue_dict)
            
            # Determine cue type and content display
            audio_path = getattr(cue, 'audio_path', None)
            if cue.timeline_path:
                cue_type = "Timeline"
                content_name = os.path.basename(cue.timeline_path)
            elif audio_path:
                cue_type = "Audio"
                content_name = os.path.basename(audio_path)
            else:
                cue_type = "---"
                content_name = "---"
            
            # State
            state = cue.state.upper() if cue.state else "STANDBY"
            
            # Check if cue has triggers
            has_triggers = len(cue.triggers) > 0 if cue.triggers else False
            trigger_icon = "⚡ " if has_triggers else ""
            
            # Create a unique tag for this cue with its color and parent styling
            cue_color_tag = f"cue_{i}_color"
            cue_fg_color = cue.color if cue.color else "#000000"
            
            # Determine background based on theme
            is_dark = self.theme.bg.lower() in ('#1e1e1e', '#252526', '#2d2d2d')
            parent_bg = "#3d4f5f" if is_dark else "#d0dce5"
            
            # Configure the combined tag with both background and foreground
            self.cue_tree.tag_configure(cue_color_tag, background=parent_bg, foreground=cue_fg_color, 
                                        font=("Segoe UI", 10, "bold"))
            
            # Insert cue as parent with expandable tree structure
            cue_id = f"cue_{i}"
            self.cue_tree.insert("", "end", iid=cue_id, text=f"{trigger_icon}{cue.number}", values=(
                state,  # State column
                "",  # Time column empty for cues
                cue.name or "(unnamed)",  # Name column
                cue_type,
                content_name  # Content shows timeline/audio file
            ), tags=(cue_color_tag,), open=False)
            
            # Add placeholder child so expand arrow shows (will be replaced on expand)
            # Only for timeline cues (audio cues have no markers)
            if cue.timeline_path:
                self.cue_tree.insert(cue_id, "end", iid=f"placeholder_{i}", 
                                     text="", values=("", "", "", "", "Loading markers..."))
        
        # Expand all cues if setting is enabled
        if self.settings.get('expand_cues_by_default', False):
            for i in range(len(self.cuesheet.cues)):
                cue_id = f"cue_{i}"
                if self.cue_tree.exists(cue_id):
                    self.cue_tree.item(cue_id, open=True)
                    # Trigger marker loading
                    if i not in self._expanded_cues:
                        self._expanded_cues.add(i)
                        self._load_cue_markers(i)
        
        # Auto-size columns based on content
        self._autosize_cue_columns()
        
        # Update file modification times for monitoring
        self._update_file_mtimes()
        
        # Select first cue if any
        if self.cuesheet.cues:
            self.cue_tree.selection_set("cue_0")
            self._on_cue_select(None)
        
        # Update next cue indicator
        self._update_next_cue_indicator()
    
    def _autosize_cue_columns(self):
        """Auto-size treeview columns based on content."""
        # Get font for measuring
        try:
            style = ttk.Style()
            font_name = style.lookup("Treeview", "font")
            if font_name:
                from tkinter import font as tkfont
                tree_font = tkfont.nametofont(font_name)
            else:
                from tkinter import font as tkfont
                tree_font = tkfont.nametofont("TkDefaultFont")
        except Exception:
            from tkinter import font as tkfont
            tree_font = tkfont.nametofont("TkDefaultFont")
        
        # Column definitions: (column_id, header_text, min_width, stretch)
        columns_config = [
            ("#0", "#", 50, False),
            ("state", "State", 60, False),
            ("time", "Time", 120, False),
            ("name", "Name", 80, False),
            ("type", "Type", 50, False),
            ("content", "Content", 100, True),
        ]
        
        for col_id, header, min_width, stretch in columns_config:
            # Start with header width
            max_width = tree_font.measure(header) + 20  # padding
            
            # Check all items
            for item in self.cue_tree.get_children():
                if col_id == "#0":
                    text = self.cue_tree.item(item, "text")
                else:
                    values = self.cue_tree.item(item, "values")
                    col_index = ["state", "time", "name", "type", "content"].index(col_id) if col_id != "#0" else -1
                    text = values[col_index] if col_index >= 0 and col_index < len(values) else ""
                
                text_width = tree_font.measure(str(text)) + 20
                max_width = max(max_width, text_width)
                
                # Also check children (markers)
                for child in self.cue_tree.get_children(item):
                    if col_id == "#0":
                        child_text = self.cue_tree.item(child, "text")
                    else:
                        child_values = self.cue_tree.item(child, "values")
                        child_text = child_values[col_index] if col_index >= 0 and col_index < len(child_values) else ""
                    
                    child_width = tree_font.measure(str(child_text)) + 30  # extra indent for children
                    max_width = max(max_width, child_width)
            
            # Apply constraints
            final_width = max(min_width, min(max_width, 400))  # cap at 400px
            self.cue_tree.column(col_id, width=final_width, minwidth=min_width, stretch=stretch)

    def _on_cue_expand(self, event):
        """Handle cue expansion - load markers from timeline."""
        item = self.cue_tree.focus()
        if not item or not item.startswith("cue_"):
            return
        
        cue_index = int(item.split("_")[1])
        
        # Already loaded?
        if cue_index in self._expanded_cues:
            return
        
        self._expanded_cues.add(cue_index)
        self._load_cue_markers(cue_index)
    
    def _load_cue_markers(self, cue_index: int):
        """Load markers from a cue's timeline and add to tree."""
        if not self.cuesheet or cue_index >= len(self.cuesheet.cues):
            return
        
        cue = Cue.from_dict(self.cuesheet.cues[cue_index])
        cue_id = f"cue_{cue_index}"
        
        # Remove placeholder
        placeholder_id = f"placeholder_{cue_index}"
        if self.cue_tree.exists(placeholder_id):
            self.cue_tree.delete(placeholder_id)
        
        if not cue.timeline_path or not os.path.exists(cue.timeline_path):
            self.cue_tree.insert(cue_id, "end", iid=f"nofile_{cue_index}",
                                text="", values=("", "", "", "", "No timeline file"),
                                tags=("marker_fired",))
            return
        
        # Load markers from .meta file
        meta_path = cue.timeline_path + ".meta"
        markers = []
        
        if os.path.exists(meta_path):
            try:
                with open(meta_path, 'r', encoding='utf-8') as f:
                    metadata = json.load(f)
                
                # Collect all marker types
                # Note: markers use "t" for time in the .meta format
                for marker in metadata.get("osc_markers", []):
                    markers.append({
                        "time": marker.get("t", 0),
                        "type": "OSC",
                        "name": marker.get("name", ""),
                        "content": f"{marker.get('address', '/')} {marker.get('args', [])}",
                        "tag": "marker_osc"
                    })
                
                for marker in metadata.get("midi_markers", []):
                    msg_type = marker.get("message_type", "note")
                    if msg_type == "note":
                        content = f"Note {marker.get('note', 60)} ch{marker.get('channel', 0)+1}"
                    elif msg_type == "cc":
                        content = f"CC {marker.get('control', 0)}={marker.get('value', 0)} ch{marker.get('channel', 0)+1}"
                    else:
                        content = f"Prog {marker.get('program', 0)} ch{marker.get('channel', 0)+1}"
                    markers.append({
                        "time": marker.get("t", 0),
                        "type": "MIDI",
                        "name": marker.get("name", ""),
                        "content": content,
                        "tag": "marker_midi"
                    })
                
                for marker in metadata.get("tts_markers", []):
                    text = marker.get("text", "")[:40]
                    if len(marker.get("text", "")) > 40:
                        text += "..."
                    markers.append({
                        "time": marker.get("t", 0),
                        "type": "TTS",
                        "name": marker.get("name", ""),
                        "content": f'"{text}"',
                        "tag": "marker_tts"
                    })
                
                for marker in metadata.get("smpte_markers", []):
                    markers.append({
                        "time": marker.get("t", 0),
                        "type": "SMPTE",
                        "name": marker.get("name", marker.get("label", "")),
                        "content": marker.get("label", ""),
                        "tag": "marker_smpte"
                    })
                
                # Lighting effects
                for effect in metadata.get("lighting_effects", []):
                    effect_name = effect.get("name", "Effect")
                    duration = effect.get("duration", 0)
                    # Format duration nicely
                    if duration >= 60:
                        dur_str = f"{int(duration // 60)}m{int(duration % 60)}s"
                    elif duration > 0:
                        dur_str = f"{duration:.1f}s"
                    else:
                        dur_str = "∞"  # No duration = runs until stopped
                    # Get effect type from effect_data if available
                    effect_data = effect.get("effect_data", {})
                    effect_type = effect_data.get("effect_type", "")
                    content = f"{effect_type} ({dur_str})" if effect_type else f"({dur_str})"
                    markers.append({
                        "time": effect.get("t", 0),
                        "type": "Light",
                        "name": effect_name,
                        "content": content,
                        "tag": "marker_light"
                    })
                    
            except Exception as e:
                print(f"Error loading markers: {e}")
        
        # Sort by time
        markers.sort(key=lambda m: m["time"])
        
        # Cache markers for playback updates
        self._cue_markers_cache[cue_index] = markers
        
        if not markers:
            self.cue_tree.insert(cue_id, "end", iid=f"empty_{cue_index}",
                                text="", values=("", "", "", "", "No markers"),
                                tags=("marker_fired",))
            return
        
        # Add markers as children
        for j, marker in enumerate(markers):
            time_str = self._format_marker_time(marker["time"])
            marker_id = f"marker_{cue_index}_{j}"
            self.cue_tree.insert(cue_id, "end", iid=marker_id, text="", values=(
                "",  # State column - will show playback status
                time_str,
                marker.get("name", ""),  # Name column
                marker["type"],
                marker["content"]
            ), tags=(marker["tag"],))
        
        # Re-autosize columns to fit marker content
        self._autosize_cue_columns()
    
    def _populate_markers_cache(self, cue_index: int):
        """Populate the markers cache for a cue (for step-through mode)."""
        if cue_index in self._cue_markers_cache:
            return  # Already cached
        
        markers = []
        
        # Build markers list from loaded marker arrays (using "t" key)
        for marker in self.osc_markers:
            markers.append({
                "time": marker.get("t", 0),
                "type": "OSC",
                "content": f"{marker.get('address', '/')} {marker.get('args', [])}",
                "tag": "marker_osc"
            })
        
        for marker in self.midi_markers:
            msg_type = marker.get("message_type", "note")
            if msg_type == "note":
                content = f"Note {marker.get('note', 60)} ch{marker.get('channel', 0)+1}"
            elif msg_type == "cc":
                content = f"CC {marker.get('control', 0)}={marker.get('value', 0)} ch{marker.get('channel', 0)+1}"
            else:
                content = f"Prog {marker.get('program', 0)} ch{marker.get('channel', 0)+1}"
            markers.append({
                "time": marker.get("t", 0),
                "type": "MIDI",
                "content": content,
                "tag": "marker_midi"
            })
        
        for marker in self.tts_markers:
            text = marker.get("text", "")[:40]
            if len(marker.get("text", "")) > 40:
                text += "..."
            markers.append({
                "time": marker.get("t", 0),
                "type": "TTS",
                "content": f'"{text}"',
                "tag": "marker_tts"
            })
        
        for marker in self.smpte_markers:
            markers.append({
                "time": marker.get("t", 0),
                "type": "SMPTE",
                "content": marker.get("name", marker.get("label", "")),
                "tag": "marker_smpte"
            })
        
        # Lighting effects
        for effect in getattr(self, 'lighting_effects', []):
            effect_name = effect.get("name", "Effect")
            duration = effect.get("duration", 0)
            if duration >= 60:
                dur_str = f"{int(duration // 60)}m{int(duration % 60)}s"
            elif duration > 0:
                dur_str = f"{duration:.1f}s"
            else:
                dur_str = "∞"
            effect_data = effect.get("effect_data", {})
            effect_type = effect_data.get("effect_type", "")
            content = f"{effect_name}: {effect_type} ({dur_str})" if effect_type else f"{effect_name} ({dur_str})"
            markers.append({
                "time": effect.get("t", 0),
                "type": "Light",
                "content": content,
                "tag": "marker_light"
            })
        
        # Sort by time
        markers.sort(key=lambda m: m["time"])
        
        # Cache for playback and step-through
        self._cue_markers_cache[cue_index] = markers
    
    def _format_marker_time(self, seconds: float) -> str:
        """Format time in MM:SS.s format."""
        minutes = int(seconds // 60)
        secs = seconds % 60
        return f"{minutes:02d}:{secs:05.2f}"
    
    def _update_marker_playback_state(self, cue_index: int, current_time: float):
        """Update marker states during playback to show current position."""
        if cue_index not in self._cue_markers_cache:
            return
        
        markers = self._cue_markers_cache[cue_index]
        cue_id = f"cue_{cue_index}"
        
        # Check if cue is expanded
        if not self.cue_tree.item(cue_id, "open"):
            return
        
        # Find the next upcoming marker index
        next_marker_idx = -1
        for j, marker in enumerate(markers):
            if marker["time"] > current_time:
                next_marker_idx = j
                break
        
        for j, marker in enumerate(markers):
            marker_id = f"marker_{cue_index}_{j}"
            if not self.cue_tree.exists(marker_id):
                continue
            
            marker_time = marker["time"]
            base_tag = marker["tag"]
            time_str = self._format_marker_time(marker_time)
            
            # Determine marker state and arrow indicator
            is_next = (j == next_marker_idx)
            
            if abs(current_time - marker_time) < 0.5:
                # Current position (within 0.5s)
                tags = (base_tag, "marker_current")
                state = "► NOW"
                text = "▶"  # Arrow for current
                time_display = time_str
            elif marker_time < current_time:
                # Already fired
                tags = ("marker_fired",)
                state = "✓"
                text = ""
                time_display = time_str
            elif is_next:
                # Next marker to fire - show arrow with yellow highlight and countdown
                tags = (base_tag, "marker_next")
                state = "NEXT"
                text = "▶"  # Arrow for next
                time_left = marker_time - current_time
                time_display = f"{time_str} - {time_left:.1f}s"
            elif marker_time - current_time < 3.0:
                # Upcoming (within 3 seconds)
                tags = (base_tag, "marker_upcoming")
                state = "..."
                text = ""
                time_left = marker_time - current_time
                time_display = f"{time_str} - {time_left:.1f}s"
            else:
                # Not yet
                tags = (base_tag,)
                state = ""
                text = ""
                time_display = time_str
            
            # Update the item
            current_values = list(self.cue_tree.item(marker_id, "values"))
            current_values[0] = state  # State column (first)
            current_values[1] = time_display  # Time column with countdown
            self.cue_tree.item(marker_id, text=text, values=current_values, tags=tags)
    
    def _reset_marker_states(self, cue_index: int):
        """Reset marker states after playback stops."""
        if cue_index not in self._cue_markers_cache:
            return
        
        markers = self._cue_markers_cache[cue_index]
        
        for j, marker in enumerate(markers):
            marker_id = f"marker_{cue_index}_{j}"
            if not self.cue_tree.exists(marker_id):
                continue
            
            # Reset to original tag and clear state
            base_tag = marker["tag"]
            current_values = list(self.cue_tree.item(marker_id, "values"))
            current_values[0] = ""  # Clear state column (first)
            self.cue_tree.item(marker_id, text="", values=current_values, tags=(base_tag,))
    
    def _update_cue_state_in_list(self, cue_index: int, state: str):
        """Update the state column for a specific cue in the treeview."""
        try:
            item_id = f"cue_{cue_index}"
            if self.cue_tree.exists(item_id):
                # Get current values and tags
                current_values = list(self.cue_tree.item(item_id, "values"))
                current_tags = list(self.cue_tree.item(item_id, "tags"))
                
                # Update state column (index 0)
                current_values[0] = state.upper()
                
                # Find color tag (format: cue_{i}_color)
                color_tag = None
                for tag in current_tags:
                    if tag.endswith("_color"):
                        color_tag = tag
                        break
                
                # Build new tags list
                new_tags = ["parent_cue"]
                if color_tag:
                    new_tags.append(color_tag)
                
                # Add state-specific tag
                if state.upper() in ("COMPLETE", "STOPPED"):
                    self._played_cues.add(cue_index)
                    new_tags.append("cue_played")
                elif state.upper() == "RUNNING":
                    new_tags.append("cue_running")
                elif cue_index in self._played_cues:
                    new_tags.append("cue_played")
                
                self.cue_tree.item(item_id, values=current_values, tags=tuple(new_tags))
                
                # Update next cue indicator
                self._update_next_cue_indicator()
        except Exception as e:
            print(f"Error updating cue state: {e}")
    
    def _update_next_cue_indicator(self):
        """Update the arrow indicator for the next cue."""
        if not self.cuesheet:
            return

        standby_item = getattr(self, "_standby_item", "")
        standby_is_marker = bool(standby_item) and standby_item.startswith("marker_")
        standby_idx = self._get_cue_index_from_item(standby_item)
        
        # Determine next cue index
        if self.is_playing and self.current_cue_index >= 0:
            next_idx = self.current_cue_index + 1
        else:
            # Find first unplayed cue
            next_idx = 0
            for i in range(len(self.cuesheet.cues)):
                if i not in self._played_cues:
                    next_idx = i
                    break
            else:
                next_idx = -1  # All cues played
        
        self._next_cue_index = next_idx

        # Clear any previous standby marker highlight
        try:
            for cue_item in self.cue_tree.get_children(""):
                for child in self.cue_tree.get_children(cue_item):
                    if not child.startswith("marker_"):
                        continue
                    child_tags = list(self.cue_tree.item(child, "tags") or ())
                    if "marker_standby" in child_tags:
                        child_tags = [t for t in child_tags if t != "marker_standby"]
                        self.cue_tree.item(child, tags=tuple(child_tags))
        except Exception:
            pass

        # Highlight standby marker (when not playing)
        if (not self.is_playing) and standby_is_marker:
            try:
                if self.cue_tree.exists(standby_item):
                    tags = list(self.cue_tree.item(standby_item, "tags") or ())
                    if "marker_standby" not in tags:
                        tags.append("marker_standby")
                    self.cue_tree.item(standby_item, tags=tuple(tags))
            except Exception:
                pass
        
        # Update all cues - add/remove arrow and next tag
        for i, cue_dict in enumerate(self.cuesheet.cues):
            item_id = f"cue_{i}"
            if not self.cue_tree.exists(item_id):
                continue
            
            cue = Cue.from_dict(cue_dict)
            
            # Determine background based on theme
            is_dark = self.theme.bg.lower() in ('#1e1e1e', '#252526', '#2d2d2d')
            
            # Get cue's foreground color (preserve for all states)
            cue_fg_color = cue.color if cue.color else ("#ffffff" if is_dark else "#000000")
            
            # Check if cue has triggers for icon
            has_triggers = len(cue.triggers) > 0 if cue.triggers else False
            trigger_icon = "⚡" if has_triggers else ""
            
            # Determine background based on state, but keep cue's text color
            if i == self.current_cue_index and self.is_playing:
                # Running cue - yellow/amber background with play indicator
                bg_color = "#ffc107"
                fg_color = "#000000"  # Black text for contrast
                cue_number = f"▶ {trigger_icon}{cue.number}"
            elif (not self.is_playing) and (standby_idx >= 0) and (i == standby_idx):
                # Standby cue (what GO will fire) - blue background
                bg_color = "#1565c0"
                fg_color = "#ffffff"
                cue_number = f"⏵ {trigger_icon}{cue.number}"
            elif i == next_idx:
                # Next cue - green background
                bg_color = "#2e7d32"
                fg_color = "#ffffff"  # White text for contrast
                cue_number = f"▶{trigger_icon}{cue.number}"
            elif i in self._played_cues:
                # Played cue - dimmed background
                if is_dark:
                    bg_color = "#2d2d2d"
                    fg_color = "#808080"  # Gray text
                else:
                    bg_color = "#e8e8e8"
                    fg_color = "#888888"  # Gray text
                cue_number = f"  {trigger_icon}{cue.number}"
            else:
                # Normal state - default background with cue's color
                bg_color = "#3d4f5f" if is_dark else "#d0dce5"
                fg_color = cue_fg_color
                cue_number = f"  {trigger_icon}{cue.number}"
            
            # Reconfigure the cue's color tag with appropriate bg/fg
            color_tag = f"cue_{i}_color"
            self.cue_tree.tag_configure(color_tag, background=bg_color, foreground=fg_color, 
                                        font=("Segoe UI", 10, "bold"))
            
            self.cue_tree.item(item_id, text=cue_number, tags=(color_tag,))
    
    # ========== Cue Operations ==========
    
    def _sort_cues_by_number(self):
        """Sort cues by number (numeric values first, then alphanumeric)."""
        if not self.cuesheet or not self.cuesheet.cues:
            return
        
        def cue_sort_key(cue_dict):
            num = cue_dict.get('number', '')
            # Try to parse as float for numeric sorting
            try:
                return (0, float(num), num)  # (is_numeric=0, numeric_value, original)
            except (ValueError, TypeError):
                return (1, 0, str(num))  # (is_numeric=1, 0, string for alpha sort)
        
        self.cuesheet.cues.sort(key=cue_sort_key)
    
    def _add_cue(self):
        """Add a new cue."""
        if self.is_locked:
            return
        
        if not self.cuesheet:
            self.cuesheet = Cuesheet(name="Untitled")
            # Initialize cuesheet intensity_master from saved fader value
            master_fader_val = self.settings.get('master_fader_level', 100)
            self.cuesheet.intensity_master = master_fader_val / 100.0
        
        # Create new cue with next number
        cue = Cue(
            number=self.cuesheet.get_next_cue_number(),
            name="New Cue"
        )
        
        self.cuesheet.add_cue(cue)
        new_index = len(self.cuesheet.cues) - 1
        
        # Track if save was called
        save_called = [False]
        
        def on_save(updated_cue):
            save_called[0] = True
            # Update cuesheet with edited cue
            self.cuesheet.cues[new_index] = updated_cue.to_dict()
            # Sort cues by number (numeric then alpha)
            self._sort_cues_by_number()
            self._mark_dirty()
            self._refresh_cue_list()
        
        # Show editor
        editor = CueEditorDialog(self.root, cue, self.theme, on_save=on_save, 
                                  settings=self.settings, cuesheet=self.cuesheet, cue_index=new_index)
        self.root.wait_window(editor.dialog)
        
        # If user cancelled, remove the cue
        if not save_called[0]:
            if new_index < len(self.cuesheet.cues):
                self.cuesheet.cues.pop(new_index)
            self._refresh_cue_list()
    
    def _edit_cue(self):
        """Edit the selected cue."""
        if self.is_locked:
            return
        
        index = self._get_selected_cue_index()
        if index < 0:
            return
        
        if self.cuesheet and 0 <= index < len(self.cuesheet.cues):
            self._show_cue_editor(index)
    
    def _open_in_timeline_editor(self):
        """Open the selected cue's timeline file in Timeline Editor."""
        index = self._get_selected_cue_index()
        if index < 0 or not self.cuesheet:
            return
        
        cue = Cue.from_dict(self.cuesheet.cues[index])
        if not cue.timeline_path:
            messagebox.showwarning("No Timeline", f"Cue {cue.number} has no timeline file assigned.")
            return
        
        if not os.path.exists(cue.timeline_path):
            messagebox.showerror("File Not Found", f"Timeline file not found:\n{cue.timeline_path}")
            return
        
        # Find the Timeline Editor executable
        editor_path = self.settings.get('timeline_editor_path', '')
        
        # Try common locations if not set
        if not editor_path or not os.path.exists(editor_path):
            possible_paths = [
                # Development: main.py in parent directory
                os.path.join(os.path.dirname(os.path.dirname(__file__)), 'main.py'),
                # Packaged: TimelineEditor.exe in same directory as player
                os.path.join(os.path.dirname(sys.executable), 'TimelineEditor.exe'),
                # Packaged: TimelineEditor.exe in parent directory
                os.path.join(os.path.dirname(os.path.dirname(sys.executable)), 'TimelineEditor.exe'),
            ]
            for path in possible_paths:
                if os.path.exists(path):
                    editor_path = path
                    break
        
        if not editor_path or not os.path.exists(editor_path):
            messagebox.showerror(
                "Timeline Editor Not Found",
                "Could not find Timeline Editor.\n\n"
                "Please set the path in Settings > Timeline Editor..."
            )
            return
        
        # Launch the editor with the timeline file
        try:
            import subprocess
            if editor_path.endswith('.py'):
                # Running from source - use Python interpreter
                python_exe = sys.executable
                subprocess.Popen([python_exe, editor_path, cue.timeline_path])
            else:
                # Running packaged executable
                subprocess.Popen([editor_path, cue.timeline_path])
        except Exception as e:
            messagebox.showerror("Launch Error", f"Failed to launch Timeline Editor:\n{e}")
    
    def _delete_cue(self):
        """Delete the selected cue."""
        if self.is_locked:
            return
        
        index = self._get_selected_cue_index()
        if index < 0:
            return
        
        if not messagebox.askyesno("Delete Cue", "Delete selected cue?"):
            return
        
        if self.cuesheet and self.cuesheet.remove_cue(index):
            self._mark_dirty()
            self._refresh_cue_list()
    
    def _move_cue(self, direction: int):
        """Move selected cue up or down."""
        if self.is_locked:
            return
        
        index = self._get_selected_cue_index()
        if index < 0 or not self.cuesheet:
            return
        
        new_index = index + direction
        
        if self.cuesheet.move_cue(index, new_index):
            self._mark_dirty()
            self._refresh_cue_list()
            self.cue_tree.selection_set(f"cue_{new_index}")
    
    def _on_cue_select(self, event):
        """Handle cue/marker selection - update standby item."""
        selection = self.cue_tree.selection()
        print(f"[Player] _on_cue_select: selection={selection}")
        if not selection or not self.cuesheet:
            return
        
        item_id = selection[0]
        
        # Update standby item for any valid selection (cue or marker)
        # Markers can be named: marker_X, nofile_X, or other custom names
        if not item_id.startswith("placeholder_"):
            self._standby_item = item_id
            print(f"[Player] Updated _standby_item to {item_id}")
        
        # Update display for cue selection
        if not item_id.startswith("cue_"):
            return  # Selected a marker, not a cue
        
        # Don't update next cue display if we're currently playing
        # (the next cue should show what comes after the playing cue, not the selected cue)
        if self.is_playing:
            # Still refresh highlight state so the tree stays consistent
            self._update_next_cue_indicator()
            return
        
        try:
            index = int(item_id.split("_")[1])
            if 0 <= index < len(self.cuesheet.cues):
                cue = Cue.from_dict(self.cuesheet.cues[index])
                self._update_next_cue_display(cue)
        except (ValueError, IndexError):
            pass

        self._update_next_cue_indicator()
    
    def _get_selected_cue_index(self) -> int:
        """Get the currently selected cue index, or -1 if none."""
        selection = self.cue_tree.selection()
        if not selection:
            return -1
        
        item_id = selection[0]
        # If marker is selected, get parent cue
        if item_id.startswith("marker_"):
            parts = item_id.split("_")
            if len(parts) >= 2:
                return int(parts[1])
        elif item_id.startswith("cue_"):
            return int(item_id.split("_")[1])
        
        return -1
    
    def _select_prev_cue(self):
        """Select previous cue in list."""
        index = self._get_selected_cue_index()
        if index > 0:
            self.cue_tree.selection_set(f"cue_{index - 1}")
            self.cue_tree.see(f"cue_{index - 1}")
            self._update_next_cue_indicator()
    
    def _select_next_cue(self):
        """Select next cue in list."""
        index = self._get_selected_cue_index()
        if self.cuesheet and index >= 0 and index < len(self.cuesheet.cues) - 1:
            self.cue_tree.selection_set(f"cue_{index + 1}")
            self.cue_tree.see(f"cue_{index + 1}")
            self._update_next_cue_indicator()
    
    def _show_cue_context_menu(self, event):
        """Show context menu for cue list."""
        # Select item under cursor
        item = self.cue_tree.identify_row(event.y)
        if item:
            self.cue_tree.selection_set(item)
        
        # Only show menu for cue rows, not markers
        if not item or not item.startswith("cue_"):
            return
        
        menu = tk.Menu(self.root, tearoff=0)
        menu.add_command(label="▶ Play", command=self._go)
        menu.add_command(label="■ Stop", command=self._stop)
        menu.add_separator()
        menu.add_command(label="Edit Cue...", command=self._edit_cue)
        menu.add_command(label="Edit in Timeline Editor", command=self._open_in_timeline_editor)
        menu.add_separator()
        menu.add_command(label="Add Trigger", command=lambda: self._add_trigger_menu(event))
        menu.add_command(label="Remove All Triggers", command=self._remove_all_triggers)
        menu.add_separator()
        menu.add_command(label="Move Up", command=lambda: self._move_cue(-1))
        menu.add_command(label="Move Down", command=lambda: self._move_cue(1))
        menu.add_separator()
        menu.add_command(label="Delete", command=self._delete_cue)
        
        menu.tk_popup(event.x_root, event.y_root)
    
    def _add_trigger_menu(self, event):
        """Show submenu for adding triggers."""
        selection = self.cue_tree.selection()
        if not selection:
            return
        
        # Extract cue index from item ID (e.g., "cue_0" -> 0)
        cue_index = self._get_cue_index_from_item(selection[0])
        if cue_index < 0:
            return
        
        menu = tk.Menu(self.root, tearoff=0)
        menu.add_command(label="OSC Trigger...", 
                        command=lambda: self._add_trigger_to_cue(cue_index, "osc"))
        menu.add_command(label="MIDI Trigger...",
                        command=lambda: self._add_trigger_to_cue(cue_index, "midi"))
        menu.add_command(label="Timecode Trigger...",
                        command=lambda: self._add_trigger_to_cue(cue_index, "timecode"))
        
        menu.tk_popup(event.x_root, event.y_root)
    
    def _add_trigger_to_cue(self, cue_index: int, trigger_type: str):
        """Add a trigger to a cue."""
        if not self.cuesheet or cue_index < 0 or cue_index >= len(self.cuesheet.cues):
            return
        
        # Create the appropriate dialog
        if trigger_type == "osc":
            dialog = OSCTriggerDialog(self.root, None, self.theme)
        elif trigger_type == "midi":
            dialog = MIDITriggerDialog(self.root, None, self.theme)
        elif trigger_type == "timecode":
            dialog = TimecodeTriggerDialog(self.root, None, self.theme)
        else:
            return
        
        self.root.wait_window(dialog.dialog)
        
        if dialog.result:
            # Add trigger to cue
            cue_dict = self.cuesheet.cues[cue_index]
            if 'triggers' not in cue_dict:
                cue_dict['triggers'] = []
            cue_dict['triggers'].append(dialog.result)
            self._mark_dirty()
            self._refresh_cue_list()
    
    def _remove_all_triggers(self):
        """Remove all triggers from the selected cue."""
        selection = self.cue_tree.selection()
        if not selection:
            return
        
        cue_index = self._get_cue_index_from_item(selection[0])
        if cue_index < 0 or not self.cuesheet:
            return
        
        cue_dict = self.cuesheet.cues[cue_index]
        trigger_count = len(cue_dict.get('triggers', []))
        
        if trigger_count == 0:
            messagebox.showinfo("No Triggers", "This cue has no triggers to remove.")
            return
        
        # Confirm removal
        if messagebox.askyesno("Remove Triggers", 
                              f"Remove all {trigger_count} trigger(s) from this cue?"):
            cue_dict['triggers'] = []
            self._mark_dirty()
            self._refresh_cue_list()
    
    def _show_cue_editor(self, cue_index: int):
        """Show the cue editor dialog."""
        if not self.cuesheet or cue_index < 0 or cue_index >= len(self.cuesheet.cues):
            return
        
        # Get cue and create editor
        cue = Cue.from_dict(self.cuesheet.cues[cue_index])
        
        def on_save(updated_cue):
            # Update cuesheet with edited cue
            self.cuesheet.cues[cue_index] = updated_cue.to_dict()
            # Sort cues by number (numeric then alpha)
            self._sort_cues_by_number()
            self._mark_dirty()
            self._refresh_cue_list()
        
        editor = CueEditorDialog(self.root, cue, self.theme, on_save=on_save, 
                                  settings=self.settings, cuesheet=self.cuesheet, cue_index=cue_index)
        self.root.wait_window(editor.dialog)
    
    # ========== Transport Controls ==========

    def _go(self, force_new_cue: bool = False):
        """
        Execute GO - Step-Through Mode:
        - If paused: Resume playback
        - If NOT playing: Start the standby cue
        - If playing: Step through markers in the CURRENT cue (ignore selection)
        
        GO NEVER switches cues while playing. Use NEXT button or double-click to switch.
        
        Args:
            force_new_cue: If True and not playing, start the selected cue
        """
        self._log("INFO", "GO triggered")
        if not self.cuesheet or not self.cuesheet.cues:
            return
        
        # Debounce rapid GO calls (prevent double-triggers from web remote)
        import time as time_module
        now = time_module.time()
        last_go = getattr(self, '_last_go_time', 0)
        if now - last_go < 0.3:  # 300ms debounce
            print(f"[Player] GO: Debounced (too fast)")
            return
        self._last_go_time = now
        
        # If paused, just resume playback (don't jump to next marker)
        if getattr(self, '_is_paused', False) and self.is_playing:
            print(f"[Player] GO: Resuming from pause")
            self._resume_playback()
            return
        
        # Block if file sync is in progress
        if self._is_sync_blocking_go():
            self._show_status("⏳ Waiting for file sync to complete...", duration=2000)
            return
        
        # If already playing, check if user selected a DIFFERENT cue
        if self.is_playing:
            # Check if standby item is a different cue than currently playing
            standby_cue_index = -1
            if self._standby_item and self._standby_item.startswith("cue_"):
                try:
                    standby_cue_index = int(self._standby_item.split("_")[1])
                except (ValueError, IndexError):
                    pass
            
            # If a different cue is selected, switch to it (user explicitly selected it)
            if standby_cue_index >= 0 and standby_cue_index != self.current_cue_index:
                print(f"[Player] GO: Switching from cue {self.current_cue_index} to selected cue {standby_cue_index}")
                self._play_cue(standby_cue_index)
                return
            
            # Check for end-of-show (last cue)
            if self.cuesheet and self.current_cue_index == (len(self.cuesheet.cues) - 1):
                # End-of-show behavior: GO on last cue with no more markers stops playback
                markers = self._cue_markers_cache.get(self.current_cue_index, [])
                if not markers or self._past_last_marker():
                    print("[Player] GO on last cue: stopping and resetting to cue 0")
                    self._stop(reset_markers=False, update_cue_state=True)
                    self._reset_standby_to_first_cue()
                    return
            
            # Step through markers in current cue (same cue selected)
            print(f"[Player] GO while playing cue {self.current_cue_index}: stepping through markers")
            self._jump_to_next_marker()
            return
        
        # NOT PLAYING - start the standby cue
        # Use the standby item (set by navigation buttons and clicks)
        selected_item = self._standby_item
        
        # Debug - show in title bar what we're about to play
        self._update_player_title(f"Player - GO: {selected_item}")
        
        print(f"[Player] _go(): NOT playing, starting standby_item={selected_item}")
        
        # Check if marker is on standby - start cue at that marker time
        if selected_item and selected_item.startswith("marker_"):
            # Parse marker_id: "marker_{cue_idx}_{marker_idx}"
            try:
                parts = selected_item.split("_")
                if len(parts) >= 3:
                    cue_idx = int(parts[1])
                    marker_idx = int(parts[2])
                    
                    # Ensure markers are loaded for this cue
                    if cue_idx not in self._cue_markers_cache:
                        self._load_cue_markers(cue_idx)
                    
                    # Get marker time from cache
                    markers = self._cue_markers_cache.get(cue_idx, [])
                    if marker_idx < len(markers):
                        marker_time = markers[marker_idx].get("time", 0)
                        
                        # Start the cue at the marker time
                        self._play_cue(cue_idx, start_position=marker_time)
                        return
            except (ValueError, IndexError):
                pass
        
        # Check if parent cue is on standby (cue_0, cue_1, etc.)
        if selected_item and selected_item.startswith("cue_"):
            try:
                cue_idx = int(selected_item.split("_")[1])
                self._play_cue(cue_idx)
                return
            except (ValueError, IndexError):
                pass
        
        # Fallback - use cue index from standby item
        index = self._get_cue_index_from_item(selected_item)
        if index >= 0:
            self._play_cue(index)
        elif self.cuesheet.cues:
            # Nothing valid on standby - play first cue
            self._play_cue(0)
    
    def _on_stop_click(self):
        """Handle stop button click with double-stop detection.
        
        - First click: Stop playback
        - Second click (within 1 second): Reset to first cue and clear all played states
        """
        import time as time_module
        now = time_module.time()
        
        # Check if this is a double-stop (second click within 1 second)
        if now - self._last_stop_time < 1.0 and not self.is_playing:
            # Double-stop: Reset everything to beginning
            print("[Player] Double-stop: Resetting to first cue")
            self._reset_standby_to_first_cue()
            # Update current state label to STANDBY
            self.current_state_label.configure(text="STANDBY", fg=self.theme.cue_standby)
            self.current_cue_label.configure(text="Ready")
            self._show_status("Reset to first cue", duration=2000)
            self._last_stop_time = 0.0  # Reset timer
            return
        
        self._last_stop_time = now
        self._stop()
    
    def _stop(self, reset_markers: bool = True, update_cue_state: bool = True):
        """Stop current playback.
        
        Args:
            reset_markers: If True, reset marker checkmarks. Set to False when transitioning between cues.
            update_cue_state: If True, update the cue state to STOPPED. Set to False when cue completed naturally.
        """
        self._log("INFO", "Playback stopped")
        # Signal playback thread to stop
        self._stop_playback.set()
        self.is_playing = False
        self._is_paused = False
        
        # Reset pause button (thread-safe)
        if hasattr(self, 'pause_btn'):
            try:
                self.root.after(0, lambda: self.pause_btn.configure(text="⏸\nPAUSE", bg="#606060"))
            except Exception:
                pass
        
        # Stop audio
        if self.audio_player:
            try:
                self.audio_player.stop()
            except Exception:
                pass
        
        # Stop video
        if self._video_player:
            try:
                self._stop_video()
            except Exception:
                pass
        
        # Wait for playback thread to finish BEFORE clearing effects
        # This prevents race conditions where the old thread interferes with state
        if self._playback_thread and self._playback_thread.is_alive():
            self._playback_thread.join(timeout=0.5)
        
        # Stop all lighting effects BUT don't go_home when stopping for cue switch
        # The next cue will control the lights; going home causes flicker to 0,0
        self._stop_all_lighting_effects(go_home=False)
        
        # Also send direct blackout packets if no effect engine but we have project data
        if not self._effect_engine and hasattr(self, '_lighting_project_data') and self._lighting_project_data:
            self._send_blackout_packets()
        
        # Reset progress
        self.progress_bar['value'] = 0
        self.time_label.configure(text="00:00")
        self.time_total_label.configure(text="/ 00:00")
        self.time_remaining_label.configure(text="-00:00")
        self.timecode_label.configure(text="--:--:--:--")
        
        # Reset activity display
        self._reset_activity_display()
        
        self.current_cue_label.configure(text="Stopped")
        self.current_state_label.configure(text="STOPPED", fg=self.theme.cue_standby)
        
        # Update cue list state (only if requested - don't overwrite COMPLETE status)
        if update_cue_state and hasattr(self, 'current_cue_index') and self.current_cue_index >= 0:
            self._update_cue_state_in_list(self.current_cue_index, "STOPPED")
        if reset_markers and hasattr(self, 'current_cue_index') and self.current_cue_index >= 0:
            self._reset_marker_states(self.current_cue_index)
        
        # Update the cue list visual indicators to reflect stopped state
        self._update_next_cue_indicator()
    
    def _reset_activity_display(self):
        """Reset the I/O activity display."""
        self._artnet_packet_count = 0
        self._last_artnet_universe = -1
        self._last_osc_message = "--"
        self._last_midi_message = "--"
        self.artnet_activity_label.configure(text="--", fg=self._c_panel_fg)
        self.osc_activity_label.configure(text="--", fg=self._c_panel_fg)
        self.midi_activity_label.configure(text="--", fg=self._c_panel_fg)
        self.packet_counter_label.configure(text="0")
    
    def _on_panic_press(self, event):
        """Handle mouse press on Panic button - starts 2 second timer."""
        self._panic_press_start_time = time.time()
        self._update_panic_hold_progress()
    
    def _update_panic_hold_progress(self):
        """Update panic button to show hold progress."""
        if self._panic_press_start_time is None:
            return
        
        elapsed = time.time() - self._panic_press_start_time
        remaining = 2.0 - elapsed
        
        if remaining <= 0:
            # 2 seconds reached - trigger panic
            self._panic_press_start_time = None
            self._panic()
            return
        
        # Update button to show progress
        progress_text = f"Hold {remaining:.1f}s..."
        self.panic_btn.configure(text=progress_text, bg="#7B1FA2")
        
        # Schedule next update
        self._panic_hold_job = self.root.after(100, self._update_panic_hold_progress)
    
    def _on_panic_release(self, event):
        """Handle mouse release on Panic button - cancels if not held long enough."""
        self._panic_press_start_time = None
        if self._panic_hold_job:
            self.root.after_cancel(self._panic_hold_job)
            self._panic_hold_job = None
        
        # Restore button appearance
        self.panic_btn.configure(text="⚠\nPANIC", bg=self.theme.error)
    
    def _panic(self):
        """PANIC - stop everything immediately."""
        self._stop()
        
        # Send blackout to all universes
        if self.artnet_sender:
            blackout = bytes(512)
            for universe in range(4):
                self.artnet_sender.send_dmx(universe, blackout)
        
        self.current_cue_label.configure(text="PANIC - All Stop")
        self.current_state_label.configure(text="PANIC", fg=self.theme.error)

    def _show_panic_context_menu(self, event):
        """Right-click PANIC (immediate, bypasses hold-to-confirm)."""
        self._panic()
        return "break"
    
    def _toggle_pause(self):
        """Toggle pause state for playback."""
        if not self.is_playing:
            return
        
        if getattr(self, '_is_paused', False):
            self._resume_playback()
        else:
            self._pause_playback()
    
    def _pause_playback(self):
        """Pause current playback (retains position)."""
        if not self.is_playing:
            return
        
        self._is_paused = True
        
        # Update button to show RESUME (thread-safe)
        if hasattr(self, 'pause_btn'):
            self.root.after(0, lambda: self.pause_btn.configure(text="▶\nRESUME", bg=self.theme.warning))
        
        # Pause audio
        if self.audio_player:
            try:
                self.audio_player.pause()
            except Exception:
                pass
        
        # Pause video
        if self._video_player:
            try:
                self._pause_video()
            except Exception:
                pass
        
        # Pause lighting effects
        if self._effect_engine:
            try:
                self._effect_engine.pause()
            except Exception:
                pass
        
        self.current_state_label.configure(text="PAUSED", fg=self.theme.warning)
        print("Playback paused")
    
    def _resume_playback(self):
        """Resume paused playback."""
        if not hasattr(self, '_is_paused') or not self._is_paused:
            return
        
        self._is_paused = False
        
        # Resume audio
        if self.audio_player:
            try:
                self.audio_player.resume()
            except Exception:
                pass
        
        # Resume video
        if self._video_player:
            try:
                self._resume_video()
            except Exception:
                pass
        
        # Resume lighting effects
        if self._effect_engine:
            try:
                self._effect_engine.resume()
            except Exception:
                pass
        
        # Update UI (thread-safe)
        self.root.after(0, lambda: self.current_state_label.configure(text="PLAYING", fg=self.theme.cue_running))
        
        # Reset pause button state (thread-safe)
        if hasattr(self, 'pause_btn'):
            self.root.after(0, lambda: self.pause_btn.configure(text="⏸\nPAUSE", bg="#606060"))
        
        print("Playback resumed")
    
    def _stop_all(self):
        """Stop all playback and reset."""
        self._stop()
        
        # Send blackout to all universes
        if self.artnet_sender:
            blackout = bytes(512)
            for universe in range(4):
                self.artnet_sender.send_dmx(universe, blackout)
        
        print("All playback stopped")
    
    def _select_cue_by_number(self, cue_number: str):
        """Select a cue by its number (without firing)."""
        if not self.cuesheet:
            return
        
        # Find the cue index
        for i, cue_data in enumerate(self.cuesheet.cues):
            cue = Cue.from_dict(cue_data)
            if cue.number == cue_number:
                item_id = f"cue_{i}"
                self.cue_tree.selection_set(item_id)
                self.cue_tree.see(item_id)
                self._standby_item = item_id
                self._update_next_cue_indicator()
                print(f"Selected cue {cue_number} (index {i})")
                return
        
        print(f"Cue {cue_number} not found")

    def _prev_cue(self):
        """Go to previous parent cue (different audio file/timeline).
        
        PREV always jumps between parent cues, not markers within a cue.
        Use GO to step through markers within a timeline.
        """
        # Get cue index from standby item
        index = self._get_cue_index_from_item(self._standby_item)
        if index < 0:
            index = 0  # Default to first cue
        
        if index > 0:
            item_id = f"cue_{index - 1}"
            self._standby_item = item_id
            self.cue_tree.selection_set(item_id)
            self.cue_tree.focus(item_id)
            self.cue_tree.see(item_id)
            self._update_next_cue_indicator()
            print(f"[PREV] Moved to cue {index - 1}")
        else:
            print(f"[PREV] Already at first cue")
    
    def _next_cue(self):
        """Go to next parent cue (skip to next song/timeline).
        
        - If playing: Stop current cue and start the next one
        - If not playing: Move standby selection to the next cue
        
        NEXT always jumps between parent cues, not markers within a cue.
        Use GO to step through markers within a timeline.
        """
        if not self.cuesheet or not self.cuesheet.cues:
            return
        
        # Determine current position
        if self.is_playing and self.current_cue_index >= 0:
            # Currently playing - use the playing cue as reference
            current_index = self.current_cue_index
        else:
            # Not playing - use standby item
            current_index = self._get_cue_index_from_item(self._standby_item)
            if current_index < 0:
                current_index = -1  # Will become 0 after increment
        
        next_index = current_index + 1
        
        if next_index < len(self.cuesheet.cues):
            item_id = f"cue_{next_index}"
            self._standby_item = item_id
            self.cue_tree.selection_set(item_id)
            self.cue_tree.focus(item_id)
            self.cue_tree.see(item_id)
            
            if self.is_playing:
                # Stop current and play next
                print(f"[NEXT] Stopping cue {current_index}, starting cue {next_index}")
                self._stop(reset_markers=False, update_cue_state=True)
                self.root.after(50, lambda: self._play_cue(next_index))
            else:
                # Just update selection
                self._update_next_cue_indicator()
                print(f"[NEXT] Moved standby to cue {next_index}")
        else:
            print(f"[NEXT] Already at last cue")
    
    def _get_all_visible_items(self) -> list:
        """Get all visible items (cues and expanded markers) in tree order."""
        items = []
        for cue_item in self.cue_tree.get_children(""):
            items.append(cue_item)
            # If expanded, add children
            if self.cue_tree.item(cue_item, "open"):
                for child in self.cue_tree.get_children(cue_item):
                    # Skip placeholder items
                    if not child.startswith("placeholder_"):
                        items.append(child)
        return items
    
    def _skip_prev_cue(self):
        """Skip to previous parent cue (different timeline).
        
        - If playing: Stop current cue and start the previous one
        - If not playing: Move standby selection to the previous cue
        """
        if not self.cuesheet or not self.cuesheet.cues:
            return
        
        # Determine current position
        if self.is_playing and self.current_cue_index >= 0:
            current_index = self.current_cue_index
        else:
            current_index = self._get_cue_index_from_item(self._standby_item)
        
        if current_index > 0:
            prev_index = current_index - 1
            item_id = f"cue_{prev_index}"
            self._standby_item = item_id
            self.cue_tree.selection_set(item_id)
            self.cue_tree.focus(item_id)
            self.cue_tree.see(item_id)
            
            if self.is_playing:
                # Stop current and play previous
                print(f"[PREV] Stopping cue {current_index}, starting cue {prev_index}")
                self._stop(reset_markers=False, update_cue_state=True)
                self.root.after(50, lambda: self._play_cue(prev_index))
            else:
                self._update_next_cue_indicator()
                print(f"[PREV] Moved standby to cue {prev_index}")
    
    def _skip_next_cue(self):
        """Skip to next parent cue (different timeline)."""
        # Get cue index from standby item
        index = self._get_cue_index_from_item(self._standby_item)
        if index < 0:
            index = -1  # Will become 0 after increment
        if self.cuesheet and index < len(self.cuesheet.cues) - 1:
            item_id = f"cue_{index + 1}"
            self._standby_item = item_id
            self.cue_tree.selection_set(item_id)
            self.cue_tree.focus(item_id)
            self.cue_tree.see(item_id)
            self._update_next_cue_indicator()
    
    def _get_cue_index_from_item(self, item_id: str) -> int:
        """Get cue index from any item ID (cue_X or marker_X_Y)."""
        if not item_id:
            return -1
        if item_id.startswith("marker_"):
            parts = item_id.split("_")
            if len(parts) >= 2:
                try:
                    return int(parts[1])
                except ValueError:
                    return -1
        elif item_id.startswith("cue_"):
            try:
                return int(item_id.split("_")[1])
            except (ValueError, IndexError):
                return -1
        return -1
    
    def _jump_to_next_marker(self):
        """Jump playhead to the next marker time (Step-Through Mode).
        
        If cue has markers: jumps to next marker, or advances to next cue after last marker.
        If cue has no markers: advances to next cue immediately.
        """
        print(f"[Player] _jump_to_next_marker: is_playing={self.is_playing}, current_cue_index={self.current_cue_index}")
        if not self.is_playing or self.current_cue_index < 0:
            return
        
        # Get markers for current cue
        markers = self._cue_markers_cache.get(self.current_cue_index, [])
        print(f"[Player] Markers for cue {self.current_cue_index}: {len(markers)} markers")
        
        # If cue has NO markers, advance to next cue
        if len(markers) == 0:
            print(f"[Player] Cue has no markers - advancing to next cue")
            self._advance_to_next_cue()
            return
        
        current_time = self.playhead_pos
        print(f"[Player] Current playhead position: {current_time:.2f}s")
        
        # Sort markers by time to be safe
        sorted_markers = sorted(markers, key=lambda m: m.get("time", 0))
        
        # Find next marker after current position
        next_marker = None
        for marker in sorted_markers:
            marker_time = marker.get("time", 0)
            if marker_time > current_time + 0.1:  # Small threshold to avoid re-triggering same marker
                next_marker = marker
                break
        
        if next_marker:
            print(f"[Player] Found next marker at {next_marker.get('time', 0):.2f}s")
            self._jump_to_time(next_marker["time"])
        else:
            # No more markers - advance to next cue
            print(f"[Player] No more markers, advancing to next cue")
            self._advance_to_next_cue()
    
    def _past_last_marker(self) -> bool:
        """Check if the playhead is past the last marker in the current cue."""
        if self.current_cue_index < 0:
            return True
        markers = self._cue_markers_cache.get(self.current_cue_index, [])
        if not markers:
            return True
        sorted_markers = sorted(markers, key=lambda m: m.get("time", 0))
        last_marker_time = sorted_markers[-1].get("time", 0)
        return self.playhead_pos > last_marker_time + 0.1
    
    def _advance_to_next_cue(self):
        """Advance to the next parent cue in the cue sheet."""
        print(f"[Player] _advance_to_next_cue: current_cue_index={self.current_cue_index}, total_cues={len(self.cuesheet.cues) if self.cuesheet else 0}")
        if self.cuesheet and self.current_cue_index + 1 < len(self.cuesheet.cues):
            next_cue_index = self.current_cue_index + 1
            print(f"[Player] Advancing to cue {next_cue_index}")
            
            # Update standby item to the new cue so GO doesn't switch back
            next_item = f"cue_{next_cue_index}"
            self._standby_item = next_item
            # Update UI selection
            try:
                self.cue_tree.selection_set(next_item)
                self.cue_tree.see(next_item)
            except Exception:
                pass
            
            # Use after() to ensure UI thread handles this properly
            self.root.after(50, lambda: self._play_cue(next_cue_index))
        else:
            # No more cues - stop playback
            print(f"[Player] No more cues to advance to, stopping")
            self._stop(reset_markers=False, update_cue_state=True)
            self._reset_standby_to_first_cue()
    
    def _jump_to_marker(self, marker_id: str):
        """Jump playhead to a specific marker by its tree ID."""
        # Parse marker_id: "marker_{cue_idx}_{marker_idx}"
        try:
            parts = marker_id.split("_")
            if len(parts) < 3:
                return
            cue_idx = int(parts[1])
            marker_idx = int(parts[2])
        except (ValueError, IndexError):
            return
        
        # Get marker from cache
        markers = self._cue_markers_cache.get(cue_idx, [])
        if marker_idx >= len(markers):
            return
        
        marker = markers[marker_idx]
        marker_time = marker.get("time", 0)
        
        # If this cue isn't playing, start it from the marker position
        if not self.is_playing or self.current_cue_index != cue_idx:
            # Start cue directly at the marker time
            self._play_cue(cue_idx, start_position=marker_time)
        else:
            # Already playing this cue, just seek
            self._jump_to_time(marker_time)
    
    def _jump_to_time(self, target_time: float):
        """Jump playhead to a specific time."""
        if not self.is_playing:
            return
        
        target_time = max(0, target_time)
        self.playhead_pos = target_time
        
        # Update the playback start time so the playback loop syncs correctly
        # The playback loop uses: elapsed = time.perf_counter() - self._playback_start_time
        # So we need: self._playback_start_time = time.perf_counter() - target_time
        self._playback_start_time = time.perf_counter() - target_time
        
        # Seek video to new position (video has its own audio)
        if getattr(self, '_video_player', None) and getattr(self, 'video_file', None):
            try:
                self._video_player.seek(target_time)
                print(f"[Player] Video seeked to {target_time:.2f}s")
            except Exception as e:
                print(f"Video seek error: {e}")
        # Seek audio to new position (audio-only cues)
        elif self.audio_player and self.audio_file:
            try:
                # Stop and restart audio at new position
                self.audio_player.stop()
                self.audio_player.play(start_position=target_time)
                print(f"[Player] Audio seeked to {target_time:.2f}s")
            except Exception as e:
                print(f"Audio seek error: {e}")
        
        # Immediately update UI
        self._update_progress_display()
        
        print(f"Jumped to {self._format_marker_time(target_time)}")
    
    def _update_progress_display(self):
        """Update progress bar and time display."""
        if self.audio_duration > 0:
            progress = (self.playhead_pos / self.audio_duration) * 100
            self.progress_bar['value'] = min(100, progress)
            
            current_str = self._format_time_short(self.playhead_pos)
            total_str = self._format_time_short(self.audio_duration)
            self.time_label.configure(text=f"{current_str} / {total_str}")
            
            # Update timecode display
            tc = Timecode.from_seconds(self.playhead_pos, fps=30)
            self.timecode_label.configure(text=tc.to_string())
    
    def _format_time_short(self, seconds: float) -> str:
        """Format time as MM:SS."""
        minutes = int(seconds // 60)
        secs = int(seconds % 60)
        return f"{minutes:02d}:{secs:02d}"
    
    def _play_cue(self, cue_index: int, start_position: float = 0.0):
        """Play a specific cue, optionally from a specific start position."""
        if not self.cuesheet or cue_index < 0 or cue_index >= len(self.cuesheet.cues):
            return
        
        cue = Cue.from_dict(self.cuesheet.cues[cue_index])
        
        # Remember the previous cue index before stopping
        previous_cue_index = self.current_cue_index if hasattr(self, 'current_cue_index') else -1
        was_playing = self.is_playing
        
        # Stop any existing playback but preserve marker states and cue status
        # (checkmarks should remain, COMPLETE status should not be overwritten)
        self._stop(reset_markers=False, update_cue_state=False)
        
        # Clear old timeline data immediately to prevent race conditions
        self.timeline_data = []
        
        # Mark the previous cue as STOPPED if we were playing and switching to a different cue
        if was_playing and previous_cue_index >= 0 and previous_cue_index != cue_index:
            self._update_cue_state_in_list(previous_cue_index, "STOPPED")
        
        self.current_cue_index = cue_index
        self._cue_start_position = start_position  # Store for playback thread
        
        # Update display
        self.current_cue_label.configure(text=f"{cue.number} - {cue.name}")
        self.current_state_label.configure(text="LOADING", fg=self.theme.warning)
        
        # Update next cue
        if cue_index + 1 < len(self.cuesheet.cues):
            next_cue = Cue.from_dict(self.cuesheet.cues[cue_index + 1])
            self._update_next_cue_display(next_cue)
        else:
            self.next_cue_label.configure(text="---")
        
        # Check if this is an audio-only cue (no timeline, has audio_path)
        audio_only_cue = not cue.timeline_path and getattr(cue, 'audio_path', None)
        
        # Load and play the timeline (or audio-only cue)
        if not cue.timeline_path and not audio_only_cue:
            messagebox.showwarning("No Content", f"Cue {cue.number} has no timeline or audio file assigned.")
            self.current_state_label.configure(text="NO CONTENT", fg=self.theme.error)
            self._update_next_cue_indicator()  # Update highlighting for stopped state
            return
        
        # Handle timeline-based cues
        if cue.timeline_path:
            if not os.path.exists(cue.timeline_path):
                messagebox.showerror("File Not Found", f"Timeline file not found:\n{cue.timeline_path}")
                self.current_state_label.configure(text="FILE MISSING", fg=self.theme.error)
                self._update_next_cue_indicator()  # Update highlighting for stopped state
                return
            
            # Load timeline data
            try:
                timeline_obj = load_timeline(cue.timeline_path)
                # Timeline can be either a list (just events) or a dict with timeline_data key
                if isinstance(timeline_obj, list):
                    self.timeline_data = timeline_obj
                elif isinstance(timeline_obj, dict):
                    self.timeline_data = timeline_obj.get("timeline_data", [])
                else:
                    self.timeline_data = []
                
                # Note: Empty DMX data is fine - timeline may have audio/video/markers only
                if not self.timeline_data:
                    print("[Player] Timeline has no DMX data (audio/video/markers only)")
            except Exception as e:
                messagebox.showerror("Load Error", f"Failed to load timeline:\n{e}")
                self.current_state_label.configure(text="LOAD ERROR", fg=self.theme.error)
                self._update_next_cue_indicator()  # Update highlighting for stopped state
                return
        else:
            # Audio-only cue - no timeline data
            self.timeline_data = []
        
        # Load audio and markers from .meta file if exists (for timeline cues)
        self.audio_file = None
        self.video_file = None
        self.media_type = "audio"
        self.audio_duration = 0.0
        self.midi_markers = []
        self.osc_markers = []
        
        # Reset lighting effects (will be loaded from .meta if present)
        self.lighting_effects = []
        self._active_lighting_effects = {}
        
        # For audio-only cues, clear any existing lighting project/engine
        # (timeline cues will load their own embedded lighting data from .meta)
        if audio_only_cue:
            if self._effect_engine:
                try:
                    self._effect_engine.stop()
                except Exception:
                    pass
                self._effect_engine = None
            self._lighting_project = None
        
        # Reset session priority settings (will be loaded from .meta if present)
        self._session_priority_enabled = False
        self._session_priorities = {}
        self._session_enabled = {}
        
        # For audio-only cues, use the audio_path directly
        if audio_only_cue:
            audio_path = cue.audio_path
            if not os.path.exists(audio_path):
                messagebox.showerror("File Not Found", f"Audio file not found:\n{audio_path}")
                self.current_state_label.configure(text="FILE MISSING", fg=self.theme.error)
                self._update_next_cue_indicator()  # Update highlighting for stopped state
                return
            
            self.audio_file = audio_path
            # Get audio duration
            try:
                import mutagen
                audio_info = mutagen.File(audio_path)
                if audio_info and hasattr(audio_info.info, 'length'):
                    self.audio_duration = audio_info.info.length
                    print(f"[Player] Audio duration from mutagen: {self.audio_duration:.2f}s")
            except Exception as e:
                print(f"[Player] Mutagen failed: {e}")
            
            # Fallback to soundfile
            if self.audio_duration <= 0:
                try:
                    import soundfile as sf
                    info = sf.info(audio_path)
                    self.audio_duration = info.duration
                    print(f"[Player] Audio duration from soundfile: {self.audio_duration:.2f}s")
                except Exception as e:
                    print(f"[Player] Soundfile failed: {e}")
        elif cue.timeline_path:
            # Load audio from .meta file for timeline cues
            meta_path = cue.timeline_path + ".meta"
            try:
                print(f"[Player] Looking for meta at: {meta_path}, exists={os.path.exists(meta_path)}")
            except UnicodeEncodeError:
                print(f"[Player] Looking for meta, exists={os.path.exists(meta_path)}")
            if os.path.exists(meta_path):
                try:
                    with open(meta_path, 'r', encoding='utf-8') as f:
                        metadata = json.load(f)
                        
                        # Load audio file
                        audio_path = metadata.get("audio_file")
                        try:
                            print(f"[Player] Meta audio_file field: {audio_path}")
                        except UnicodeEncodeError:
                            print(f"[Player] Meta audio_file field: (contains unicode characters)")
                        if audio_path:
                            # Resolve relative paths
                            if not os.path.isabs(audio_path):
                                audio_path = os.path.join(os.path.dirname(cue.timeline_path), audio_path)
                            
                            # If file doesn't exist at original path, try rebasing to home folder
                            if not os.path.exists(audio_path) and hasattr(self, '_sync_home_folder') and self._sync_home_folder:
                                audio_filename = os.path.basename(audio_path)
                                home_audio_path = os.path.join(self._sync_home_folder, audio_filename)
                                if os.path.exists(home_audio_path):
                                    try:
                                        print(f"[Player] Rebased audio path: {audio_path} -> {home_audio_path}")
                                    except UnicodeEncodeError:
                                        print("[Player] Rebased audio path to home folder")
                                    audio_path = home_audio_path
                            
                            if os.path.exists(audio_path):
                                self.audio_file = audio_path
                                # Try to get duration using mutagen first
                                try:
                                    import mutagen
                                    audio_info = mutagen.File(audio_path)
                                    if audio_info and hasattr(audio_info.info, 'length'):
                                        self.audio_duration = audio_info.info.length
                                        print(f"[Player] Audio duration from mutagen: {self.audio_duration:.2f}s")
                                except Exception as e:
                                    print(f"[Player] Mutagen failed: {e}")
                                
                                # Fallback to soundfile if mutagen didn't get duration
                                if self.audio_duration <= 0:
                                    try:
                                        import soundfile as sf
                                        info = sf.info(audio_path)
                                        self.audio_duration = info.duration
                                        print(f"[Player] Audio duration from soundfile: {self.audio_duration:.2f}s")
                                    except Exception as e:
                                        print(f"[Player] Soundfile failed: {e}")
                        
                        # Load video file (takes precedence over audio)
                        video_path = metadata.get("video_file")
                        media_type = metadata.get("media_type", "audio")
                        if video_path and HAS_VIDEO:
                            # Resolve relative paths
                            if not os.path.isabs(video_path):
                                video_path = os.path.join(os.path.dirname(cue.timeline_path), video_path)
                            
                            # Try rebasing to home folder if file doesn't exist
                            if not os.path.exists(video_path) and hasattr(self, '_sync_home_folder') and self._sync_home_folder:
                                video_filename = os.path.basename(video_path)
                                home_video_path = os.path.join(self._sync_home_folder, video_filename)
                                if os.path.exists(home_video_path):
                                    try:
                                        print(f"[Player] Rebased video path: {video_path} -> {home_video_path}")
                                    except UnicodeEncodeError:
                                        print("[Player] Rebased video path to home folder")
                                    video_path = home_video_path
                            
                            if os.path.exists(video_path):
                                self.video_file = video_path
                                self.media_type = "video"
                                # Video uses its own audio, so clear audio_file
                                self.audio_file = None
                                # Get video duration
                                try:
                                    if get_media_duration:
                                        duration = get_media_duration(video_path)
                                        if duration and duration > 0:
                                            self.audio_duration = duration
                                            print(f"[Player] Video duration: {self.audio_duration:.2f}s")
                                except Exception as e:
                                    print(f"[Player] Video duration detection failed: {e}")
                                
                                # Load video output settings from meta (override player defaults)
                                meta_output_monitor = metadata.get("video_output_monitor")
                                if meta_output_monitor is not None:
                                    self._video_output_monitor = int(meta_output_monitor)
                                    print(f"[Player] Video output monitor from meta: {self._video_output_monitor}")
                                
                                meta_fullscreen = metadata.get("video_fullscreen_on_play")
                                if meta_fullscreen is not None and not self._video_force_fullscreen:
                                    # Only use meta setting if force fullscreen is disabled
                                    self._video_fullscreen_on_play = bool(meta_fullscreen)
                                    print(f"[Player] Video fullscreen on play from meta: {self._video_fullscreen_on_play}")
                                elif self._video_force_fullscreen:
                                    # Force fullscreen enabled - always use True
                                    self._video_fullscreen_on_play = True
                                    print(f"[Player] Video fullscreen FORCED (ignoring meta)")
                                
                                # Initialize video player and set up fullscreen window (like editor does at load time)
                                self._prepare_video_player()
                            else:
                                try:
                                    print(f"[Player] Video file not found: {video_path}")
                                except UnicodeEncodeError:
                                    print("[Player] Video file not found (path contains unicode)")
                                self.video_file = None
                                self.media_type = "audio"
                        else:
                            self.video_file = None
                            self.media_type = "audio"
                        
                        # Load MIDI markers
                        self.midi_markers = metadata.get("midi_markers", [])
                        
                        # Load OSC markers
                        self.osc_markers = metadata.get("osc_markers", [])
                        
                        # Load TTS markers
                        self.tts_markers = metadata.get("tts_markers", [])
                        
                        # Load SMPTE markers
                        self.smpte_markers = metadata.get("smpte_markers", [])
                        
                        # Load session priority settings for consistent playback
                        self._session_priority_enabled = metadata.get("session_priority_enabled", False)
                        self._session_priorities = metadata.get("session_priorities", {})
                        # Convert string keys back to int
                        self._session_priorities = {int(k): int(v) for k, v in self._session_priorities.items()}
                        if self._session_priority_enabled and self._session_priorities:
                            print(f"[Player] Session priorities loaded: {self._session_priorities}")
                        
                        # Load session enabled state
                        se_map = metadata.get("session_enabled", {})
                        self._session_enabled = {int(k): bool(v) for k, v in se_map.items()} if isinstance(se_map, dict) else {}
                        if self._session_enabled:
                            disabled = [k for k, v in self._session_enabled.items() if not v]
                            if disabled:
                                print(f"[Player] Disabled sessions: {disabled}")
                        
                        # Load lighting effects
                        self.lighting_effects = metadata.get("lighting_effects", [])
                        if self.lighting_effects:
                            print(f"[Player] Loaded {len(self.lighting_effects)} lighting effects")
                            # Debug first effect
                            if self.lighting_effects:
                                first = self.lighting_effects[0]
                                print(f"[Player DEBUG] First effect: name='{first.get('name')}', t={first.get('t')}, duration={first.get('duration')}")
                                ed = first.get('effect_data', {})
                                print(f"[Player DEBUG]   effect_data keys: {list(ed.keys())[:10]}...")
                        
                        # Load embedded lighting project data and initialize effect engine
                        self._load_embedded_lighting_data(metadata)
                except Exception as meta_error:
                    print(f"[Player] Error loading metadata: {meta_error}")
                    import traceback
                    traceback.print_exc()
        
        # Calculate duration from timeline if no audio duration yet
        if self.audio_duration <= 0 and self.timeline_data:
            self.audio_duration = max((evt.get('t', 0.0) for evt in self.timeline_data), default=0.0) + 1.0
        
        # For audio-only cues, ensure we have a duration (warn if not)
        if audio_only_cue and self.audio_duration <= 0:
            messagebox.showwarning("Duration Unknown", 
                f"Could not determine duration for audio file.\nPlayback may not stop automatically.")
            self.audio_duration = 3600.0  # Default to 1 hour max
        
        # Populate markers cache for step-through mode
        self._populate_markers_cache(cue_index)
        
        # Fire cue start outputs
        self._fire_cue_outputs(cue, "start")
        
        # Start playback
        self.is_playing = True
        self._stop_playback.clear()
        self.playhead_pos = self._cue_start_position
        
        # Update state
        self.current_state_label.configure(text="RUNNING", fg=self.theme.cue_running)
        self._update_cue_state_in_list(self.current_cue_index, "RUNNING")
        
        # Start playback thread
        self._playback_thread = threading.Thread(target=self._playback_loop, args=(cue,), daemon=True)
        self._playback_thread.start()
        
        # Start UI update timer
        self._update_playback_ui()
    
    def _prepare_packets_with_session_priority(self, sorted_events, session_priorities):
        """
        Prepare Art-Net packets with per-channel session priority merging.
        
        This replicates the Timeline Editor's session priority algorithm so that
        playback in the player matches playback in the editor exactly.
        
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
        print(f"[Playback] Session priority channel ownership by universe: {ownership_summary}")
        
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
        
        print(f"[Playback] Session priority prepared {len(prepared_packets)} merged packets from {len(sorted_events)} events")
        return prepared_packets

    def _load_embedded_lighting_data(self, metadata: dict):
        """
        Load embedded lighting project data from timeline metadata and initialize effect engine.
        
        This allows the player to run lighting effects without needing the original .lighting file.
        The timeline .meta file contains all fixtures, groups, and configuration needed.
        
        Args:
            metadata: The parsed .meta JSON dictionary
        """
        if not HAS_LIGHTING_ENGINE:
            print("[Player] Lighting engine not available, skipping effect setup")
            return
        
        # Stop any existing effect engine
        if self._effect_engine:
            try:
                self._effect_engine.stop()
            except Exception:
                pass
            self._effect_engine = None
        
        self._lighting_project = None
        self._active_lighting_effects = {}
        
        # Check for embedded lighting data
        lighting_data = metadata.get("lighting_project_data")
        if not lighting_data:
            # No embedded data - effects won't work without external file
            if self.lighting_effects:
                print("[Player] Warning: Timeline has lighting effects but no embedded lighting data")
            return
        
        try:
            # The embedded data is the same format as the .lighting file
            # Use LightingProject.from_dict to reconstruct all fixtures, groups, etc.
            # But first we need to ensure it has a name field
            if 'name' not in lighting_data:
                lighting_data['name'] = 'Embedded'
            
            # Create LightingProject from the embedded data
            self._lighting_project = LightingProject.from_dict(lighting_data)
            
            if not self._lighting_project.fixtures:
                print("[Player] No fixtures in embedded lighting data")
                return
            
            # Get or create Art-Net output and configure it from project
            artnet = get_artnet_output()
            
            # Apply Art-Net settings from the embedded project
            project_ip = getattr(self._lighting_project, 'artnet_ip', None)
            if project_ip:
                artnet.ip = project_ip
                print(f"[Player] Art-Net IP set to: {project_ip}")
            
            project_fps = getattr(self._lighting_project, 'artnet_fps', None)
            if project_fps:
                artnet.fps = project_fps
                print(f"[Player] Art-Net FPS set to: {project_fps}")
            
            artnet.start()  # Make sure Art-Net output is running
            
            # Sync master fader level to ArtNetOutput (use persisted value)
            master_fader_val = self.settings.get('master_fader_level', 100)
            artnet.master_level = master_fader_val / 100.0
            print(f"[Player] Art-Net master_level set to: {artnet.master_level:.2f}")
            
            # Small delay to ensure Art-Net socket is fully ready
            import time
            time.sleep(0.1)
            
            # Register dimmer channels for the Art-Net output (needed for proper effect brightness control)
            self._register_dimmer_channels(artnet, self._lighting_project)
            
            # Create effect engine with Art-Net output and project
            self._effect_engine = create_effect_engine(artnet, self._lighting_project)
            
            # Create effect executor for shared execution logic with Timeline and Lighting Designer
            if EffectExecutor and self._effect_engine:
                self._effect_executor = EffectExecutor(
                    self._effect_engine,
                    fader_count=16,
                    logger=print
                )
            
            print(f"[Player] Effect engine initialized: {len(self._lighting_project.fixtures)} fixtures, {len(self._lighting_project.groups)} groups")
            print(f"[Player] Position presets available: {len(self._lighting_project.position_presets)}")
            for pp in self._lighting_project.position_presets:
                print(f"[Player]   - '{pp.name}' (id={pp.id[:8]}...) with {len(pp.fixture_positions)} fixture positions")
            print(f"[Player] Color palettes available: {len(self._lighting_project.color_palettes)}")
            
            # Send fixtures to home positions using the engine (matches LD behavior)
            try:
                self._effect_engine._send_fixtures_home()
                print("[Player] Sent fixtures to home positions via effect engine")
            except Exception as he:
                print(f"[Player] Engine home failed, using raw Art-Net: {he}")
                self._send_lighting_home_positions()
            
        except Exception as e:
            print(f"[Player] Failed to load embedded lighting data: {e}")
            import traceback
            traceback.print_exc()
    
    def _register_dimmer_channels(self, artnet, project):
        """
        Register dimmer and shutter channels with Art-Net output for proper master fader control.
        
        Args:
            artnet: ArtNetOutput instance
            project: LightingProject with fixtures
        """
        try:
            for fixture in project.fixtures:
                universe = getattr(fixture, 'universe', 1)
                start_address = getattr(fixture, 'address', 1)
                
                mode = getattr(fixture, 'mode', None)
                if not mode:
                    continue
                
                channels = getattr(mode, 'channels', [])
                
                for ch_idx, channel in enumerate(channels):
                    dmx_addr = start_address + ch_idx  # 1-based
                    
                    if hasattr(channel, 'type'):
                        ch_type = getattr(channel, 'type', '').lower()
                    else:
                        ch_type = channel.get('type', '').lower() if isinstance(channel, dict) else ''
                    
                    if ch_type in ('dimmer', 'intensity', 'master'):
                        if universe not in artnet.dimmer_channels:
                            artnet.dimmer_channels[universe] = set()
                        artnet.dimmer_channels[universe].add(dmx_addr)
                    
                    if ch_type == 'shutter':
                        if universe not in artnet.shutter_channels:
                            artnet.shutter_channels[universe] = set()
                        artnet.shutter_channels[universe].add(dmx_addr)
            
            print(f"[Player] Registered dimmer/shutter channels for {len(project.fixtures)} fixtures")
        except Exception as e:
            print(f"[Player] Error registering dimmer channels: {e}")

    def _send_lighting_home_positions(self):
        """
        Send all fixtures to their home positions with slow movement.
        
        This mimics the Timeline Editor behavior: fixtures move slowly to their
        home pan/tilt positions while staying blacked out (dimmer at 0).
        
        Uses the same approach as Timeline Editor: build complete DMX buffers
        per universe and send them directly via Art-Net.
        
        ALSO updates the ArtNetOutput buffer so the continuous output loop
        doesn't overwrite our home position packets with stale effect data.
        """
        if not self._lighting_project or not self._lighting_project.fixtures:
            print("[Player Home] No lighting project or fixtures")
            return
        
        fixtures = self._lighting_project.fixtures
        print(f"[Player Home] Sending {len(fixtures)} fixtures to home positions (slow movement)")
        
        # Get the global Art-Net output to update its buffers
        try:
            artnet = get_artnet_output()
        except:
            artnet = None
        
        # Build DMX buffers per universe - same approach as Timeline Editor
        universe_buffers = {}
        speed_channels = []  # Track (universe, address) for speed channels
        
        for fixture in fixtures:
            universe = getattr(fixture, 'universe', 1)
            start_address = getattr(fixture, 'address', 1) - 1  # Convert to 0-indexed for buffer
            
            if universe not in universe_buffers:
                universe_buffers[universe] = [0] * 512
            
            # Get fixture's home positions (default to 128 center if not set)
            home_pan = getattr(fixture, 'home_pan', None)
            if home_pan is None:
                home_pan = 128
            home_tilt = getattr(fixture, 'home_tilt', None)
            if home_tilt is None:
                home_tilt = 128
            
            # Get the mode's channels
            mode = getattr(fixture, 'mode', None)
            if not mode:
                profile = getattr(fixture, 'profile', None)
                mode_name = getattr(fixture, 'mode_name', '')
                if profile and hasattr(profile, 'get_mode'):
                    mode = profile.get_mode(mode_name)
            
            if not mode:
                continue
            
            channels = getattr(mode, 'channels', [])
            
            for ch_idx, channel in enumerate(channels):
                dmx_addr = start_address + ch_idx  # 0-indexed buffer position
                if dmx_addr < 0 or dmx_addr >= 512:
                    continue
                
                # Get channel type
                if hasattr(channel, 'type'):
                    ch_type = getattr(channel, 'type', '').lower()
                else:
                    ch_type = channel.get('type', '').lower() if isinstance(channel, dict) else ''
                
                value = 0  # Default to off/zero
                
                # Use fixture's home positions for pan/tilt
                if ch_type == 'pan':
                    value = home_pan if home_pan is not None else 128
                elif ch_type == 'tilt':
                    value = home_tilt if home_tilt is not None else 128
                elif ch_type in ('pan_fine', 'tilt_fine'):
                    value = 0  # Fine channels at 0
                elif ch_type == 'pan_tilt_speed':
                    # Set to 200 for slow movement (higher = slower on most fixtures)
                    value = 200
                    speed_channels.append((universe, dmx_addr))
                # Everything else (dimmer, RGB, shutter, etc.) stays at 0 for blackout
                
                universe_buffers[universe][dmx_addr] = value
        
        # CRITICAL: Update the ArtNetOutput buffer so its continuous loop sends home positions
        # instead of stale effect data
        if artnet:
            for universe, dmx_data in universe_buffers.items():
                uni = artnet.get_universe(universe)
                # Set all 512 channels - this completely replaces any effect residue
                for ch in range(512):
                    uni.data[ch] = dmx_data[ch]
            print(f"[Player Home] Updated ArtNetOutput buffers for {len(universe_buffers)} universes")
        
        # ALSO send directly via socket for immediate effect (in case ArtNetOutput has latency)
        try:
            import socket
            sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            sock.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
            
            artnet_target = getattr(self._lighting_project, 'artnet_ip', '255.255.255.255')
            if not artnet_target:
                artnet_target = '255.255.255.255'
            
            for universe, dmx_data in universe_buffers.items():
                # Build Art-Net DMX packet
                packet = bytearray(530)
                packet[0:8] = b'Art-Net\x00'
                packet[8:10] = (0x5000).to_bytes(2, 'little')  # OpDmx
                packet[10] = 0  # ProtVerHi
                packet[11] = 14  # ProtVerLo
                packet[12] = 0  # Sequence
                packet[13] = 0  # Physical
                packet[14:16] = universe.to_bytes(2, 'little')
                packet[16:18] = (512).to_bytes(2, 'big')
                packet[18:530] = bytes(dmx_data)
                
                sock.sendto(bytes(packet), (artnet_target, 6454))
                print(f"[Player Home] Sent universe {universe} to home positions ({artnet_target})")
            
            sock.close()
            
            # Schedule speed channel restore after 6 seconds (allows slow movement to complete)
            if speed_channels:
                # Capture universe_buffers for closure
                saved_universe_buffers = {u: list(d) for u, d in universe_buffers.items()}
                saved_artnet_target = artnet_target
                
                def _restore_speed_channels():
                    try:
                        sock2 = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
                        sock2.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
                        
                        # Reset speed channels to 0 (fastest) for each universe
                        for universe in saved_universe_buffers.keys():
                            dmx_restore = saved_universe_buffers[universe].copy()
                            for u, addr in speed_channels:
                                if u == universe:
                                    dmx_restore[addr] = 0  # Restore to fast
                            
                            # Update ArtNetOutput buffer too
                            if artnet:
                                uni = artnet.get_universe(universe)
                                for u, addr in speed_channels:
                                    if u == universe:
                                        uni.data[addr] = 0
                            
                            packet = bytearray(530)
                            packet[0:8] = b'Art-Net\x00'
                            packet[8:10] = (0x5000).to_bytes(2, 'little')
                            packet[10] = 0
                            packet[11] = 14
                            packet[12] = 0
                            packet[13] = 0
                            packet[14:16] = universe.to_bytes(2, 'little')
                            packet[16:18] = (512).to_bytes(2, 'big')
                            packet[18:530] = bytes(dmx_restore)
                            
                            sock2.sendto(bytes(packet), (saved_artnet_target, 6454))
                        
                        sock2.close()
                        print(f"[Player Home] Speed channels restored to fast")
                    except Exception as e:
                        print(f"[Player Home] Failed to restore speed: {e}")
                
                # Use tkinter's after() to schedule the restore
                self.root.after(6000, _restore_speed_channels)
                
        except Exception as e:
            print(f"[Player Home] Art-Net error: {e}")
            import traceback
            traceback.print_exc()

    def _start_lighting_effect(self, effect: dict):
        """
        Start a lighting effect during playback.
        
        Uses the shared EffectExecutor to ensure effects play identically
        to how they play in Lighting Designer and Timeline Editor.
        Handles both layer-based presets (look presets) and single-effect presets.
        
        Args:
            effect: Effect data dictionary containing preset_id, effect_data, etc.
        """
        if not self._effect_engine or not HAS_LIGHTING_ENGINE:
            return
        
        # Fall back to simple method if executor not available
        if not self._effect_executor:
            return self._start_lighting_effect_simple(effect)
        
        try:
            # Use unique effect ID if provided (from playback preparation), else fallback to preset_id
            effect_id = effect.get('_unique_effect_id') or effect.get('preset_id', '') or effect.get('id', '')
            effect_data = effect.get('effect_data', {})
            name = effect.get('name', 'Unknown Effect')
            
            if not effect_data:
                print(f"[Player] Effect '{name}' has no effect data")
                return
            
            # Apply master_speed to engine global_speed_multiplier
            # This matches how Lighting Designer applies preset speed
            master_speed = effect_data.get('master_speed', 100)
            if master_speed != 100 and hasattr(self._effect_engine, 'global_speed_multiplier'):
                self._effect_engine.global_speed_multiplier = master_speed / 100.0
                print(f"[Player] Set global_speed_multiplier to {master_speed/100.0:.2f}x")
            
            # ── Layer-based presets (look presets) ────────────────────────
            # Each layer gets its own HTP effect, matching Lighting Designer
            # and Timeline Editor behavior exactly.
            layers_data = effect_data.get('layers', [])
            if layers_data and EffectLayer is not None:
                print(f"[Player] Preset '{name}' has {len(layers_data)} layers — using HTP engine")
                self._effect_engine.stop_all_effects_htp()
                for ld in layers_data:
                    try:
                        layer = EffectLayer.from_dict(ld)
                        if not layer.enabled:
                            continue
                        params = layer.to_effect_params()
                        eid = layer.id
                        # Prevent static intensity layers from pulsing
                        # due to leftover default min/max values (0/100).
                        # Look presets should hold a fixed dimmer.
                        if (layer.layer_type == 'intensity'
                                and layer.effect_type == 'static'
                                and params.effect_type == 'pulse'):
                            params.effect_type = 'static'
                            params.intensity_min = layer.intensity
                            params.intensity_max = layer.intensity
                        self._effect_engine.start_effect_htp(
                            eid, params, fader_level=1.0
                        )
                    except Exception as layer_exc:
                        print(f"[Player] Layer error: {layer_exc}")
                
                self._active_lighting_effects[effect_id] = {
                    **effect,
                    '_is_layered': True
                }
                print(f"[Player] Started layered effect: {name} with {len(layers_data)} layers")
                return  # Skip the EffectExecutor path
            
            # ── Single-effect presets ─────────────────────────────────────
            # Build EffectParameters using the factory method (single source of truth)
            params = EffectParameters.from_dict(effect_data)
            
            # Match Lighting Designer: default target_groups to ['all'] when empty
            if not params.target_groups:
                params.target_groups = ['all']
            
            # Convert strobe_subtab_enabled to strobe effect type
            # (EffectExecutor also does this, but do it here for the master_speed path)
            if hasattr(params, 'strobe_subtab_enabled') and params.strobe_subtab_enabled:
                params.effect_type = 'strobe'
                if params.intensity_min == params.intensity_max:
                    params.intensity_min = 0
                    params.intensity_max = 100
            
            # Get fader value from intensity_override (0-100)
            # This represents the fader level when the effect was placed on timeline
            fader_value = effect.get('intensity_override', 100)
            
            # Get fader mode - default to 'fade' (brightness control)
            fader_mode = effect.get('fader_mode', 'fade')
            
            # Use EffectExecutor to trigger the effect with proper fader control
            # This ensures identical behavior to Lighting Designer and Timeline
            self._effect_executor.trigger_effect(
                fader_id=effect_id,
                effect_params=params,
                fader_value=fader_value,
                fader_mode=fader_mode,
                auto_crossfade=effect.get('auto_crossfade', True)
            )
            
            # Track active effects
            self._active_lighting_effects[effect_id] = effect
            print(f"[Player] Started effect: {name} ({params.effect_type}) via EffectExecutor")
            
        except Exception as e:
            print(f"[Player] Failed to start effect: {e}")
            import traceback
            traceback.print_exc()

    def _start_lighting_effect_simple(self, effect):
        pass

    def _stop_lighting_effect(self, effect_id: str, end_behavior: str = 'stop', skip_blackout: bool = False):
        """
        Stop a lighting effect.
        
        Handles both layered effects (stop all HTP layers) and single effects.
        
        Args:
            effect_id: The effect ID to stop
            end_behavior: 
                'stop' - fade out and release DMX values
                'hold' - stop but keep last DMX values  
                'blackout' - stop and blackout (zero intensity channels only)
                'continue' - don't stop, effect runs until manually stopped
            skip_blackout: If True, don't blackout even when last effect stops
                          (used when another effect is about to start)
        """
        if not self._effect_engine:
            return
        
        try:
            if effect_id in self._active_lighting_effects:
                effect_info = self._active_lighting_effects[effect_id]
                is_layered = False
                if isinstance(effect_info, dict):
                    is_layered = effect_info.get('_is_layered', False)
                
                if is_layered:
                    # Layered effects: stop ALL HTP layers (layer IDs don't
                    # match the marker ID, so stop_effect_htp(effect_id)
                    # wouldn't work).
                    if end_behavior in ('stop', 'blackout', 'fade'):
                        self._effect_engine.stop_all_effects_htp(blackout=not skip_blackout)
                    elif end_behavior == 'hold':
                        self._effect_engine.stop_all_effects_htp(blackout=False)
                    # Reset global speed multiplier
                    if hasattr(self._effect_engine, 'global_speed_multiplier'):
                        self._effect_engine.global_speed_multiplier = 1.0
                else:
                    # Single effect: stop by specific ID
                    if end_behavior in ('stop', 'blackout', 'fade'):
                        self._effect_engine.stop_effect_htp(effect_id, skip_blackout=skip_blackout)
                    elif end_behavior == 'hold':
                        self._effect_engine.stop_effect_htp(effect_id, hold=True)
                    # Reset global speed multiplier
                    if hasattr(self._effect_engine, 'global_speed_multiplier'):
                        self._effect_engine.global_speed_multiplier = 1.0
                # 'continue' means don't stop at all - effect runs until manually stopped
                
                del self._active_lighting_effects[effect_id]
                print(f"[Player] Stopped effect: {effect_id} (layered={is_layered}, behavior: {end_behavior}, skip_blackout={skip_blackout})")
                
                # Send fixtures to home positions when effects stop and no other effects are active
                # This matches Timeline Editor behavior
                if not skip_blackout and not self._active_lighting_effects:
                    if end_behavior in ('blackout', 'stop', 'fade'):
                        try:
                            print(f"[Player] No more active effects - sending fixtures to home positions")
                            self._send_lighting_home_positions()
                        except Exception as e:
                            print(f"[Player] Failed to send home positions: {e}")
        except Exception as e:
            print(f"[Player] Failed to stop effect {effect_id}: {e}")

    def _start_lighting_effect_simple(self, effect):
        """Simple fallback for starting effects without EffectExecutor.
        
        This is only used if EffectExecutor isn't available. Handles both
        layer-based and single-effect presets via HTP engine.
        """
        if not self._effect_engine or not HAS_LIGHTING_ENGINE:
            return
        
        try:
            effect_id = effect.get('_unique_effect_id') or effect.get('preset_id', '') or effect.get('id', '')
            effect_data = effect.get('effect_data', {})
            name = effect.get('name', 'Unknown Effect')
            
            if not effect_data:
                return
            
            # ── Layer-based presets ───────────────────────────────────────
            layers_data = effect_data.get('layers', [])
            if layers_data and EffectLayer is not None:
                self._effect_engine.stop_all_effects_htp()
                for ld in layers_data:
                    try:
                        layer = EffectLayer.from_dict(ld)
                        if not layer.enabled:
                            continue
                        params = layer.to_effect_params()
                        eid = layer.id
                        if (layer.layer_type == 'intensity'
                                and layer.effect_type == 'static'
                                and params.effect_type == 'pulse'):
                            params.effect_type = 'static'
                            params.intensity_min = layer.intensity
                            params.intensity_max = layer.intensity
                        self._effect_engine.start_effect_htp(
                            eid, params, fader_level=1.0,
                            fade_in_time=effect.get('fade_in_time', 0.0),
                            fade_out_time=effect.get('fade_time', 0.0),
                            effect_duration=effect.get('duration', 0.0),
                            reverse=effect.get('reverse', False)
                        )
                    except Exception as layer_exc:
                        print(f"[Player] Layer error: {layer_exc}")
                
                self._active_lighting_effects[effect_id] = {
                    **effect,
                    '_is_layered': True
                }
                print(f"[Player] Started layered effect (fallback): {name}")
                return
            
            # ── Single-effect preset ─────────────────────────────────────
            params = EffectParameters.from_dict(effect_data)
            
            # Match Lighting Designer: default target_groups to ['all'] when empty
            if not params.target_groups:
                params.target_groups = ['all']
            
            self._effect_engine.start_effect_htp(
                effect_id, params, fader_level=1.0,
                fade_in_time=effect.get('fade_in_time', 0.0),
                fade_out_time=effect.get('fade_time', 0.0),
                effect_duration=effect.get('duration', 0.0),
                reverse=effect.get('reverse', False)
            )
            
            self._active_lighting_effects[effect_id] = effect
            print(f"[Player] Started effect (fallback): {name}")
            
        except Exception as e:
            print(f"[Player] Failed to start effect (fallback): {e}")

    def _stop_all_lighting_effects(self, go_home: bool = False):
        """Stop all active lighting effects.
        
        Args:
            go_home: If True, send fixtures to home position. Should only be True
                     when stopping for good (end of show), not when switching cues.
        """
        # Handle ArtNetOutput FIRST - suppress output immediately to prevent stale data
        # being sent during the gap between stopping and starting next cue
        try:
            from lighting_designer.artnet import get_artnet_output
            artnet_output = get_artnet_output()
            if artnet_output:
                if go_home:
                    # Final stop - clear buffers, send home positions, re-enable continuous output
                    artnet_output.blackout()
                    artnet_output.suppress_output = False
                    print("[Player] Cleared ArtNetOutput buffers and re-enabled output")
                else:
                    # Cue switching - SUPPRESS output immediately and clear buffers
                    # This prevents stale data from leaking during the gap
                    artnet_output.suppress_output = True
                    artnet_output.blackout()
                    print("[Player] Suppressed ArtNetOutput and cleared buffers for cue switch")
        except Exception as e:
            print(f"[Player] Could not handle ArtNetOutput: {e}")
        
        if not self._effect_engine:
            return
        
        try:
            # Stop effects - only go_home if explicitly requested (e.g., panic, end of show)
            # Don't blackout or go_home when switching cues - let next cue control lights
            self._effect_engine.stop_all_effects_htp(blackout=go_home, go_home=go_home)
            self._active_lighting_effects.clear()
            if go_home:
                print("[Player] Stopped all lighting effects and sent fixtures to home")
            else:
                print("[Player] Stopped all lighting effects")
        except Exception as e:
            print(f"[Player] Failed to stop all effects: {e}")

    def _send_blackout_packets(self):
        """Send direct Art-Net blackout packets when no effect engine is available."""
        try:
            project_data = getattr(self, '_lighting_project_data', None)
            if not project_data:
                return
            
            fixtures = project_data.get('fixtures', [])
            profiles = project_data.get('profiles', {})
            if not fixtures:
                return
            
            # Build DMX universe buffers
            universe_buffers = {}
            
            for fixture in fixtures:
                universe = fixture.get('universe', 1)
                start_address = fixture.get('address', fixture.get('start_address', 1)) - 1
                
                if universe not in universe_buffers:
                    universe_buffers[universe] = [0] * 512
                
                # Get profile and mode
                profile = fixture.get('profile', {})
                if not profile or not profile.get('modes'):
                    profile_id = fixture.get('profile_id', '')
                    if profile_id and profile_id in profiles:
                        profile = profiles[profile_id]
                
                mode_name = fixture.get('mode_name', '')
                channels = []
                for mode in profile.get('modes', []):
                    if mode.get('name') == mode_name:
                        channels = mode.get('channels', [])
                        break
                
                # Set all intensity channels to 0
                for ch_idx, channel in enumerate(channels):
                    dmx_addr = start_address + ch_idx
                    if dmx_addr < 0 or dmx_addr >= 512:
                        continue
                    
                    ch_type = channel.get('type', '').lower()
                    if ch_type in ('dimmer', 'master', 'intensity', 'shutter', 'strobe',
                                   'red', 'green', 'blue', 'white', 'amber', 'cool_white', 'warm_white'):
                        universe_buffers[universe][dmx_addr] = 0
                    elif ch_type == 'pan':
                        home_pan = fixture.get('home_pan')
                        if home_pan is not None:
                            universe_buffers[universe][dmx_addr] = home_pan
                    elif ch_type == 'tilt':
                        home_tilt = fixture.get('home_tilt')
                        if home_tilt is not None:
                            universe_buffers[universe][dmx_addr] = home_tilt
            
            # Send Art-Net packets
            sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            sock.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
            target_ip = self.settings.get('artnet_target', '255.255.255.255')
            
            for universe, dmx_data in universe_buffers.items():
                packet = bytearray(18 + 512)
                packet[0:8] = b'Art-Net\x00'
                packet[8:10] = (0x5000).to_bytes(2, 'little')
                packet[10:12] = (14).to_bytes(2, 'big')
                packet[12] = 0
                packet[13] = 0
                packet[14:16] = universe.to_bytes(2, 'little')
                packet[16:18] = (512).to_bytes(2, 'big')
                packet[18:530] = bytes(dmx_data)
                sock.sendto(bytes(packet), (target_ip, 6454))
            
            sock.close()
            print("[Player] Sent blackout packets directly")
        except Exception as e:
            print(f"[Player] Failed to send blackout packets: {e}")

    def _playback_loop(self, cue: Cue):
        """Background thread for timeline playback."""
        try:
            # Create UDP socket for Art-Net
            sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            sock.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
            sock.setblocking(False)
            
            # Get target address
            target_ip = self.settings.get('artnet_target', '255.255.255.255')
            target_port = 6454
            
            # Bind to interface if specified (skip for 0.0.0.0 as it's default)
            # Also skip binding when target is broadcast - Windows can't route broadcast
            # from a specifically bound interface
            interface = self.settings.get('network_interface', '')
            is_broadcast = target_ip == '255.255.255.255' or target_ip.endswith('.255')
            if interface and interface != '0.0.0.0' and not is_broadcast:
                try:
                    sock.bind((interface, 0))
                    print(f"[Playback] Bound to interface {interface}")
                except Exception as e:
                    print(f"[Playback] Warning: Could not bind to {interface}: {e}")
            elif is_broadcast and interface and interface != '0.0.0.0':
                print(f"[Playback] Skipping interface bind for broadcast target {target_ip}")
            
            print(f"[Playback] Art-Net target: {target_ip}:{target_port}")
            
            # Sort and prepare events - filter out disabled sessions
            session_enabled = getattr(self, '_session_enabled', {})
            def is_session_enabled(evt):
                sid = int(evt.get('session', 1))
                # Default to enabled if not specified
                return session_enabled.get(sid, True)
            
            sorted_events = sorted(
                [e for e in self.timeline_data if is_session_enabled(e)],
                key=lambda e: e.get('t', 0)
            )
            
            # Pre-decode all base64 payloads
            # Use session priority merging if enabled in the timeline's .meta file
            prepared_packets = []
            session_priority_enabled = getattr(self, '_session_priority_enabled', False)
            session_priorities = getattr(self, '_session_priorities', {})
            
            if session_priority_enabled and session_priorities:
                print(f"[Playback] Using session priority merging with priorities: {session_priorities}")
                prepared_packets = self._prepare_packets_with_session_priority(sorted_events, session_priorities)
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
            
            print(f"[Playback] Prepared {len(prepared_packets)} Art-Net packets from {len(sorted_events)} events")
            
            # Prepare MIDI markers for playback (filter out disabled markers)
            midi_events = []
            for marker in getattr(self, 'midi_markers', []):
                if not marker.get('enabled', True):
                    continue  # Skip disabled markers
                t = marker.get('t', 0)
                midi_events.append((t, marker))
            midi_events.sort(key=lambda x: x[0])
            midi_index = 0
            
            # Prepare OSC markers for playback (filter out disabled markers)
            osc_events = []
            for marker in getattr(self, 'osc_markers', []):
                if not marker.get('enabled', True):
                    continue  # Skip disabled markers
                t = marker.get('t', 0)
                osc_events.append((t, marker))
            osc_events.sort(key=lambda x: x[0])
            osc_index = 0
            
            # Prepare TTS markers for playback (filter out disabled markers)
            tts_events = []
            for marker in getattr(self, 'tts_markers', []):
                if not marker.get('enabled', True):
                    continue  # Skip disabled markers
                t = marker.get('t', 0)
                tts_events.append((t, marker))
            tts_events.sort(key=lambda x: x[0])
            tts_index = 0
            
            # Prepare SMPTE markers for playback (filter out disabled markers)
            smpte_events = []
            for marker in getattr(self, 'smpte_markers', []):
                if not marker.get('enabled', True):
                    continue  # Skip disabled markers
                t = marker.get('t', 0)
                smpte_events.append((t, marker))
            smpte_events.sort(key=lambda x: x[0])
            smpte_index = 0
            
            # Prepare lighting effects for playback
            lighting_start_events = []  # (time, effect_data_with_unique_id)
            lighting_end_events = []    # (time, unique_effect_id, end_behavior)
            for idx, effect in enumerate(getattr(self, 'lighting_effects', [])):
                if not effect.get('enabled', True):
                    continue  # Skip disabled effects
                t = effect.get('t', 0)
                duration = effect.get('duration', 0)
                preset_id = effect.get('preset_id', '') or effect.get('id', '')
                # Create unique effect ID using index (like Timeline Editor does)
                # This allows multiple timeline segments of the same preset to run independently
                unique_effect_id = f"{idx}_{preset_id}"
                # Add unique_id to effect dict for start handler
                effect_with_id = effect.copy()
                effect_with_id['_unique_effect_id'] = unique_effect_id
                lighting_start_events.append((t, effect_with_id))
                if duration > 0:
                    # Schedule end event based on end_behavior
                    end_behavior = effect.get('end_behavior', 'stop')
                    if end_behavior != 'continue':  # 'stop' or 'hold'
                        lighting_end_events.append((t + duration, unique_effect_id, end_behavior))
            lighting_start_events.sort(key=lambda x: x[0])
            lighting_end_events.sort(key=lambda x: x[0])
            lighting_start_index = 0
            lighting_end_index = 0
            
            # Log lighting effect preparation
            if lighting_start_events:
                print(f"[Playback] Prepared {len(lighting_start_events)} lighting effects, effect_engine={self._effect_engine is not None}")
            
            # Handle ArtNetOutput suppression based on cue type:
            # - Timeline cues WITH Art-Net data: SUPPRESS output (playback loop sends directly)
            # - Effects-only cues (no timeline packets): ENABLE output (effects use ArtNetOutput)
            artnet_output = None
            try:
                from lighting_designer.artnet import get_artnet_output
                artnet_output = get_artnet_output()
            except Exception as e:
                print(f"[Playback] Could not get ArtNetOutput: {e}")
            
            if prepared_packets and self._effect_engine:
                # Timeline with recorded Art-Net data - suppress continuous output
                # The playback loop will merge effect values and send via its own socket
                if artnet_output:
                    artnet_output.suppress_output = True
                    print(f"[Playback] Suppressed ArtNetOutput (timeline has {len(prepared_packets)} packets)")
            elif lighting_start_events and self._effect_engine and artnet_output:
                # Effects-only cue - ENABLE ArtNetOutput so effects can send
                artnet_output.suppress_output = False
                print(f"[Playback] Enabled ArtNetOutput for effects-only cue ({len(lighting_start_events)} effects)")
            
            # Start audio or video playback (at the start position)
            # Audio/video plays on both primary and backup for sync/monitoring
            start_pos = self._cue_start_position
            
            # Check if we have video (video has its own audio)
            if getattr(self, 'video_file', None) and getattr(self, 'media_type', 'audio') == 'video':
                try:
                    self._play_video(start_pos)
                except Exception as e:
                    print(f"Video playback error: {e}")
                # If an audio file is present, play it in parallel with video
                if self.audio_file and self.audio_player:
                    try:
                        print(f"[Playback] Loading audio file (parallel with video): {self.audio_file}")
                        load_result = self.audio_player.load(self.audio_file)
                        print(f"[Playback] Audio load result: {load_result}")
                        if load_result:
                            play_result = self.audio_player.play(start_position=start_pos)
                            print(f"[Playback] Audio play result: {play_result}, start_pos={start_pos}")
                        else:
                            print(f"[Playback] Failed to load audio file!")
                    except Exception as e:
                        print(f"Audio playback error: {e}")
                        import traceback
                        traceback.print_exc()
            elif self.audio_file and self.audio_player:
                # Audio-only playback
                try:
                    print(f"[Playback] Loading audio file: {self.audio_file}")
                    load_result = self.audio_player.load(self.audio_file)
                    print(f"[Playback] Audio load result: {load_result}")
                    if load_result:
                        play_result = self.audio_player.play(start_position=start_pos)
                        print(f"[Playback] Audio play result: {play_result}, start_pos={start_pos}")
                    else:
                        print(f"[Playback] Failed to load audio file!")
                except Exception as e:
                    print(f"Audio playback error: {e}")
                    import traceback
                    traceback.print_exc()
            else:
                print(f"[Playback] No audio: audio_file={self.audio_file}, audio_player={self.audio_player}")
            
            # Playback timing - adjust for start position
            # By subtracting start_pos, elapsed will equal start_pos at t=0
            self._playback_start_time = time.perf_counter() - start_pos
            
            # Find the first event index at or after start position
            event_index = 0
            for i, (t, u, packet) in enumerate(prepared_packets):
                if t >= start_pos:
                    event_index = i
                    break
            else:
                event_index = len(prepared_packets)
            
            # Skip marker indices to start position
            while midi_index < len(midi_events) and midi_events[midi_index][0] < start_pos:
                midi_index += 1
            while osc_index < len(osc_events) and osc_events[osc_index][0] < start_pos:
                osc_index += 1
            while tts_index < len(tts_events) and tts_events[tts_index][0] < start_pos:
                tts_index += 1
            while smpte_index < len(smpte_events) and smpte_events[smpte_index][0] < start_pos:
                smpte_index += 1
            while lighting_start_index < len(lighting_start_events) and lighting_start_events[lighting_start_index][0] < start_pos:
                lighting_start_index += 1
            while lighting_end_index < len(lighting_end_events) and lighting_end_events[lighting_end_index][0] < start_pos:
                lighting_end_index += 1
            
            # Media sync offset - use video latency when video is playing, audio latency otherwise
            if getattr(self, 'video_file', None) and getattr(self, 'media_type', 'audio') == 'video':
                media_offset = self.settings.get('dmx_video_sync_offset', 0.05)
            else:
                media_offset = self.settings.get('dmx_audio_sync_offset', 0.05)
            
            # Master intensity from cue (global is read dynamically in loop)
            cue_intensity = cue.intensity
            
            # Reset packet counter
            self._artnet_packet_count = 0
            
            # Playback loop - continue until all events are done
            all_done = False
            pause_start_time = None  # Track when pause started
            total_paused_time = 0.0  # Accumulate paused time
            max_video_position = 0.0  # Track highest position seen (to detect video end)
            while not self._stop_playback.is_set():
                # Handle pause state
                if getattr(self, '_is_paused', False):
                    if pause_start_time is None:
                        pause_start_time = time.perf_counter()
                    time.sleep(0.05)  # Sleep while paused to reduce CPU
                    continue
                else:
                    if pause_start_time is not None:
                        # Coming out of pause - add paused duration
                        total_paused_time += time.perf_counter() - pause_start_time
                        pause_start_time = None
                
                # For video playback, blend high-res timer with video position for smooth UI
                if getattr(self, '_video_player', None) and getattr(self, 'video_file', None):
                    video_pos = self._video_player.get_position()
                    video_is_playing = self._video_player.is_playing()
                    now = time.perf_counter()
                    # Use high-res timer for smooth UI, but snap to video_pos if seek or pause
                    if not hasattr(self, '_last_video_pos'):
                        self._last_video_pos = 0.0
                        self._last_video_timer = now
                    # Detect seek or jump (large diff)
                    if abs(video_pos - self._last_video_pos) > 0.2 and not video_is_playing:
                        # Only snap timer if a real seek/jump happened while NOT playing (e.g. user seeked)
                        elapsed = video_pos
                        self._playback_start_time = now - video_pos - total_paused_time
                    elif video_is_playing and video_pos > 0:
                        # Blend: advance by timer delta, but clamp to video_pos if timer drifts ahead
                        elapsed = now - self._playback_start_time - total_paused_time
                        if elapsed > video_pos + 0.1:
                            elapsed = video_pos
                    elif video_is_playing:
                        # Video is playing but position is 0 (starting up)
                        elapsed = now - self._playback_start_time - total_paused_time
                    else:
                        # Video not playing and position is 0 - check if video ended
                        if max_video_position > 1.0 and self.audio_duration > 0:
                            print(f"[Playback] Video ended (max_pos={max_video_position:.2f}, duration={self.audio_duration:.2f})")
                            elapsed = self.audio_duration + 0.1
                        else:
                            elapsed = now - self._playback_start_time - total_paused_time
                    # Update last video pos/timer
                    self._last_video_pos = video_pos
                    self._last_video_timer = now
                    # ALSO check if video stopped playing after we got good positions
                    if not video_is_playing and max_video_position > 1.0:
                        print(f"[Playback] Video stopped playing (max_pos={max_video_position:.2f}, is_playing=False)")
                        elapsed = self.audio_duration + 0.1
                else:
                    elapsed = time.perf_counter() - self._playback_start_time - total_paused_time
                self.playhead_pos = elapsed
                
                # Check if past duration (with 0.5s buffer after audio ends)
                if self.audio_duration > 0 and elapsed > self.audio_duration + 0.5:
                    print(f"[Playback] Breaking: elapsed ({elapsed:.2f}) > duration + 0.5 ({self.audio_duration + 0.5:.2f})")
                    break
                
                # Check if all events are done
                dmx_done = event_index >= len(prepared_packets)
                midi_done = midi_index >= len(midi_events)
                osc_done = osc_index >= len(osc_events)
                tts_done = tts_index >= len(tts_events)
                all_events_done = dmx_done and midi_done and osc_done and tts_done
                
                # Only stop when both events are done AND we've passed audio duration
                # This ensures we don't stop while audio is still playing
                if all_events_done and self.audio_duration > 0 and elapsed >= self.audio_duration:
                    print(f"[Playback] Breaking: all_events_done and elapsed ({elapsed:.2f}) >= duration ({self.audio_duration:.2f})")
                    break
                # If no audio duration but all events done, wait a small buffer then stop
                if all_events_done and self.audio_duration <= 0:
                    print(f"[Playback] Breaking: all_events_done and no audio duration")
                    break
                
                # Send DMX packets that are due
                while event_index < len(prepared_packets):
                    t, u, packet = prepared_packets[event_index]
                    
                    # Adjust for media offset (audio or video latency compensation)
                    send_time = t - media_offset
                    
                    if elapsed >= send_time:
                        # Get current intensity (read dynamically so fader changes take effect)
                        global_intensity = self.cuesheet.intensity_master if self.cuesheet else 1.0
                        intensity = cue_intensity * global_intensity
                        
                        # Start with the timeline packet data
                        dmx_data = bytearray(packet)
                        
                        # Merge lighting effect values using HTP (if effect engine is active)
                        if self._effect_engine and len(packet) > 18:
                            try:
                                effect_values = self._effect_engine.get_merged_dmx_values(u)
                                if effect_values:
                                    # Merge effect values into DMX data using HTP (highest takes precedence)
                                    for ch, effect_val in effect_values.items():
                                        if 1 <= ch <= 512:
                                            idx = 18 + ch - 1  # Art-Net header is 18 bytes, channels are 1-indexed
                                            if idx < len(dmx_data):
                                                timeline_val = dmx_data[idx]
                                                # HTP: use highest value
                                                dmx_data[idx] = max(timeline_val, effect_val)
                            except Exception as e:
                                pass  # Don't let effect errors stop playback
                        
                        # Apply master fader scaling ONLY to dimmer/shutter channels (not pan/tilt/color)
                        # Get registered dimmer/shutter channels from ArtNetOutput
                        if intensity < 1.0 and len(dmx_data) > 18:
                            try:
                                from lighting_designer.artnet import get_artnet_output
                                artnet_output = get_artnet_output()
                                dimmer_chs = artnet_output.dimmer_channels.get(u, set())
                                shutter_chs = artnet_output.shutter_channels.get(u, set())
                                channels_to_scale = dimmer_chs | shutter_chs
                                
                                if channels_to_scale:
                                    # Scale only dimmer/shutter channels
                                    for ch in channels_to_scale:
                                        idx = 18 + ch - 1  # Art-Net header is 18 bytes, channels are 1-indexed
                                        if 0 <= idx < len(dmx_data):
                                            dmx_data[idx] = int(dmx_data[idx] * intensity)
                                else:
                                    # No dimmer channels registered - scale all channels as fallback
                                    for i in range(18, len(dmx_data)):
                                        dmx_data[i] = int(dmx_data[i] * intensity)
                            except Exception:
                                # Fallback: scale all channels if can't get dimmer info
                                for i in range(18, len(dmx_data)):
                                    dmx_data[i] = int(dmx_data[i] * intensity)
                        
                        packet = bytes(dmx_data)
                        
                        # Only send if outputs are enabled (redundancy check)
                        if self._is_output_enabled() and not getattr(self, '_artnet_network_error', False):
                            try:
                                sock.sendto(packet, (target_ip, target_port))
                                # Track activity
                                self._artnet_packet_count += 1
                                self._last_artnet_universe = u
                                # Debug first few packets
                                if self._artnet_packet_count <= 3:
                                    print(f"[Playback] Sent packet {self._artnet_packet_count}: universe={u}, len={len(packet)}, target={target_ip}:{target_port}")
                            except OSError as e:
                                # WinError 10051 = network unreachable (no network connected)
                                # WinError 10065 = host unreachable
                                if e.winerror in (10051, 10065):
                                    if not getattr(self, '_artnet_network_error', False):
                                        self._artnet_network_error = True
                                        print(f"[Playback] Network unreachable - Art-Net disabled. Check network connection.")
                                        # Schedule UI warning (only once)
                                        self.root.after(0, lambda: self._show_network_warning(target_ip))
                                else:
                                    print(f"[Playback] Send error: {e}")
                            except Exception as e:
                                print(f"[Playback] Send error: {e}")
                        else:
                            # Debug: outputs disabled
                            if event_index == 0:
                                if getattr(self, '_artnet_network_error', False):
                                    print(f"[Playback] Art-Net disabled due to network error")
                                else:
                                    print(f"[Playback] Outputs disabled by redundancy settings")
                        
                        event_index += 1
                    else:
                        break
                
                # Send MIDI events that are due
                while midi_index < len(midi_events):
                    t, marker = midi_events[midi_index]
                    if elapsed >= t:
                        if self._is_output_enabled():
                            self._send_midi_marker(marker)
                        midi_index += 1
                    else:
                        break
                
                # Send OSC events that are due
                while osc_index < len(osc_events):
                    t, marker = osc_events[osc_index]
                    if elapsed >= t:
                        if self._is_output_enabled():
                            self._send_osc_marker(marker)
                        osc_index += 1
                    else:
                        break
                
                # Play TTS events that are due
                while tts_index < len(tts_events):
                    t, marker = tts_events[tts_index]
                    if elapsed >= t:
                        if self._is_output_enabled():
                            self._play_tts_marker(marker)
                        tts_index += 1
                    else:
                        break
                
                # End lighting effects that are due - process BEFORE starts
                # so that home positions are sent when there's a gap between effects
                while lighting_end_index < len(lighting_end_events):
                    t, unique_effect_id, end_behavior = lighting_end_events[lighting_end_index]
                    if elapsed >= t:
                        if self._effect_engine:
                            # Stop the effect - let _stop_lighting_effect decide whether to go home
                            # based on whether other effects are actually active in _active_lighting_effects
                            self._stop_lighting_effect(unique_effect_id, end_behavior, skip_blackout=False)
                        lighting_end_index += 1
                    else:
                        break
                
                # Start lighting effects that are due - process AFTER ends
                while lighting_start_index < len(lighting_start_events):
                    t, effect = lighting_start_events[lighting_start_index]
                    if elapsed >= t:
                        if self._is_output_enabled() and self._effect_engine:
                            self._start_lighting_effect(effect)
                        elif not self._effect_engine:
                            print(f"[Playback] Skipping effect at t={t} - no effect engine")
                        lighting_start_index += 1
                    else:
                        break
                
                # Small sleep to prevent CPU spin
                time.sleep(0.001)
            
            # Playback loop ended - log why
            print(f"[Playback] Loop ended: _stop_playback.is_set()={self._stop_playback.is_set()}, elapsed={self.playhead_pos:.2f}, duration={self.audio_duration:.2f}")
            
            # Playback complete
            sock.close()
            
            # Stop all lighting effects and send fixtures home (cue is finished)
            self._stop_all_lighting_effects(go_home=True)
            
            # Fire end outputs on main thread
            if not self._stop_playback.is_set():
                print(f"[Playback] Calling _on_playback_complete for cue {cue.number}")
                self.root.after(0, lambda: self._on_playback_complete(cue))
            else:
                print(f"[Playback] NOT calling _on_playback_complete - stop was requested")
                
        except Exception as e:
            print(f"Playback error: {e}")
            # Stop effects and send fixtures home on error too
            self._stop_all_lighting_effects(go_home=True)
            self.root.after(0, lambda: self._on_playback_error(str(e)))
    
    def _update_playback_ui(self):
        """Update UI during playback."""
        if not self.is_playing:
            return
        
        # Update progress bar
        if self.audio_duration > 0:
            progress = (self.playhead_pos / self.audio_duration) * 100
            self.progress_bar['value'] = min(progress, 100)
            
            # Update time labels
            current = format_time_display(self.playhead_pos)
            total = format_time_display(self.audio_duration)
            remaining = format_time_display(max(0, self.audio_duration - self.playhead_pos))
            self.time_label.configure(text=current)
            self.time_total_label.configure(text=f"/ {total}")
            self.time_remaining_label.configure(text=f"-{remaining}")
            
            # Update timecode display
            tc = Timecode.from_seconds(self.playhead_pos)
            self.timecode_label.configure(text=str(tc))
        
        # Update marker playback states (shows current position in expanded markers)
        if hasattr(self, 'current_cue_index') and self.current_cue_index >= 0:
            self._update_marker_playback_state(self.current_cue_index, self.playhead_pos)
        
        # Update I/O activity display
        if self._last_artnet_universe >= 0:
            self.artnet_activity_label.configure(
                text=f"Univ {self._last_artnet_universe} → {self.settings.get('artnet_target', '255.255.255.255')}",
                fg=self.theme.success
            )
        self.packet_counter_label.configure(text=f"{self._artnet_packet_count:,}")
        self.osc_activity_label.configure(text=self._last_osc_message)
        self.midi_activity_label.configure(text=self._last_midi_message)
        
        # Schedule next update (33ms = ~30 FPS for smooth timecode display)
        if self.is_playing:
            self.root.after(33, self._update_playback_ui)
    
    def _on_playback_complete(self, cue: Cue):
        """Called when playback finishes naturally."""
        print(f"[Player] _on_playback_complete called for cue {cue.number}, current_cue_index={self.current_cue_index}")
        self.is_playing = False
        self.current_state_label.configure(text="COMPLETE", fg=self.theme.success)
        self._update_cue_state_in_list(self.current_cue_index, "COMPLETE")
        self.progress_bar['value'] = 100
        
        # Fire end outputs
        self._fire_cue_outputs(cue, "end")
        
        # Auto-collapse completed cue to keep list clean
        completed_cue_index = self.current_cue_index
        self._collapse_completed_cue(completed_cue_index)
        
        # Auto-advance to next cue
        # Check global auto-advance setting OR per-cue auto-follow
        auto_advance = self.settings.get('auto_advance', True)  # Default to True
        cue_count = len(self.cuesheet.cues) if self.cuesheet else 0
        print(f"[Player] Auto-advance check: auto_advance={auto_advance}, cue.auto_follow={cue.auto_follow}, cue_count={cue_count}")
        if (auto_advance or cue.auto_follow) and self.cuesheet:
            next_index = self.current_cue_index + 1
            print(f"[Player] next_index={next_index}, cue_count={cue_count}")
            if next_index < len(self.cuesheet.cues):
                next_cue = Cue.from_dict(self.cuesheet.cues[next_index])
                delay_ms = int(cue.auto_follow_delay * 1000) if cue.auto_follow else 500  # 500ms default delay
                print(f"[Player] Auto-advancing to cue {next_index} ('{next_cue.number}') in {delay_ms}ms")
                self.root.after(delay_ms, lambda idx=next_index: self._play_cue(idx))
            else:
                print("[Player] Playback complete - no more cues")
                self._reset_standby_to_first_cue()
        else:
            # Auto-advance is OFF - move standby to next cue so GO plays next item
            print("[Player] Auto-advance is OFF, moving standby to next cue")
            if self.cuesheet:
                next_index = self.current_cue_index + 1
                if next_index < len(self.cuesheet.cues):
                    next_item = f"cue_{next_index}"
                    self._standby_item = next_item
                    self.cue_tree.selection_set(next_item)
                    self.cue_tree.focus(next_item)
                    self.cue_tree.see(next_item)
                    print(f"[Player] Standby moved to cue {next_index} (GO to play)")
                else:
                    self._reset_standby_to_first_cue()
    
    def _collapse_completed_cue(self, cue_index: int):
        """Collapse a completed cue in the tree to keep the list tidy."""
        try:
            cue_id = f"cue_{cue_index}"
            if self.cue_tree.exists(cue_id):
                self.cue_tree.item(cue_id, open=False)
        except Exception:
            pass
    
    def _on_playback_error(self, error: str):
        """Called when playback encounters an error."""
        self.is_playing = False
        self.current_state_label.configure(text="ERROR", fg=self.theme.error)
        self._update_cue_state_in_list(self.current_cue_index, "ERROR")
        messagebox.showerror("Playback Error", error)
    
    def _fire_cue_outputs(self, cue: Cue, when: str):
        """Fire output actions for a cue."""
        for output_dict in cue.outputs:
            output = output_dict
            if output.get('when') != when or not output.get('enabled', True):
                continue
            
            output_type = output.get('type', '')
            
            if output_type == 'osc' and self.osc_client:
                try:
                    addr = output.get('osc_address', '/')
                    osc_args = output.get('osc_args', [])
                    osc_ip = output.get('osc_ip', '127.0.0.1')
                    osc_port = output.get('osc_port', 8000)
                    # send(ip, port, address, *args)
                    if isinstance(osc_args, list):
                        self.osc_client.send(osc_ip, osc_port, addr, *osc_args)
                    else:
                        self.osc_client.send(osc_ip, osc_port, addr, osc_args)
                    # Track OSC activity
                    self._last_osc_message = f"{addr} {osc_args}"
                except Exception as e:
                    print(f"OSC output error: {e}")
            
            elif output_type in ('midi_note', 'midi_cc') and self.midi_sender:
                try:
                    channel = output.get('midi_channel', 0)
                    if output_type == 'midi_note':
                        note = output.get('midi_note', 60)
                        vel = output.get('midi_velocity', 100)
                        self.midi_sender.send_note_on(channel, note, vel)
                        # Track MIDI activity
                        self._last_midi_message = f"Note {note} vel={vel} ch={channel+1}"
                    elif output_type == 'midi_cc':
                        cc = output.get('midi_cc', 0)
                        val = output.get('midi_cc_value', 127)
                        self.midi_sender.send_cc(channel, cc, val)
                        # Track MIDI activity
                        self._last_midi_message = f"CC {cc}={val} ch={channel+1}"
                except Exception:
                    pass
    
    def _send_midi_marker(self, marker: dict):
        """Send a MIDI marker during playback."""
        if not self.midi_sender:
            return
        
        try:
            msg_type = marker.get('type', 'note')
            channel = marker.get('channel', 0)
            
            if msg_type == 'note':
                note = marker.get('note', 60)
                velocity = marker.get('velocity', 100)
                self.midi_sender.send_note_on(channel, note, velocity)
                self._last_midi_message = f"Note {note} vel={velocity} ch={channel+1}"
            elif msg_type == 'cc':
                cc = marker.get('cc', 0)
                value = marker.get('value', 127)
                self.midi_sender.send_cc(channel, cc, value)
                self._last_midi_message = f"CC {cc}={value} ch={channel+1}"
            elif msg_type == 'program':
                program = marker.get('program', 0)
                self.midi_sender.send_program_change(channel, program)
                self._last_midi_message = f"PC {program} ch={channel+1}"
        except Exception as e:
            print(f"MIDI marker error: {e}")
    
    def _send_osc_marker(self, marker: dict):
        """Send an OSC marker during playback."""
        if not self.osc_client:
            return
        
        try:
            address = marker.get('address', '/')
            osc_args = marker.get('args', [])
            ip = marker.get('ip', '127.0.0.1')
            port = marker.get('port', 8000)
            
            # send(ip, port, address, *args)
            if isinstance(osc_args, list):
                self.osc_client.send(ip, port, address, *osc_args)
            else:
                self.osc_client.send(ip, port, address, osc_args)
            self._last_osc_message = f"{address} {osc_args}"
        except Exception as e:
            print(f"OSC marker error: {e}")
    
    def _play_tts_marker(self, marker: dict):
        """Play a TTS marker during playback."""
        try:
            import soundfile as sf
            import sounddevice as sd
        except ImportError:
            print("TTS playback skipped: soundfile/sounddevice not available")
            return
        
        # Get cached audio file
        wav_file = marker.get('cached_file')
        if not wav_file or not os.path.exists(wav_file):
            # Try to synthesize if we have pyttsx3
            text = marker.get('text', '')
            if not text:
                return
            
            try:
                import pyttsx3
                cache_dir = os.path.join(os.path.dirname(__file__), '..', 'audio_cache')
                os.makedirs(cache_dir, exist_ok=True)
                fname = f"tts_player_{int(time.time()*1000)}.wav"
                wav_file = os.path.join(cache_dir, fname)
                
                engine = pyttsx3.init()
                engine.save_to_file(text, wav_file)
                engine.runAndWait()
                marker['cached_file'] = wav_file
            except Exception as e:
                print(f"TTS synthesis error: {e}")
                return
        
        # Play the audio file on a separate thread to avoid blocking
        def play_audio():
            try:
                data, sr = sf.read(wav_file, dtype='float32')
                
                # Get device from marker or settings
                device = marker.get('device')
                dev_idx = None
                
                if isinstance(device, str) and device.startswith('['):
                    try:
                        end = device.find(']')
                        dev_idx = int(device[1:end])
                    except:
                        pass
                elif isinstance(device, int):
                    dev_idx = device
                
                # Play audio
                sd.play(data, sr, device=dev_idx)
                sd.wait()  # Wait until playback is done
            except Exception as e:
                print(f"TTS playback error: {e}")
        
        # Start playback in background thread
        threading.Thread(target=play_audio, daemon=True).start()
    
    def _update_next_cue_display(self, cue: Cue):
        """Update the next cue display."""
        self.next_cue_label.configure(text=f"{cue.number} - {cue.name}")
    
    def _on_intensity_change(self, value):
        """Handle intensity slider change."""
        intensity = int(float(value))
        self.intensity_label.configure(text=f"{intensity}%")
        # Update cuesheet.intensity_master so playback uses the fader
        if self.cuesheet:
            self.cuesheet.intensity_master = intensity / 100.0
        # Update ArtNetOutput master_level so effects-only cues also respect the fader
        try:
            from lighting_designer.artnet import get_artnet_output
            artnet_output = get_artnet_output()
            artnet_output.master_level = intensity / 100.0
        except Exception:
            pass
        # Persist master fader level
        self.settings['master_fader_level'] = intensity
        self.settings.save()
    
    def _set_master_level(self, value: int):
        """Set master fader level (0-100) - used by web remote."""
        value = max(0, min(100, int(value)))
        self.intensity_var.set(value)
        self.intensity_label.configure(text=f"{value}%")
        if self.cuesheet:
            self.cuesheet.intensity_master = value / 100.0
        # Update ArtNetOutput master_level so effects-only cues also respect the fader
        try:
            from lighting_designer.artnet import get_artnet_output
            artnet_output = get_artnet_output()
            artnet_output.master_level = value / 100.0
        except Exception:
            pass
    
    def _on_sub_intensity_change(self, value):
        """Handle audio volume fader change."""
        volume = int(float(value))
        self.sub_intensity_label.configure(text=f"{volume}%")
        
        # Set audio player volume
        if self.audio_player:
            self.audio_player.set_volume(volume / 100.0)
        # Also control video player volume if available
        # Note: video_player.set_volume expects 0-100, not 0.0-1.0
        if self._video_player:
            try:
                self._video_player.set_volume(volume)
            except Exception:
                pass
        # Persist audio fader level
        self.settings['audio_fader_level'] = volume
        self.settings.save()
    
    def _apply_initial_fader_values(self):
        """Apply stored fader values to audio/video systems on startup.
        
        The slider widgets don't fire their callbacks when initialized with a value,
        so we need to manually apply the stored master and audio fader levels.
        """
        # Apply master fader to ArtNetOutput
        master_level = self.intensity_var.get()
        try:
            from lighting_designer.artnet import get_artnet_output
            artnet_output = get_artnet_output()
            artnet_output.master_level = master_level / 100.0
            print(f"[Player] Applied initial master fader: {master_level}%")
        except Exception as e:
            print(f"[Player] Could not apply initial master fader: {e}")
        
        # Apply audio fader to audio player
        audio_level = self.sub_intensity_var.get()
        if self.audio_player:
            self.audio_player.set_volume(audio_level / 100.0)
            print(f"[Player] Applied initial audio fader: {audio_level}%")
        
        # Apply audio fader to video player (video_player expects 0-100)
        if self._video_player:
            try:
                self._video_player.set_volume(audio_level)
                print(f"[Player] Applied initial video volume: {audio_level}%")
            except Exception:
                pass
    
    def _toggle_blackout(self):
        """Toggle blackout (master to 0 or restore)."""
        current = self.intensity_var.get()
        if current > 0:
            # Save current and set to 0
            self._pre_blackout_level = current
            self._set_master_level(0)
        else:
            # Restore previous level
            restore_to = getattr(self, '_pre_blackout_level', 100)
            self._set_master_level(restore_to)

    def _show_mute_context_menu(self, event):
        """Right-click MUTE (immediate toggle, bypasses hold-to-confirm)."""
        self._toggle_mute()
        return "break"

    def _reset_standby_to_first_cue(self):
        """Move standby selection to cue 0 (if available) and clear played state."""
        if not self.cuesheet or not getattr(self.cuesheet, 'cues', None):
            return
        first_item = "cue_0"
        self._standby_item = first_item
        # Clear played cues since we're cycling back to the beginning
        self._played_cues.clear()
        # Reset current cue index since nothing is playing
        self.current_cue_index = -1
        
        # Reset ALL cue states to STANDBY in the treeview
        for i in range(len(self.cuesheet.cues)):
            try:
                item_id = f"cue_{i}"
                if self.cue_tree.exists(item_id):
                    current_values = list(self.cue_tree.item(item_id, "values"))
                    current_values[0] = "STANDBY"  # State column is index 0
                    self.cue_tree.item(item_id, values=current_values)
            except Exception:
                pass
        
        try:
            self.cue_tree.selection_set(first_item)
            self.cue_tree.focus(first_item)
            self.cue_tree.see(first_item)
        except Exception:
            pass
        # Update visual indicators to show first cue as standby
        self._update_next_cue_indicator()

    def _on_mute_press(self, event):
        """Handle mouse press on Mute button - starts 2 second timer."""
        self._mute_press_start_time = time.time()
        self._update_mute_hold_progress()
    
    def _update_mute_hold_progress(self):
        """Update mute button to show hold progress."""
        if self._mute_press_start_time is None:
            return
        
        elapsed = time.time() - self._mute_press_start_time
        remaining = 2.0 - elapsed
        
        if remaining <= 0:
            # 2 seconds reached - toggle mute
            self._mute_press_start_time = None
            self._toggle_mute()
            return
        
        # Update button to show progress
        progress_text = f"Hold {remaining:.1f}s..."
        self.mute_btn.configure(text=progress_text, bg="#7B1FA2")
        
        # Schedule next update
        self._mute_hold_job = self.root.after(100, self._update_mute_hold_progress)
    
    def _on_mute_release(self, event):
        """Handle mouse release on Mute button - cancels if not held long enough."""
        self._mute_press_start_time = None
        if self._mute_hold_job:
            self.root.after_cancel(self._mute_hold_job)
            self._mute_hold_job = None
        
        # Restore button appearance to current state
        self._apply_mute_state()
    
    def _toggle_mute(self):
        """Toggle audio mute state."""
        self._audio_muted = not self._audio_muted
        self._apply_mute_state()
    
    def _set_muted(self, muted: bool):
        """Set audio mute state programmatically (from redundancy system)."""
        if self._audio_muted == muted:
            return  # No change needed
        self._audio_muted = muted
        self._apply_mute_state()
    
    def _apply_mute_state(self):
        """Apply current mute state to audio player and UI."""
        if self.audio_player:
            self.audio_player.set_muted(self._audio_muted)
        
        # Update button appearance
        if self._audio_muted:
            self.mute_btn.configure(text="🔇\nMUTED", bg="#ff5722", fg="#ffffff",
                                    activebackground="#e64a19")
        else:
            self.mute_btn.configure(text="🔊\nMUTE", bg="#505050", fg="#ffffff",
                                    activebackground="#606060")
        
        status = "MUTED" if self._audio_muted else "UNMUTED"
        print(f"[Audio] {status}")

    # ========== Video Playback ==========
    
    # ---------- Monitor hotplug detection ----------

    def _get_monitor_count(self) -> int:
        """Return the number of connected monitors (cached-friendly)."""
        try:
            from shared.video_player import get_monitors
            return len(get_monitors())
        except Exception:
            return 1

    def _has_secondary_monitor(self) -> bool:
        """True when at least two monitors are connected."""
        return self._get_monitor_count() >= 2

    def _start_monitor_hotplug_poll(self):
        """Poll every 3 seconds for monitor connect / disconnect."""
        self._last_monitor_count = self._get_monitor_count()
        self._monitor_poll_after_id = self.root.after(3000, self._poll_monitor_change)

    def _poll_monitor_change(self):
        """Check if the monitor count changed and react."""
        try:
            current = self._get_monitor_count()
            if current != self._last_monitor_count:
                prev = self._last_monitor_count
                self._last_monitor_count = current
                print(f"[Video] Monitor change detected: {prev} -> {current}")

                if current >= 2 and prev < 2:
                    # Second monitor connected — open fullscreen window
                    self._on_secondary_monitor_connected()
                elif current < 2 and prev >= 2:
                    # Second monitor disconnected — tear down fullscreen
                    self._on_secondary_monitor_disconnected()
        except Exception as e:
            print(f"[Video] Monitor poll error: {e}")

        # Re-schedule
        self._monitor_poll_after_id = self.root.after(3000, self._poll_monitor_change)

    def _on_secondary_monitor_connected(self):
        """A secondary monitor just appeared — create the fullscreen window."""
        print("[Video] Secondary monitor connected — creating fullscreen window")
        self._create_startup_fullscreen_window()

    def _on_secondary_monitor_disconnected(self):
        """The secondary monitor was removed — tear down fullscreen."""
        print("[Video] Secondary monitor disconnected — closing fullscreen window")
        if self._video_player and self._video_player.has_fullscreen_window():
            try:
                self._video_player.close_persistent_fullscreen()
            except Exception as e:
                print(f"[Video] Error closing fullscreen: {e}")

    # ---------- Startup / persistent fullscreen ----------

    def _create_startup_fullscreen_window(self):
        """Create a black fullscreen window on the secondary monitor at app startup.
        
        This blanks the video output monitor immediately when the Player launches,
        so it's ready for video playback without showing the desktop.
        Skipped when only one monitor is connected to avoid covering the player UI.
        """
        if not HAS_VIDEO:
            return
        
        # Check if fullscreen is enabled
        if not self._video_enabled or not self._video_fullscreen_on_play:
            return
        
        try:
            from shared.video_player import get_monitors
            monitors = get_monitors()
            
            # Never open fullscreen when there is only one monitor — it would
            # cover the player application itself.
            if len(monitors) < 2:
                print("[Video] Only one monitor detected — skipping fullscreen window")
                return
            
            if self._video_output_monitor >= len(monitors):
                print(f"[Video] Cannot create startup fullscreen - monitor {self._video_output_monitor} not available")
                return
            
            # Initialize video player if needed
            if not self._video_player:
                self._init_video_player()
            
            if not self._video_player:
                return
            
            # Set target monitor and create the fullscreen window
            self._video_player.set_fullscreen_monitor(self._video_output_monitor)
            
            if not self._video_player.has_fullscreen_window():
                self._video_player.create_persistent_fullscreen(self.root)
                print(f"[Video] Startup: Created black fullscreen window on monitor {self._video_output_monitor}")
            
        except Exception as e:
            print(f"[Video] Startup fullscreen creation failed: {e}")
            import traceback
            traceback.print_exc()
    
    def _init_video_player(self):
        """Initialize the video player if available."""
        if not HAS_VIDEO:
            print("[Video] Video support not available (python-vlc not installed)")
            return
        
        if self._video_player:
            return  # Already initialized
        
        try:
            self._video_player = VideoPlayer()
            print("[Video] Video player initialized")
        except Exception as e:
            print(f"[Video] Failed to initialize video player: {e}")
            self._video_player = None
    
    def _prepare_video_player(self):
        """Prepare video player after video file is set (like editor does at load time).
        
        This sets up the video player, loads the video, and creates the fullscreen
        window if configured. This should be called when loading a cue with video.
        """
        if not HAS_VIDEO or not self._video_enabled:
            return
        
        if not self.video_file or not os.path.exists(self.video_file):
            return
        
        # Initialize player if needed
        if not self._video_player:
            self._init_video_player()
        
        if not self._video_player:
            return
        
        try:
            # Load video (loads into both preview and fullscreen players)
            if not self._video_player.load(self.video_file):
                print(f"[Video] Failed to load video: {self.video_file}")
                return
            
            print(f"[Video] Video loaded: {self.video_file}")
            
            # Set video output monitor
            self._video_player.set_fullscreen_monitor(self._video_output_monitor)
            
            # Create persistent fullscreen window if enabled (stays black until playback).
            # Only when a secondary monitor is connected — avoid covering the player UI.
            if self._video_fullscreen_on_play:
                monitors = get_monitors()
                if len(monitors) >= 2 and self._video_output_monitor < len(monitors):
                    if not self._video_player.has_fullscreen_window():
                        self._video_player.create_persistent_fullscreen(self.root)
                        print(f"[Video] Persistent fullscreen window created on monitor {self._video_output_monitor}")
            
            # Show video preview window if enabled
            if self._video_show_preview:
                self._show_video_preview()
                
        except Exception as e:
            import traceback
            print(f"[Video] Prepare error: {e}")
            traceback.print_exc()
    
    def _play_video(self, start_pos: float = 0.0):
        """Start video playback.
        
        Args:
            start_pos: Start position in seconds
        """
        if not HAS_VIDEO or not self._video_enabled:
            return
        
        if not self.video_file or not os.path.exists(self.video_file):
            return
        
        # Initialize player if needed
        if not self._video_player:
            self._init_video_player()
        
        if not self._video_player:
            return
        
        try:
            # ALWAYS stop any existing playback first to prevent double audio
            if self._video_player.is_playing():
                print("[Video] Stopping existing playback before restart")
                self._video_player.stop()
                import time as time_module
                time_module.sleep(0.05)  # Small delay for VLC to fully stop
            
            # Load video FIRST (loads into both preview and fullscreen players)
            if not self._video_player.is_loaded() or self._video_player.get_file_path() != self.video_file:
                self._video_player.load(self.video_file)
            
            # Set up fullscreen output BEFORE play (same as editor)
            # Only use fullscreen when a secondary monitor is available.
            if self._video_fullscreen_on_play:
                monitors = get_monitors()
                print(f"[Video] Fullscreen setup: monitor={self._video_output_monitor}, available={len(monitors)}")
                if len(monitors) >= 2 and self._video_output_monitor < len(monitors):
                    # Set target monitor
                    self._video_player.set_fullscreen_monitor(self._video_output_monitor)
                    
                    # Create persistent fullscreen window (stays black until HWND is set)
                    if not self._video_player.has_fullscreen_window():
                        self._video_player.create_persistent_fullscreen(self.root)
                    
                    # Activate fullscreen output - sets HWND on fullscreen player
                    self._video_player.activate_fullscreen_output()
                    print("[Video] Fullscreen output activated")
                elif len(monitors) < 2:
                    print("[Video] Only one monitor — skipping fullscreen output")
            
            # Create/show preview window if enabled (sets preview HWND)
            if self._video_show_preview:
                self._show_video_preview()
                # Force the window to be drawn and get its HWND before play()
                if self._video_preview_window and self._video_preview_frame:
                    self._video_preview_window.update_idletasks()
                    self._video_preview_window.update()
                    # Manually trigger HWND setup if not done yet
                    self._video_preview_frame.enable_preview()
            
            # Seek to start position (seeks both players)
            if start_pos > 0.1:
                self._video_player.seek(start_pos)

            # Start NDI output BEFORE play() so _ndi_sync_play fires inside play()
            if self.settings.get('ndi_enabled', False) and not self._video_player.ndi_active:
                self._start_ndi_output()

            # Play (starts both preview and fullscreen players if output_mode is 'both')
            self._video_player.play()
            print(f"[Video] Started playback: {os.path.basename(self.video_file)} at {start_pos:.2f}s")
            
        except Exception as e:
            import traceback
            print(f"[Video] Playback error: {e}")
            traceback.print_exc()
    
    def _stop_video(self):
        """Stop video playback."""
        if not self._video_player:
            return
        
        try:
            # Stop video player (stops both preview and fullscreen players)
            self._video_player.stop()
            # Deactivate fullscreen output (keeps window but shows black)
            if self._video_player.has_fullscreen_window():
                self._video_player.deactivate_fullscreen_output()
            print("[Video] Stopped")
        except Exception as e:
            print(f"[Video] Stop error: {e}")
    
    def _show_video_preview(self):
        """Show or create the video preview window."""
        if not self._video_player or not VideoPreviewFrame:
            return
        
        # Create preview window if not exists
        if not self._video_preview_window or not self._video_preview_window.winfo_exists():
            self._video_preview_window = tk.Toplevel(self.root)
            self._video_preview_window.title("Video Preview")
            self._video_preview_window.geometry("426x240")  # 16:9 aspect
            self._video_preview_window.configure(bg='black')
            self._video_preview_window.resizable(True, True)
            
            # Keep window on top but don't take focus
            self._video_preview_window.attributes('-topmost', True)
            
            # Track visibility state explicitly
            self._video_preview_visible = True
            
            # Create preview frame - HWND will be set automatically on <Map> event
            self._video_preview_frame = VideoPreviewFrame(
                self._video_preview_window, 
                self._video_player,
                width=426, height=240
            )
            self._video_preview_frame.pack(fill='both', expand=True)
            
            # Handle close - just hide, don't destroy, and update menu checkbox
            def on_close():
                self._video_preview_window.withdraw()
                self._video_preview_visible = False
                self._video_show_preview = False
                # Update the menu checkbox
                if hasattr(self, '_video_preview_var'):
                    self._video_preview_var.set(False)
            self._video_preview_window.protocol("WM_DELETE_WINDOW", on_close)
            
            # Bind Escape key to close
            self._video_preview_window.bind("<Escape>", lambda e: on_close())
            
            # Return focus to main window after preview is created
            self.root.after(100, lambda: self.root.focus_force())
            
            print("[Video] Preview window created")
        else:
            self._video_preview_window.deiconify()
            self._video_preview_visible = True

    def _pause_video(self):
        """Pause video playback."""
        if not self._video_player:
            return
        
        try:
            self._video_player.pause()
            print("[Video] Paused")
        except Exception as e:
            print(f"[Video] Pause error: {e}")
    
    def _resume_video(self):
        """Resume video playback."""
        if not self._video_player:
            return
        
        try:
            self._video_player.play()
            print("[Video] Resumed")
        except Exception as e:
            print(f"[Video] Resume error: {e}")
    
    def _seek_video(self, position: float):
        """Seek video to position.
        
        Args:
            position: Position in seconds
        """
        if not self._video_player:
            return
        
        try:
            self._video_player.seek(position)
            print(f"[Video] Seeked to {position:.2f}s")
        except Exception as e:
            print(f"[Video] Seek error: {e}")

    # --- NDI Video Output ---

    def _start_ndi_output(self):
        """Start NDI output from the video player."""
        if not self._video_player:
            print("[NDI] No video player – skipping start")
            return
        try:
            from shared.ndi_output import NDI_AVAILABLE
            if not NDI_AVAILABLE:
                print("[NDI] Runtime not available")
                return

            name = self.settings.get('ndi_source_name', 'TimelinePlayer')
            res = self.settings.get('ndi_resolution', '1280x720')
            try:
                w, h = (int(x) for x in res.split('x'))
            except Exception:
                w, h = 1280, 720

            self._video_player.start_ndi(source_name=name, width=w, height=h)
            print(f"[NDI] Started – {name} @ {w}x{h}")
        except Exception as e:
            print(f"[NDI] Start error: {e}")

    def _stop_ndi_output(self):
        """Stop NDI output."""
        if not self._video_player:
            return
        try:
            self._video_player.stop_ndi()
            print("[NDI] Stopped")
        except Exception as e:
            print(f"[NDI] Stop error: {e}")

    def _toggle_auto_advance(self):
        """Toggle global auto-advance setting."""
        enabled = self._auto_advance_var.get()
        self.settings['auto_advance'] = enabled
        self._save_settings()
        self.logger.info(f"Auto-advance {'enabled' if enabled else 'disabled'}")
    
    # ========== Settings Dialogs ==========
    
    def _show_network_warning(self, target_ip: str):
        """Show a warning when network is unreachable."""
        from tkinter import messagebox
        messagebox.showwarning(
            "Network Unreachable",
            f"Cannot send Art-Net data to {target_ip}.\n\n"
            "The network is unreachable. This may mean:\n"
            "• No network cable is connected\n"
            "• WiFi is disconnected\n"
            "• The target IP address is incorrect\n\n"
            "Playback will continue, but Art-Net output is disabled.\n"
            "Check your network connection and restart playback."
        )
    
    def _show_network_settings(self):
        """Show network settings dialog."""
        dialog = tk.Toplevel(self.root)
        dialog.title("Network Settings")
        dialog.geometry("450x250")
        dialog.transient(self.root)
        dialog.grab_set()
        dialog.configure(bg=self._c_bg)
        self._center_dialog_on_parent(dialog)
        
        frame = tk.Frame(dialog, bg=self._c_bg, padx=20, pady=20)
        frame.pack(fill="both", expand=True)
        
        # Get available network interfaces
        interfaces = get_network_interfaces()
        
        # Art-Net Target
        tk.Label(frame, text="Art-Net Target IP:", bg=self._c_bg, fg=self._c_fg).grid(
            row=0, column=0, sticky="w", pady=10)
        target_var = tk.StringVar(value=self.settings.get('artnet_target', '255.255.255.255'))
        target_combo = ttk.Combobox(frame, textvariable=target_var, width=22,
                                     values=['255.255.255.255'] + interfaces[1:])  # Broadcast + interfaces
        target_combo.grid(row=0, column=1, sticky="w", pady=10)
        
        tk.Label(frame, text="(255.255.255.255 = broadcast)", bg=self._c_bg,
                 fg=self.theme.panel_fg, font=("Segoe UI", 8)).grid(row=1, column=1, sticky="w")
        
        # Network Interface (source)
        tk.Label(frame, text="Network Interface:", bg=self._c_bg, fg=self._c_fg).grid(
            row=2, column=0, sticky="w", pady=10)
        interface_var = tk.StringVar(value=self.settings.get('network_interface', '0.0.0.0'))
        interface_combo = ttk.Combobox(frame, textvariable=interface_var, width=22,
                                        values=interfaces)
        interface_combo.grid(row=2, column=1, sticky="w", pady=10)
        
        tk.Label(frame, text="(0.0.0.0 = all interfaces)", bg=self._c_bg,
                 fg=self.theme.panel_fg, font=("Segoe UI", 8)).grid(row=3, column=1, sticky="w")
        
        def save():
            new_target = target_var.get()
            new_interface = interface_var.get()
            
            self.settings.set('artnet_target', new_target)
            self.settings.set('network_interface', new_interface)
            self.settings.save()
            
            # Update Art-Net sender directly
            if self.artnet_sender:
                try:
                    print(f"[Art-Net] Updating: target={new_target}, interface={new_interface}")
                    self.artnet_sender.target = new_target
                    old_interface = getattr(self.artnet_sender, 'interface', '')
                    if new_interface != old_interface:
                        print(f"[Art-Net] Changing interface from {old_interface} to {new_interface}")
                        self.artnet_sender.set_interface(new_interface)
                except Exception as e:
                    print(f"Warning: Could not update Art-Net: {e}")
                    import traceback
                    traceback.print_exc()
            
            self._update_io_status()
            dialog.destroy()
        
        # Buttons
        btn_frame = tk.Frame(frame, bg=self._c_bg)
        btn_frame.grid(row=4, column=0, columnspan=2, sticky="e", pady=(20, 0))
        
        tk.Button(btn_frame, text="Cancel", command=dialog.destroy,
                  bg=self._c_button_bg, fg=self._c_button_fg, relief="flat", padx=15).pack(side="right", padx=5)
        tk.Button(btn_frame, text="Save", command=save,
                  bg=self.theme.success, fg="#ffffff", relief="flat", padx=15).pack(side="right")
    
    def _show_midi_settings(self):
        """Show MIDI settings dialog."""
        dialog = tk.Toplevel(self.root)
        dialog.title("MIDI Settings")
        dialog.geometry("450x350")
        dialog.transient(self.root)
        dialog.grab_set()
        dialog.configure(bg=self._c_bg)
        self._center_dialog_on_parent(dialog)
        
        frame = tk.Frame(dialog, bg=self._c_bg, padx=20, pady=20)
        frame.pack(fill="both", expand=True)
        
        # MIDI Output Port
        tk.Label(frame, text="MIDI Output Port:", bg=self._c_bg, fg=self._c_fg).grid(
            row=0, column=0, sticky="w", pady=10)
        
        output_ports = get_midi_outputs() if midi_available() else []
        self.midi_out_var = tk.StringVar(value=self.settings.get('midi_output_port', ''))
        
        if output_ports:
            out_combo = ttk.Combobox(frame, textvariable=self.midi_out_var, width=35,
                                      values=output_ports)
            out_combo.grid(row=0, column=1, sticky="w", pady=10)
        else:
            tk.Label(frame, text="No MIDI outputs available", bg=self._c_bg, 
                     fg=self.theme.warning).grid(row=0, column=1, sticky="w", pady=10)
        
        # MIDI Input Port
        tk.Label(frame, text="MIDI Input Port:", bg=self._c_bg, fg=self._c_fg).grid(
            row=1, column=0, sticky="w", pady=10)
        
        input_ports = get_midi_inputs() if midi_available() else []
        self.midi_in_var = tk.StringVar(value=self.settings.get('midi_input_port', ''))
        
        if input_ports:
            in_combo = ttk.Combobox(frame, textvariable=self.midi_in_var, width=35,
                                     values=input_ports)
            in_combo.grid(row=1, column=1, sticky="w", pady=10)
        else:
            tk.Label(frame, text="No MIDI inputs available", bg=self._c_bg,
                     fg=self.theme.warning).grid(row=1, column=1, sticky="w", pady=10)
        
        # Status
        status_text = "MIDI Available" if midi_available() else "MIDI Not Available (install mido)"
        status_color = self.theme.success if midi_available() else self.theme.error
        tk.Label(frame, text=status_text, bg=self._c_bg, fg=status_color,
                 font=("Segoe UI", 9)).grid(row=2, column=0, columnspan=2, sticky="w", pady=20)
        
        def save():
            self.settings.set('midi_output_port', self.midi_out_var.get())
            self.settings.set('midi_input_port', self.midi_in_var.get())
            self.settings.save()
            
            # Reinitialize MIDI
            if self.midi_sender:
                self.midi_sender.close()
            if self.midi_out_var.get():
                self.midi_sender = MIDISender(self.midi_out_var.get())
            
            self._update_io_status()
            dialog.destroy()
        
        btn_frame = tk.Frame(frame, bg=self._c_bg)
        btn_frame.grid(row=3, column=0, columnspan=2, sticky="e", pady=20)
        
        tk.Button(btn_frame, text="Cancel", command=dialog.destroy,
                  bg=self._c_button_bg, fg=self._c_button_fg, relief="flat", padx=15).pack(side="right", padx=5)
        tk.Button(btn_frame, text="Save", command=save,
                  bg=self.theme.success, fg="#ffffff", relief="flat", padx=15).pack(side="right")
    
    def _show_osc_settings(self):
        """Show OSC settings dialog."""
        dialog = tk.Toplevel(self.root)
        dialog.title("OSC Settings")
        dialog.geometry("450x450")
        dialog.transient(self.root)
        dialog.grab_set()
        dialog.configure(bg=self._c_bg)
        self._center_dialog_on_parent(dialog)
        
        frame = tk.Frame(dialog, bg=self._c_bg, padx=20, pady=20)
        frame.pack(fill="both", expand=True)
        
        # Get available network interfaces
        interfaces = get_network_interfaces()
        
        row = 0
        
        # === INPUT (Listen) Section ===
        tk.Label(frame, text="INPUT (Listen)", bg=self._c_bg, fg=self.theme.highlight,
                 font=("Segoe UI", 10, "bold")).grid(row=row, column=0, columnspan=2, sticky="w", pady=(0, 10))
        row += 1
        
        # Listen Port
        tk.Label(frame, text="Listen Port:", bg=self._c_bg, fg=self._c_fg).grid(
            row=row, column=0, sticky="w", pady=5)
        port_var = tk.IntVar(value=self.settings.get('osc_listen_port', 8000))
        tk.Entry(frame, textvariable=port_var, width=10,
                 bg=self._c_entry_bg, fg=self._c_entry_fg).grid(row=row, column=1, sticky="w", pady=5)
        row += 1
        
        # Listen Interface
        tk.Label(frame, text="Listen Interface:", bg=self._c_bg, fg=self._c_fg).grid(
            row=row, column=0, sticky="w", pady=5)
        interface_var = tk.StringVar(value=self.settings.get('osc_interface', '0.0.0.0'))
        interface_combo = ttk.Combobox(frame, textvariable=interface_var, width=18, values=interfaces)
        interface_combo.grid(row=row, column=1, sticky="w", pady=5)
        row += 1
        
        tk.Label(frame, text="(0.0.0.0 = all interfaces)", bg=self._c_bg, 
                 fg=self.theme.panel_fg, font=("Segoe UI", 8)).grid(row=row, column=1, sticky="w")
        row += 1
        
        # Separator
        ttk.Separator(frame, orient="horizontal").grid(row=row, column=0, columnspan=2, sticky="ew", pady=15)
        row += 1
        
        # === OUTPUT Section ===
        tk.Label(frame, text="OUTPUT (Default Target)", bg=self._c_bg, fg=self.theme.highlight,
                 font=("Segoe UI", 10, "bold")).grid(row=row, column=0, columnspan=2, sticky="w", pady=(0, 10))
        row += 1
        
        # Output IP
        tk.Label(frame, text="Target IP:", bg=self._c_bg, fg=self._c_fg).grid(
            row=row, column=0, sticky="w", pady=5)
        out_ip_var = tk.StringVar(value=self.settings.get('osc_output_ip', '127.0.0.1'))
        out_ip_combo = ttk.Combobox(frame, textvariable=out_ip_var, width=18, values=interfaces)
        out_ip_combo.grid(row=row, column=1, sticky="w", pady=5)
        row += 1
        
        # Output Port
        tk.Label(frame, text="Target Port:", bg=self._c_bg, fg=self._c_fg).grid(
            row=row, column=0, sticky="w", pady=5)
        out_port_var = tk.IntVar(value=self.settings.get('osc_output_port', 8000))
        tk.Entry(frame, textvariable=out_port_var, width=10,
                 bg=self._c_entry_bg, fg=self._c_entry_fg).grid(row=row, column=1, sticky="w", pady=5)
        row += 1
        
        tk.Label(frame, text="(Used as default for new OSC outputs)", bg=self._c_bg, 
                 fg=self.theme.panel_fg, font=("Segoe UI", 8)).grid(row=row, column=1, sticky="w")
        row += 1
        
        # Separator
        ttk.Separator(frame, orient="horizontal").grid(row=row, column=0, columnspan=2, sticky="ew", pady=15)
        row += 1
        
        # Status
        status_text = "OSC Available" if osc_available() else "OSC Not Available (install python-osc)"
        status_color = self.theme.success if osc_available() else self.theme.error
        tk.Label(frame, text=status_text, bg=self._c_bg, fg=status_color,
                 font=("Segoe UI", 9)).grid(row=row, column=0, columnspan=2, sticky="w", pady=10)
        row += 1
        
        def save():
            self.settings.set('osc_listen_port', port_var.get())
            self.settings.set('osc_interface', interface_var.get())
            self.settings.set('osc_output_ip', out_ip_var.get())
            self.settings.set('osc_output_port', out_port_var.get())
            self.settings.save()
            
            # Restart OSC server if running
            if self.osc_server:
                self.osc_server.stop()
                self.osc_server = OSCServer(
                    port=port_var.get(),
                    interface=interface_var.get(),
                    callback=self._on_osc_message if hasattr(self, '_on_osc_message') else None
                )
                self.osc_server.start()
            
            self._update_io_status()
            dialog.destroy()
        
        btn_frame = tk.Frame(frame, bg=self._c_bg)
        btn_frame.grid(row=row, column=0, columnspan=2, sticky="e", pady=10)
        
        tk.Button(btn_frame, text="Cancel", command=dialog.destroy,
                  bg=self._c_button_bg, fg=self._c_button_fg, relief="flat", padx=15).pack(side="right", padx=5)
        tk.Button(btn_frame, text="Save", command=save,
                  bg=self.theme.success, fg="#ffffff", relief="flat", padx=15).pack(side="right")
    
    def _show_audio_settings(self):
        """Show audio settings dialog."""
        dialog = tk.Toplevel(self.root)
        dialog.title("Audio Settings")
        dialog.geometry("450x300")
        dialog.transient(self.root)
        dialog.grab_set()
        dialog.configure(bg=self._c_bg)
        self._center_dialog_on_parent(dialog)
        
        frame = tk.Frame(dialog, bg=self._c_bg, padx=20, pady=20)
        frame.pack(fill="both", expand=True)
        
        # Audio Device
        tk.Label(frame, text="Output Device:", bg=self._c_bg, fg=self._c_fg).grid(
            row=0, column=0, sticky="w", pady=10)
        
        devices = get_audio_devices()
        device_names = [d['name'] for d in devices.get('outputs', [])]
        current_device = self.settings.get('audio_device')
        
        device_var = tk.StringVar()
        if current_device is not None and current_device < len(device_names):
            device_var.set(device_names[current_device])
        elif device_names:
            device_var.set(device_names[0])
        
        if device_names:
            device_combo = ttk.Combobox(frame, textvariable=device_var, width=35,
                                         values=device_names, state='readonly')
            device_combo.grid(row=0, column=1, sticky="w", pady=10)
        else:
            tk.Label(frame, text="No audio devices available", bg=self._c_bg,
                     fg=self.theme.warning).grid(row=0, column=1, sticky="w", pady=10)
        
        # Audio Latency Compensation
        tk.Label(frame, text="Latency Offset (ms):", bg=self._c_bg, fg=self._c_fg).grid(
            row=1, column=0, sticky="w", pady=10)
        latency_var = tk.IntVar(value=int(self.settings.get('dmx_audio_sync_offset', 0.05) * 1000))
        tk.Spinbox(frame, textvariable=latency_var, from_=0, to=500, width=10,
                   bg=self._c_entry_bg, fg=self._c_entry_fg).grid(row=1, column=1, sticky="w", pady=10)
        
        tk.Label(frame, text="(compensates for audio buffer delay)", bg=self._c_bg,
                 fg=self.theme.panel_fg, font=("Segoe UI", 8)).grid(row=2, column=1, sticky="w")
        
        # Status
        status_text = "Audio Available" if audio_available() else "Audio Not Available (install sounddevice, soundfile, numpy)"
        status_color = self.theme.success if audio_available() else self.theme.error
        tk.Label(frame, text=status_text, bg=self._c_bg, fg=status_color,
                 font=("Segoe UI", 9)).grid(row=3, column=0, columnspan=2, sticky="w", pady=20)
        
        def save():
            # Find device index
            if device_var.get() in device_names:
                device_idx = device_names.index(device_var.get())
                self.settings.set('audio_device', device_idx)
            
            self.settings.set('dmx_audio_sync_offset', latency_var.get() / 1000.0)
            self.settings.save()
            
            # Update audio player
            if self.audio_player and device_var.get() in device_names:
                self.audio_player.device_index = device_names.index(device_var.get())
            
            self._update_io_status()
            dialog.destroy()
        
        btn_frame = tk.Frame(frame, bg=self._c_bg)
        btn_frame.grid(row=4, column=0, columnspan=2, sticky="e", pady=20)
        
        tk.Button(btn_frame, text="Cancel", command=dialog.destroy,
                  bg=self._c_button_bg, fg=self._c_button_fg, relief="flat", padx=15).pack(side="right", padx=5)
        tk.Button(btn_frame, text="Save", command=save,
                  bg=self.theme.success, fg="#ffffff", relief="flat", padx=15).pack(side="right")
    
    def _show_video_settings(self):
        """Show video output settings dialog."""
        dialog = tk.Toplevel(self.root)
        dialog.title("Video Settings")
        dialog.geometry("500x620")
        dialog.transient(self.root)
        dialog.grab_set()
        dialog.configure(bg=self._c_bg)
        self._center_dialog_on_parent(dialog)
        
        frame = tk.Frame(dialog, bg=self._c_bg, padx=20, pady=20)
        frame.pack(fill="both", expand=True)
        
        row = 0
        
        # Video Enabled checkbox
        video_enabled_var = tk.BooleanVar(value=self._video_enabled)
        tk.Checkbutton(frame, text="Enable Video Playback", variable=video_enabled_var,
                       bg=self._c_bg, fg=self._c_fg, selectcolor=self._c_entry_bg,
                       activebackground=self._c_bg, activeforeground=self._c_fg
                       ).grid(row=row, column=0, columnspan=2, sticky="w", pady=5)
        row += 1
        
        # Fullscreen on play checkbox
        fullscreen_var = tk.BooleanVar(value=self._video_fullscreen_on_play)
        tk.Checkbutton(frame, text="Go Fullscreen on Play", variable=fullscreen_var,
                       bg=self._c_bg, fg=self._c_fg, selectcolor=self._c_entry_bg,
                       activebackground=self._c_bg, activeforeground=self._c_fg
                       ).grid(row=row, column=0, columnspan=2, sticky="w", pady=5)
        row += 1
        
        # Force Fullscreen checkbox (ignore per-timeline setting)
        force_fullscreen_var = tk.BooleanVar(value=self._video_force_fullscreen)
        tk.Checkbutton(frame, text="Always Fullscreen (ignore timeline settings)", variable=force_fullscreen_var,
                       bg=self._c_bg, fg=self._c_fg, selectcolor=self._c_entry_bg,
                       activebackground=self._c_bg, activeforeground=self._c_fg
                       ).grid(row=row, column=0, columnspan=2, sticky="w", pady=5)
        row += 1
        
        # Output Monitor dropdown
        tk.Label(frame, text="Output Monitor:", bg=self._c_bg, fg=self._c_fg).grid(
            row=row, column=0, sticky="w", pady=10)
        
        monitors = get_monitors() if HAS_VIDEO else []
        monitor_names = [f"{i}: {m.name} ({m.width}x{m.height})" for i, m in enumerate(monitors)]
        
        if not monitor_names:
            monitor_names = ["0: Primary Monitor (default)"]
        
        monitor_var = tk.StringVar()
        if self._video_output_monitor < len(monitor_names):
            monitor_var.set(monitor_names[self._video_output_monitor])
        else:
            monitor_var.set(monitor_names[0])
        
        monitor_combo = ttk.Combobox(frame, textvariable=monitor_var, width=35,
                                      values=monitor_names, state='readonly')
        monitor_combo.grid(row=row, column=1, sticky="w", pady=10)
        row += 1
        
        tk.Label(frame, text="Select which monitor to display fullscreen video on",
                 bg=self._c_bg, fg=self.theme.panel_fg, font=("Segoe UI", 8)
                 ).grid(row=row, column=1, sticky="w")
        row += 1
        
        # Show Preview checkbox
        preview_var = tk.BooleanVar(value=self._video_show_preview)
        tk.Checkbutton(frame, text="Show Preview in Player Window", variable=preview_var,
                       bg=self._c_bg, fg=self._c_fg, selectcolor=self._c_entry_bg,
                       activebackground=self._c_bg, activeforeground=self._c_fg
                       ).grid(row=row, column=0, columnspan=2, sticky="w", pady=5)
        row += 1
        
        # Video Latency Compensation
        tk.Label(frame, text="Latency Offset (ms):", bg=self._c_bg, fg=self._c_fg).grid(
            row=row, column=0, sticky="w", pady=10)
        video_latency_var = tk.IntVar(value=int(self.settings.get('dmx_video_sync_offset', 0.05) * 1000))
        tk.Spinbox(frame, textvariable=video_latency_var, from_=0, to=1000, width=10,
                   bg=self._c_entry_bg, fg=self._c_entry_fg).grid(row=row, column=1, sticky="w", pady=10)
        row += 1
        
        tk.Label(frame, text="(compensates for video buffer delay - adjust if lights are out of sync)",
                 bg=self._c_bg, fg=self.theme.panel_fg, font=("Segoe UI", 8)).grid(row=row, column=1, sticky="w")
        row += 1
        
        # Status
        if HAS_VIDEO:
            status_text = "Video Available (VLC found)"
            status_color = self.theme.success
        else:
            status_text = "Video Not Available (install python-vlc and VLC media player)"
            status_color = self.theme.error
        
        tk.Label(frame, text=status_text, bg=self._c_bg, fg=status_color,
                 font=("Segoe UI", 9)).grid(row=row, column=0, columnspan=2, sticky="w", pady=20)
        row += 1

        # ---- NDI Video Output section ----
        try:
            from shared.ndi_output import NDI_AVAILABLE, get_ndi_status
            ndi_ok = NDI_AVAILABLE
        except Exception:
            ndi_ok = False

        ndi_sep = ttk.Separator(frame, orient="horizontal")
        ndi_sep.grid(row=row, column=0, columnspan=2, sticky="ew", pady=(5, 10))
        row += 1

        tk.Label(frame, text="NDI Video Output", bg=self._c_bg, fg=self._c_fg,
                 font=("Segoe UI", 10, "bold")).grid(row=row, column=0, columnspan=2, sticky="w")
        row += 1

        ndi_enabled_var = tk.BooleanVar(value=bool(self.settings.get('ndi_enabled', False)))
        ndi_cb = tk.Checkbutton(frame, text="Enable NDI Output", variable=ndi_enabled_var,
                       bg=self._c_bg, fg=self._c_fg, selectcolor=self._c_entry_bg,
                       activebackground=self._c_bg, activeforeground=self._c_fg,
                       state="normal" if ndi_ok else "disabled")
        ndi_cb.grid(row=row, column=0, columnspan=2, sticky="w", pady=5)
        row += 1

        tk.Label(frame, text="NDI Source Name:", bg=self._c_bg, fg=self._c_fg).grid(
            row=row, column=0, sticky="w", pady=5)
        ndi_name_var = tk.StringVar(value=self.settings.get('ndi_source_name', 'TimelinePlayer'))
        ndi_name_entry = tk.Entry(frame, textvariable=ndi_name_var, width=25,
                                  bg=self._c_entry_bg, fg=self._c_entry_fg,
                                  insertbackground=self._c_entry_fg)
        ndi_name_entry.grid(row=row, column=1, sticky="w", pady=5)
        row += 1

        tk.Label(frame, text="NDI Resolution:", bg=self._c_bg, fg=self._c_fg).grid(
            row=row, column=0, sticky="w", pady=5)
        ndi_res_var = tk.StringVar(value=self.settings.get('ndi_resolution', '1280x720'))
        ndi_res_combo = ttk.Combobox(frame, textvariable=ndi_res_var, width=15,
                                     values=['1920x1080', '1280x720', '960x540', '640x360'],
                                     state='readonly')
        ndi_res_combo.grid(row=row, column=1, sticky="w", pady=5)
        row += 1

        ndi_status = "NDI runtime available" if ndi_ok else "NDI runtime NOT found – install NDI Tools"
        ndi_status_color = self.theme.success if ndi_ok else self.theme.error
        tk.Label(frame, text=ndi_status, bg=self._c_bg, fg=ndi_status_color,
                 font=("Segoe UI", 8)).grid(row=row, column=0, columnspan=2, sticky="w", pady=(0, 5))
        row += 1
        # ---- end NDI section ----

        def save():
            self._video_enabled = video_enabled_var.get()
            self._video_fullscreen_on_play = fullscreen_var.get()
            self._video_force_fullscreen = force_fullscreen_var.get()
            self._video_show_preview = preview_var.get()
            
            # Parse monitor index from selection
            selection = monitor_var.get()
            try:
                self._video_output_monitor = int(selection.split(':')[0])
            except (ValueError, IndexError):
                self._video_output_monitor = 0
            
            # Save to settings
            self.settings.set('video_enabled', self._video_enabled)
            self.settings.set('video_fullscreen_on_play', self._video_fullscreen_on_play)
            self.settings.set('video_force_fullscreen', self._video_force_fullscreen)
            self.settings.set('video_output_monitor', self._video_output_monitor)
            self.settings.set('video_show_preview', self._video_show_preview)
            self.settings.set('dmx_video_sync_offset', video_latency_var.get() / 1000.0)

            # NDI settings
            prev_ndi = bool(self.settings.get('ndi_enabled', False))
            new_ndi = ndi_enabled_var.get()
            self.settings.set('ndi_enabled', new_ndi)
            self.settings.set('ndi_source_name', ndi_name_var.get().strip() or 'TimelinePlayer')
            self.settings.set('ndi_resolution', ndi_res_var.get())
            self.settings.save()

            # Start / stop NDI output as needed
            if new_ndi and not prev_ndi:
                self._start_ndi_output()
            elif not new_ndi and prev_ndi:
                self._stop_ndi_output()
            
            print(f"[Video] Settings saved: enabled={self._video_enabled}, fullscreen={self._video_fullscreen_on_play}, force={self._video_force_fullscreen}, monitor={self._video_output_monitor}, latency={video_latency_var.get()}ms, ndi={new_ndi}")
            dialog.destroy()
        
        btn_frame = tk.Frame(frame, bg=self._c_bg)
        btn_frame.grid(row=row, column=0, columnspan=2, sticky="e", pady=20)
        
        tk.Button(btn_frame, text="Cancel", command=dialog.destroy,
                  bg=self._c_button_bg, fg=self._c_button_fg, relief="flat", padx=15).pack(side="right", padx=5)
        tk.Button(btn_frame, text="Save", command=save,
                  bg=self.theme.success, fg="#ffffff", relief="flat", padx=15).pack(side="right")
    
    def _show_timecode_settings(self):
        """Show timecode lanes settings dialog."""
        def on_save(lanes):
            # Stop all existing listeners
            self._stop_all_timecode_lane_listeners()
            
            # Update lanes
            self.timecode_lanes = lanes
            
            # Find master lane
            self.timecode_master_lane = -1
            for i, lane in enumerate(lanes):
                if lane.get('is_master'):
                    self.timecode_master_lane = i
                    break
            
            # Save to settings
            self.settings.set('timecode_lanes', lanes)
            self.settings.save()
            
            # Start listeners for all lanes (if triggers are armed)
            if self._triggers_armed:
                for i in range(len(lanes)):
                    self._start_timecode_lane_listener(i)
            
            self._update_io_status()
        
        dialog = TimecodeSettingsDialog(self.root, self.timecode_lanes, self.theme, on_save)
        self._center_dialog_on_parent(dialog.dialog)
        self.root.wait_window(dialog.dialog)
    
    def _show_redundancy_settings(self):
        """Show redundancy settings dialog."""
        current_settings = {
            'enabled': self._redundancy_enabled,
            'mode': self._redundancy_mode,
            'partner_ip': self._redundancy_partner_ip,
            'sync_port': self._redundancy_sync_port,
            'partner_port': self._redundancy_partner_port,
            'interface': self._redundancy_interface,
            'failover_timeout': self._redundancy_failover_timeout,
            'auto_takeover': self._redundancy_auto_takeover,
            'auto_release': self._redundancy_auto_release,
            'home_folder': self._sync_home_folder
        }
        
        def on_save(new_settings):
            # Stop existing redundancy system
            self._stop_redundancy()
            
            # Update settings
            self._redundancy_enabled = new_settings['enabled']
            self._redundancy_mode = new_settings['mode']
            self._redundancy_partner_ip = new_settings['partner_ip']
            self._redundancy_sync_port = new_settings['sync_port']
            self._redundancy_partner_port = new_settings.get('partner_port', new_settings['sync_port'])
            self._redundancy_interface = new_settings.get('interface', '0.0.0.0')
            self._redundancy_failover_timeout = new_settings['failover_timeout']
            self._redundancy_auto_takeover = new_settings['auto_takeover']
            self._redundancy_auto_release = new_settings['auto_release']
            self._sync_home_folder = new_settings.get('home_folder', '')
            
            print(f"[Redundancy] Saving: enabled={self._redundancy_enabled}, mode={self._redundancy_mode}, interface={self._redundancy_interface}")
            
            # Save to persistent settings
            self.settings.set('redundancy_enabled', self._redundancy_enabled)
            self.settings.set('redundancy_mode', self._redundancy_mode)
            self.settings.set('redundancy_partner_ip', self._redundancy_partner_ip)
            self.settings.set('redundancy_sync_port', self._redundancy_sync_port)
            self.settings.set('redundancy_partner_port', self._redundancy_partner_port)
            self.settings.set('redundancy_interface', self._redundancy_interface)
            self.settings.set('redundancy_failover_timeout', self._redundancy_failover_timeout)
            self.settings.set('redundancy_auto_takeover', self._redundancy_auto_takeover)
            self.settings.set('redundancy_auto_release', self._redundancy_auto_release)
            self.settings.set('redundancy_home_folder', self._sync_home_folder)
            self.settings.save()
            
            # Start redundancy if enabled
            if self._redundancy_enabled and self._redundancy_mode != 'standalone':
                print(f"[Redundancy] Starting redundancy system...")
                self._start_redundancy()
            else:
                print(f"[Redundancy] Not starting: enabled={self._redundancy_enabled}, mode={self._redundancy_mode}")
            
            # Update UI
            self._update_redundancy_status()
            self._update_io_status()
            self._show_status("Redundancy settings updated")
        
        dialog = RedundancySettingsDialog(self.root, current_settings, self.theme, on_save)
        self._center_dialog_on_parent(dialog.dialog)
        self.root.wait_window(dialog.dialog)
    
    def _show_remote_control_settings(self):
        """Show remote control settings dialog."""
        current_settings = {
            'enabled': self._remote_control_enabled,
            'port': self._remote_control_port,
            'pin': self._remote_control_pin
        }
        
        def on_save(new_settings):
            # Stop existing server
            self._stop_web_remote()
            
            # Update settings
            self._remote_control_enabled = new_settings['enabled']
            self._remote_control_port = new_settings['port']
            self._remote_control_pin = new_settings['pin']
            
            # Save to persistent settings
            self.settings.set('remote_control_enabled', self._remote_control_enabled)
            self.settings.set('remote_control_port', self._remote_control_port)
            self.settings.set('remote_control_pin', self._remote_control_pin)
            self.settings.save()
            
            # Start server if enabled
            if self._remote_control_enabled:
                self._start_web_remote()
                url = self._web_remote.get_url() if self._web_remote else f"http://localhost:{self._remote_control_port}"
                self._show_status(f"Remote control enabled at {url}")
            else:
                self._show_status("Remote control disabled")
        
        dialog = RemoteControlSettingsDialog(self.root, current_settings, self.theme, on_save)
        self._center_dialog_on_parent(dialog.dialog)
        self.root.wait_window(dialog.dialog)
    
    def _start_web_remote(self):
        """Start the web remote server."""
        try:
            from player.web_remote import get_web_remote
            self._web_remote = get_web_remote(self)
            if self._web_remote:
                self._web_remote.start(
                    port=self._remote_control_port,
                    pin=self._remote_control_pin
                )
                # Start periodic state broadcast
                self._schedule_web_remote_update()
                # Show QR code in status bar
                self._update_remote_qr()
                url = self._web_remote.get_url() if self._web_remote else f"http://localhost:{self._remote_control_port}"
                self._log("DEBUG", f"Web remote started at {url} (pin={'set' if self._remote_control_pin else 'none'})")
        except Exception as e:
            print(f"[Remote] Failed to start web remote: {e}")
    
    def _stop_web_remote(self):
        """Stop the web remote server."""
        if self._web_remote:
            self._web_remote.stop()
            self._log("DEBUG", f"Web remote stopped (port {self._remote_control_port})")
        self._hide_remote_qr()
    
    def _update_remote_qr(self):
        """Show/update the small QR code in the status bar."""
        if not self._web_remote:
            return
        url = self._web_remote.get_url()
        try:
            import segno
            import io
            qr = segno.make(url)
            buf = io.BytesIO()
            qr.save(buf, kind="ppm", scale=2, border=1)
            buf.seek(0)
            self._remote_qr_photo = tk.PhotoImage(data=buf.getvalue())
            self._remote_qr_label.configure(image=self._remote_qr_photo)
            self._remote_qr_url_label.configure(text=url)
            self._remote_qr_frame.pack(side="right", padx=(0, 8))
        except Exception:
            pass

    def _hide_remote_qr(self):
        """Hide the QR code from the status bar."""
        self._remote_qr_frame.pack_forget()
        self._remote_qr_photo = None
    
    def _schedule_web_remote_update(self):
        """Schedule periodic state broadcast to web remote clients."""
        if not self._remote_control_enabled or not self._web_remote:
            return
        
        # Broadcast current state
        try:
            self._web_remote.broadcast_state()
        except Exception:
            pass
        
        # Schedule next update (200ms = 5 updates per second)
        self.root.after(200, self._schedule_web_remote_update)

    # ========== Redundancy System ==========
    
    def _start_redundancy(self):
        """Start the redundancy system (heartbeat/monitor threads)."""
        if self._redundancy_socket:
            self._stop_redundancy()
        
        try:
            # Create UDP socket for sync
            self._redundancy_socket = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            self._redundancy_socket.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
            self._redundancy_socket.settimeout(0.1)  # Non-blocking with timeout
            
            # Bind to selected interface (or all interfaces if 0.0.0.0)
            bind_interface = getattr(self, '_redundancy_interface', '0.0.0.0') or '0.0.0.0'
            
            # Try to bind, fallback to 0.0.0.0 if interface doesn't exist
            try:
                self._redundancy_socket.bind((bind_interface, self._redundancy_sync_port))
            except OSError as bind_err:
                if bind_interface != '0.0.0.0':
                    print(f"[Redundancy] Warning: Could not bind to {bind_interface}: {bind_err}")
                    print(f"[Redundancy] Falling back to 0.0.0.0 (all interfaces)")
                    bind_interface = '0.0.0.0'
                    self._redundancy_socket.bind((bind_interface, self._redundancy_sync_port))
                else:
                    raise
            
            print(f"[Redundancy] Bound to interface {bind_interface}:{self._redundancy_sync_port}")
            
            self._redundancy_stop_event.clear()
            self._redundancy_last_heartbeat = time.time()
            self._redundancy_partner_connected = False
            
            if self._redundancy_mode == 'primary':
                # Primary: outputs active, send heartbeats
                self._redundancy_is_active = True
                # Primary starts unmuted
                self.root.after(0, lambda: self._set_muted(False))
                self._redundancy_heartbeat_thread = threading.Thread(
                    target=self._heartbeat_sender_loop, daemon=True)
                self._redundancy_heartbeat_thread.start()
                print(f"[Redundancy] Started as PRIMARY on interface {bind_interface}:{self._redundancy_sync_port}, sending to {self._redundancy_partner_ip}:{self._redundancy_partner_port}")
            else:
                # Backup: outputs inactive (standby), monitor heartbeats
                self._redundancy_is_active = False
                # Backup starts muted (standby mode)
                self.root.after(0, lambda: self._set_muted(True))
                self._redundancy_monitor_thread = threading.Thread(
                    target=self._heartbeat_monitor_loop, daemon=True)
                self._redundancy_monitor_thread.start()
                print(f"[Redundancy] Started as BACKUP, bound to {bind_interface}:{self._redundancy_sync_port}")
                
                # Auto-load the most recent cuesheet from home folder on startup
                if self._sync_home_folder and os.path.isdir(self._sync_home_folder):
                    self.root.after(500, self._load_most_recent_cuesheet)
            
            self._update_redundancy_status()
            
        except Exception as e:
            print(f"[Redundancy] Failed to start: {e}")
            self._redundancy_socket = None
            messagebox.showerror("Redundancy Error",
                               f"Failed to start redundancy system:\n{e}")
    
    def _stop_redundancy(self):
        """Stop the redundancy system."""
        self._redundancy_stop_event.set()
        
        # Wait for threads to stop
        if self._redundancy_heartbeat_thread:
            self._redundancy_heartbeat_thread.join(timeout=1.0)
            self._redundancy_heartbeat_thread = None
        
        if self._redundancy_monitor_thread:
            self._redundancy_monitor_thread.join(timeout=1.0)
            self._redundancy_monitor_thread = None
        
        # Close socket
        if self._redundancy_socket:
            try:
                self._redundancy_socket.close()
            except Exception:
                pass
            self._redundancy_socket = None
        
        # Reset state
        self._redundancy_is_active = True
        self._redundancy_partner_connected = False
        self._redundancy_partner_state = {}
        self._redundancy_last_playing_state = None
        
        print("[Redundancy] Stopped")
    
    def _heartbeat_sender_loop(self):
        """Primary: Send heartbeat packets to backup."""
        heartbeat_interval = 0.1  # 100ms - tighter sync
        
        while not self._redundancy_stop_event.is_set():
            try:
                # Build state packet
                state = {
                    'type': 'heartbeat',
                    'mode': 'primary',
                    'timestamp': time.time(),
                    'cue_index': self.current_cue_index,
                    'playhead': self.playhead_pos,
                    'is_playing': self.is_playing,
                    'is_paused': getattr(self, '_is_paused', False),
                    'is_armed': self._triggers_armed,
                    'cuesheet_path': self.cuesheet.file_path if self.cuesheet else None
                }
                
                # Send to partner
                packet = json.dumps(state).encode('utf-8')
                target = (self._redundancy_partner_ip, self._redundancy_partner_port)
                self._redundancy_socket.sendto(packet, target)
                
                # Also listen for any messages from backup (acks, takeover, etc.)
                self._receive_sync_messages()
                
                # Check if backup has disconnected (no ack for a while)
                if self._redundancy_partner_connected:
                    if time.time() - self._redundancy_last_heartbeat > self._redundancy_failover_timeout:
                        self._redundancy_partner_connected = False
                        print("[Redundancy] Backup disconnected (no ack)")
                        self.root.after(0, self._update_redundancy_status)
                
            except Exception as e:
                if not self._redundancy_stop_event.is_set():
                    print(f"[Redundancy] Heartbeat send error: {e}")
            
            time.sleep(heartbeat_interval)
    
    def _heartbeat_monitor_loop(self):
        """Backup: Monitor heartbeat packets from primary."""
        check_interval = 0.1  # 100ms
        
        while not self._redundancy_stop_event.is_set():
            try:
                # Receive messages
                self._receive_sync_messages()
                
                # Check for timeout
                elapsed = time.time() - self._redundancy_last_heartbeat
                
                if not self._redundancy_is_active:
                    # We're in standby mode - check for failover
                    if self._redundancy_partner_connected:
                        if elapsed > self._redundancy_failover_timeout:
                            # Primary lost - takeover!
                            if self._redundancy_auto_takeover:
                                self._do_takeover()
                            else:
                                # Mark as disconnected if not auto-taking over
                                self._redundancy_partner_connected = False
                                self.root.after(0, self._update_redundancy_status)
                    # else: Not yet connected - just waiting
                else:
                    # We're active (took over) - still monitor if primary reconnected then disconnected again
                    if self._redundancy_partner_connected:
                        if elapsed > self._redundancy_failover_timeout:
                            # Primary went offline again
                            self._redundancy_partner_connected = False
                            print("[Redundancy] Primary disconnected while backup is LIVE")
                            self.root.after(0, self._update_redundancy_status)
                
            except Exception as e:
                if not self._redundancy_stop_event.is_set():
                    print(f"[Redundancy] Monitor error: {e}")
            
            time.sleep(check_interval)
    
    def _receive_sync_messages(self):
        """Receive and process sync messages from partner."""
        try:
            while True:
                try:
                    # 65535 is max UDP packet size - needed for file chunks
                    data, addr = self._redundancy_socket.recvfrom(65535)
                    message = json.loads(data.decode('utf-8'))
                    msg_type = message.get('type', 'unknown')
                    # Don't spam logs with file data messages
                    if msg_type not in ('file_data',):
                        print(f"[Redundancy] Received {msg_type} from {addr}")
                    self._handle_sync_message(message, addr)
                except socket.timeout:
                    break
                except BlockingIOError:
                    break
        except Exception as e:
            pass  # Socket closed or other error
    
    def _handle_sync_message(self, message: dict, addr):
        """Handle a received sync message."""
        msg_type = message.get('type', '')
        
        if msg_type == 'heartbeat':
            # Heartbeat from primary (only process if we are backup)
            if self._redundancy_mode != 'backup':
                return  # Ignore heartbeats if we're not backup
            self._redundancy_last_heartbeat = time.time()
            old_state = self._redundancy_partner_state
            self._redundancy_partner_state = message
            
            # Save the last state when primary was playing (for takeover resume)
            if message.get('is_playing', False):
                self._redundancy_last_playing_state = message.copy()
            
            if not self._redundancy_partner_connected:
                self._redundancy_partner_connected = True
                print(f"[Redundancy] Connected to primary at {addr}")
            
            # Send acknowledgment back to primary so it knows we're connected
            # Include full state so primary can sync if backup is active
            try:
                ack = {
                    'type': 'ack',
                    'mode': 'backup',
                    'timestamp': time.time(),
                    'cue_index': self.current_cue_index,
                    'is_playing': self.is_playing,
                    'is_paused': getattr(self, '_is_paused', False),
                    'playhead': self.playhead_pos,
                    'is_active': self._redundancy_is_active  # Whether backup has taken over
                }
                target = (self._redundancy_partner_ip, self._redundancy_partner_port)
                self._redundancy_socket.sendto(json.dumps(ack).encode('utf-8'), target)
                print(f"[Redundancy] Sent ack to primary at {target}")
            except Exception as e:
                print(f"[Redundancy] Failed to send ack to {self._redundancy_partner_ip}: {e}")
            
            # Shadow playback: sync with primary's state (only when in standby mode)
            if not self._redundancy_is_active:
                self._sync_with_primary(message, old_state)
            
            # Update UI periodically (every few heartbeats) to show partner state
            self.root.after(0, self._update_redundancy_status)
            
            # Note: Auto-release on heartbeat is disabled to prevent toggling.
            # Once backup takes over, it stays LIVE until manual release.
            # Primary reconnection is shown in status but doesn't auto-release.
        
        elif msg_type == 'ack':
            # Acknowledgment from backup (only process if we are primary)
            if self._redundancy_mode != 'primary':
                return  # Ignore acks if we're not primary
            self._redundancy_last_heartbeat = time.time()
            old_state = self._redundancy_partner_state
            self._redundancy_partner_state = message
            
            was_connected = self._redundancy_partner_connected
            if not self._redundancy_partner_connected:
                self._redundancy_partner_connected = True
                print(f"[Redundancy] Backup connected from {addr}")
            
            # Check if backup is currently active (has taken over)
            backup_is_active = message.get('is_active', False)
            
            # If backup is active, primary should go into shadow mode and sync with backup
            if backup_is_active:
                # Mark primary as not active (outputs disabled)
                if self._redundancy_is_active:
                    print("[Redundancy] Backup is active - primary entering shadow mode")
                    self._redundancy_is_active = False
                    # Mute audio when primary enters shadow mode
                    self.root.after(0, lambda: self._set_muted(True))
                
                # Sync with backup's playback state (shadow mode)
                self._sync_with_backup(message, old_state)
            
            # Trigger file sync check when backup connects or reconnects
            # Only sync files when BOTH primary and backup are stopped to avoid file locking issues
            # This handles: initial connection, backup software restart, network blip
            backup_is_playing = message.get('is_playing', False)
            both_stopped = not self.is_playing and not backup_is_playing
            if not was_connected and self._sync_home_folder and both_stopped:
                self._sync_state = "idle"  # Reset state for fresh check
                self.root.after(100, self._start_file_sync_check)
            
            # Update UI to show backup is connected
            self.root.after(0, self._update_redundancy_status)
        
        elif msg_type == 'takeover':
            # Backup is taking over (only process if we are primary)
            if self._redundancy_mode != 'primary':
                return  # Ignore takeover messages if we're not primary
            print(f"[Redundancy] Received TAKEOVER from backup at {addr}")
            self._redundancy_is_active = False
            self.root.after(0, self._update_redundancy_status)
        
        elif msg_type == 'release':
            # Backup is releasing control back (only process if we are primary)
            if self._redundancy_mode != 'primary':
                return  # Ignore release messages if we're not primary
            print(f"[Redundancy] Received RELEASE from backup at {addr}")
            self._redundancy_is_active = True
            
            # Unmute audio when primary regains control
            self.root.after(0, lambda: self._set_muted(False))
            
            # Check if backup was playing - if so, resume playback
            backup_playing = message.get('is_playing', False)
            backup_paused = message.get('is_paused', False)
            backup_cue = message.get('cue_index', -1)
            backup_playhead = message.get('playhead', 0.0)
            
            if backup_playing and backup_cue >= 0:
                # Resume playback from where backup left off
                print(f"[Redundancy] Resuming playback from backup: cue {backup_cue} at {backup_playhead:.2f}s (paused={backup_paused})")
                def resume_from_backup():
                    self._play_cue(backup_cue, start_position=backup_playhead)
                    # If backup was paused, pause primary after starting
                    if backup_paused:
                        self.root.after(100, self._pause_playback)
                self.root.after(0, resume_from_backup)
            else:
                self.root.after(0, self._update_redundancy_status)
        
        elif msg_type == 'force_failover':
            # Primary is requesting backup to take over immediately
            if self._redundancy_mode != 'backup':
                return  # Only backup handles this
            print(f"[Redundancy] Received FORCE_FAILOVER from primary at {addr}")
            self.root.after(0, self._handle_forced_takeover)
        
        elif msg_type == 'state_request':
            # Partner requesting current state
            self._send_state_response(addr)
        
        # File sync messages
        elif msg_type == 'file_manifest':
            self._handle_file_manifest(message, addr)
        
        elif msg_type == 'file_request':
            self._handle_file_request(message, addr)
        
        elif msg_type == 'file_data':
            self._handle_file_data(message, addr)
        
        elif msg_type == 'file_sync_complete':
            self._handle_file_sync_complete(message, addr)
    
    def _do_takeover(self):
        """Backup takes over as active."""
        print("[Redundancy] TAKEOVER - Backup becoming active!")
        self._redundancy_is_active = True
        self._redundancy_takeover_time = time.time()
        
        # Mark primary as disconnected since takeover means we lost contact
        self._redundancy_partner_connected = False
        
        # Send takeover notification to primary (in case it's still listening)
        try:
            msg = json.dumps({'type': 'takeover', 'timestamp': time.time()}).encode('utf-8')
            target = (self._redundancy_partner_ip, self._redundancy_partner_port)
            self._redundancy_socket.sendto(msg, target)
        except Exception:
            pass
        
        # Update UI on main thread
        self.root.after(0, self._on_takeover)
    
    def _on_takeover(self):
        """UI update after takeover (runs on main thread)."""
        self._update_redundancy_status()
        self._show_status("⚠️ TAKEOVER - Now active!", duration=10000)
        
        # Unmute audio when taking over (backup becomes active)
        self._set_muted(False)
        
        # Check if primary was armed - prefer the most recent partner_state (current heartbeat data)
        # since the last_playing_state only captures state when playing, which might be stale
        primary_armed = False
        if self._redundancy_partner_state:
            primary_armed = self._redundancy_partner_state.get('is_armed', False)
            print(f"[Redundancy] Partner state is_armed={primary_armed}")
        elif self._redundancy_last_playing_state:
            # Fallback to last playing state if partner_state is somehow empty
            primary_armed = self._redundancy_last_playing_state.get('is_armed', False)
            print(f"[Redundancy] Last playing state is_armed={primary_armed}")
        
        if primary_armed and not self._triggers_armed:
            print("[Redundancy] Primary was armed - auto-arming backup")
            self._start_trigger_listening()
        elif primary_armed:
            print("[Redundancy] Primary was armed - backup already armed")
        else:
            print(f"[Redundancy] Primary was not armed (partner_state={self._redundancy_partner_state}) - leaving backup disarmed")
        
        # If we're already playing (shadow playback), just continue - outputs are now enabled
        if self.is_playing:
            print(f"[Redundancy] Takeover while playing - continuing playback with outputs enabled")
            return
        
        # Check the LAST heartbeat to see if primary was playing when we lost contact
        # Only resume if the last heartbeat showed is_playing=True
        primary_was_playing = False
        if self._redundancy_partner_state:
            primary_was_playing = self._redundancy_partner_state.get('is_playing', False)
        
        print(f"[Redundancy] Takeover state: primary_was_playing={primary_was_playing}, cuesheet_loaded={self.cuesheet is not None}")
        
        if not primary_was_playing:
            # Primary was stopped when we lost contact - stay stopped
            print("[Redundancy] Primary was stopped - staying stopped")
            return
        
        # Primary was playing - resume from the last known playing state
        if self._redundancy_last_playing_state:
            last_cue = self._redundancy_last_playing_state.get('cue_index', -1)
            last_playhead = self._redundancy_last_playing_state.get('playhead', 0.0)
            
            print(f"[Redundancy] Last playing state: cue={last_cue}, playhead={last_playhead:.2f}s")
            
            if last_cue >= 0:
                if not self.cuesheet:
                    print("[Redundancy] WARNING: Cannot resume - no cuesheet loaded!")
                    return
                if last_cue >= len(self.cuesheet.cues):
                    print(f"[Redundancy] WARNING: Cue index {last_cue} out of range (cuesheet has {len(self.cuesheet.cues)} cues)")
                    return
                # Resume playback from where primary left off
                print(f"[Redundancy] Resuming playback: cue {last_cue} at {last_playhead:.2f}s")
                self._play_cue(last_cue, start_position=last_playhead)
        else:
            # No playing state recorded - stay stopped
            print("[Redundancy] No playing state to resume - staying stopped")
    
    def _flash_status_bar(self, count=3):
        """Flash the status bar to draw attention, then restore normal colors."""
        if count <= 0:
            # Restore normal colors when done flashing
            self.status_bar.configure(bg=self._c_panel_bg)
            self.mode_label.configure(bg=self._c_panel_bg)
            self.redundancy_indicator.configure(bg=self._c_panel_bg)
            return
        
        current_bg = self.status_bar.cget('bg')
        flash_bg = self.theme.warning if current_bg == self._c_panel_bg else self._c_panel_bg
        self.status_bar.configure(bg=flash_bg)
        self.mode_label.configure(bg=flash_bg)
        self.redundancy_indicator.configure(bg=flash_bg)
        
        self.root.after(200, lambda: self._flash_status_bar(count - 1))
    
    def _on_force_failover_press(self, event):
        """Handle mouse press on Force Failover button - starts 3 second timer."""
        self._force_failover_start_time = time.time()
        self.force_failover_btn.configure(bg="#7B1FA2", text="Hold 3s...")
        self._force_failover_job = self.root.after(100, self._update_force_failover_progress)
    
    def _on_force_failover_release(self, event):
        """Handle mouse release on Force Failover button - cancel if < 3 seconds."""
        if self._force_failover_job:
            self.root.after_cancel(self._force_failover_job)
            self._force_failover_job = None
        
        if self._force_failover_start_time:
            elapsed = time.time() - self._force_failover_start_time
            self._force_failover_start_time = None
            
            if elapsed >= 3.0:
                # 3 seconds held - execute force failover
                self._execute_force_failover()
            else:
                # Released too early - reset button
                self.force_failover_btn.configure(bg="#9C27B0", text="Force Failover")
    
    def _update_force_failover_progress(self):
        """Update the button text to show hold progress."""
        if not self._force_failover_start_time:
            return
        
        elapsed = time.time() - self._force_failover_start_time
        if elapsed >= 3.0:
            # 3 seconds reached while button still held
            self.force_failover_btn.configure(text="Releasing...")
            self._force_failover_start_time = None
            self.root.after(100, self._execute_force_failover)
        else:
            # Update progress display
            remaining = 3.0 - elapsed
            self.force_failover_btn.configure(text=f"Hold {remaining:.1f}s...")
            self._force_failover_job = self.root.after(100, self._update_force_failover_progress)
    
    def _execute_force_failover(self):
        """Execute the force failover - send message to backup."""
        print("[Redundancy] FORCE FAILOVER - Primary voluntarily releasing control to backup")
        
        # Send force_failover message to backup
        try:
            msg = json.dumps({
                'type': 'force_failover',
                'timestamp': time.time(),
                'is_playing': self.is_playing,
                'cue_index': self.current_cue_index,
                'playhead': self.playhead_pos,
                'is_armed': self._triggers_armed
            }).encode('utf-8')
            target = (self._redundancy_partner_ip, self._redundancy_partner_port)
            self._redundancy_socket.sendto(msg, target)
            print(f"[Redundancy] Sent FORCE_FAILOVER to backup at {target}")
        except Exception as e:
            print(f"[Redundancy] Failed to send FORCE_FAILOVER: {e}")
        
        # Primary becomes inactive (shadow mode)
        self._redundancy_is_active = False
        
        # Reset button and update UI
        self.force_failover_btn.configure(bg="#9C27B0", text="Force Failover")
        self._update_redundancy_status()
        self._show_status("Control transferred to backup", duration=5000)
    
    def _handle_forced_takeover(self):
        """Handle forced takeover request from primary (runs on main thread)."""
        print("[Redundancy] Handling FORCED TAKEOVER from primary")
        self._redundancy_is_active = True
        self._redundancy_takeover_time = time.time()
        
        # Send takeover acknowledgment to primary
        try:
            msg = json.dumps({'type': 'takeover', 'timestamp': time.time()}).encode('utf-8')
            target = (self._redundancy_partner_ip, self._redundancy_partner_port)
            self._redundancy_socket.sendto(msg, target)
        except Exception:
            pass
        
        # If primary was playing, we should already be in shadow playback
        # Just continue - outputs are now enabled
        if self.is_playing:
            print("[Redundancy] Forced takeover while playing - continuing with outputs enabled")
        
        self._update_redundancy_status()
        self._show_status("⚠️ FORCED TAKEOVER - Now active!", duration=10000)
        self._flash_status_bar()
    
    def _do_release(self):
        """Backup releases control back to primary."""
        print("[Redundancy] RELEASE - Returning control to primary")
        self._redundancy_is_active = False
        self._redundancy_takeover_time = None
        
        # Send release notification to primary with our current state
        try:
            msg = json.dumps({
                'type': 'release',
                'timestamp': time.time(),
                'is_playing': self.is_playing,
                'is_paused': getattr(self, '_is_paused', False),
                'cue_index': self.current_cue_index,
                'playhead': self.playhead_pos
            }).encode('utf-8')
            target = (self._redundancy_partner_ip, self._redundancy_partner_port)
            self._redundancy_socket.sendto(msg, target)
            print(f"[Redundancy] Sent RELEASE to primary at {target} (playing={self.is_playing}, paused={getattr(self, '_is_paused', False)}, cue={self.current_cue_index})")
        except Exception as e:
            print(f"[Redundancy] Failed to send RELEASE: {e}")
        
        # Update UI on main thread
        self.root.after(0, self._on_release)
    
    def _on_release(self):
        """UI update after release (runs on main thread)."""
        self._update_redundancy_status()
        self._show_status("Control returned to primary", duration=5000)
        
        # Mute audio when returning to standby mode
        self._set_muted(True)
        
        # Now in standby mode - sync with primary's state if available
        if self._redundancy_partner_state:
            primary_playing = self._redundancy_partner_state.get('is_playing', False)
            if not primary_playing and self.is_playing:
                # Primary is stopped but we're playing - stop to match
                print("[Redundancy] Stopping playback to sync with stopped primary")
                self._stop()
            elif primary_playing and not self.is_playing:
                # Primary is playing but we're stopped - start shadow playback
                primary_cue = self._redundancy_partner_state.get('cue_index', -1)
                primary_playhead = self._redundancy_partner_state.get('playhead', 0.0)
                if primary_cue >= 0:
                    print(f"[Redundancy] Starting shadow playback to sync with primary cue {primary_cue}")
                    self._shadow_start_playback(primary_cue, primary_playhead)
    
    def _sync_with_primary(self, state: dict, old_state: dict):
        """Shadow-sync backup with primary's playback state.
        
        This runs in standby mode to keep the backup ready for instant takeover.
        """
        primary_cue = state.get('cue_index', -1)
        primary_playing = state.get('is_playing', False)
        primary_paused = state.get('is_paused', False)
        primary_playhead = state.get('playhead', 0.0)
        
        old_cue = old_state.get('cue_index', -1) if old_state else -1
        old_playing = old_state.get('is_playing', False) if old_state else False
        old_paused = old_state.get('is_paused', False) if old_state else False
        
        # Detect state changes
        cue_changed = primary_cue != old_cue
        play_state_changed = primary_playing != old_playing
        pause_state_changed = primary_paused != old_paused
        
        # On first sync (old_state is None), also check if we need to start playing
        first_sync = old_state is None
        
        # Handle cue change: if primary switched to a different cue, we need to load it
        if cue_changed and primary_cue >= 0:
            # Schedule cue load on main thread
            self.root.after(0, lambda: self._shadow_load_cue(primary_cue))
        
        # Handle play state change OR first sync when primary is already playing
        if play_state_changed or (first_sync and primary_playing):
            if primary_playing and not self.is_playing:
                # Primary started playing - start shadow playback
                print(f"[Redundancy] Backup: Starting shadow playback to sync with primary cue {primary_cue} at {primary_playhead:.2f}s (first_sync={first_sync})")
                self.root.after(0, lambda: self._shadow_start_playback(primary_cue, primary_playhead))
            elif not primary_playing and self.is_playing:
                # Primary stopped - stop shadow playback
                self.root.after(0, self._shadow_stop_playback)
        
        # Handle pause state change
        if pause_state_changed and primary_playing:
            if primary_paused and not getattr(self, '_is_paused', False):
                # Primary paused - pause shadow playback
                print("[Redundancy] Backup: Syncing pause state with primary")
                self.root.after(0, self._pause_playback)
            elif not primary_paused and getattr(self, '_is_paused', False):
                # Primary resumed - resume shadow playback
                print("[Redundancy] Backup: Syncing resume state with primary")
                self.root.after(0, self._resume_playback)
        
        # If playing and not paused, periodically sync playhead (correct drift)
        elif primary_playing and self.is_playing and not primary_paused:
            # Compensate for network latency using timestamp
            msg_timestamp = state.get('timestamp', 0)
            if msg_timestamp > 0:
                network_delay = time.time() - msg_timestamp
                # Adjust playhead for network delay (clamp to reasonable range)
                network_delay = max(0, min(network_delay, 0.5))
                primary_playhead += network_delay
            
            # Only correct if drift is significant (> 100ms)
            drift = abs(self.playhead_pos - primary_playhead)
            if drift > 0.1:
                self.root.after(0, lambda ph=primary_playhead: self._shadow_sync_playhead(ph))
    
    def _sync_with_backup(self, state: dict, old_state: dict):
        """Shadow-sync primary with backup's playback state.
        
        This runs when primary reconnects while backup is active (has taken over).
        Primary plays audio in shadow mode to stay in sync, ready for when
        backup releases control back to primary.
        """
        backup_cue = state.get('cue_index', -1)
        backup_playing = state.get('is_playing', False)
        backup_paused = state.get('is_paused', False)
        backup_playhead = state.get('playhead', 0.0)
        
        old_cue = old_state.get('cue_index', -1) if old_state else -1
        old_playing = old_state.get('is_playing', False) if old_state else False
        old_paused = old_state.get('is_paused', False) if old_state else False
        
        # Detect state changes
        cue_changed = backup_cue != old_cue
        play_state_changed = backup_playing != old_playing
        pause_state_changed = backup_paused != old_paused
        
        # On first sync (old_state is None), also check if we need to start playing
        first_sync = old_state is None
        
        # Handle cue change: if backup switched to a different cue, we need to load it
        if cue_changed and backup_cue >= 0:
            # Schedule cue load on main thread
            self.root.after(0, lambda: self._shadow_load_cue(backup_cue))
        
        # Handle play state change OR first sync when backup is already playing
        if play_state_changed or (first_sync and backup_playing):
            if backup_playing and not self.is_playing:
                # Backup is playing - start shadow playback on primary
                print(f"[Redundancy] Primary syncing with backup: starting shadow playback cue {backup_cue} at {backup_playhead:.2f}s (first_sync={first_sync})")
                self.root.after(0, lambda: self._shadow_start_playback(backup_cue, backup_playhead))
            elif not backup_playing and self.is_playing:
                # Backup stopped - stop shadow playback on primary
                print("[Redundancy] Primary syncing with backup: stopping shadow playback")
                self.root.after(0, self._shadow_stop_playback)
        
        # Handle pause state change
        if pause_state_changed and backup_playing:
            if backup_paused and not getattr(self, '_is_paused', False):
                # Backup paused - pause shadow playback on primary
                print("[Redundancy] Primary syncing with backup: pausing shadow playback")
                self.root.after(0, self._pause_playback)
            elif not backup_paused and getattr(self, '_is_paused', False):
                # Backup resumed - resume shadow playback on primary
                print("[Redundancy] Primary syncing with backup: resuming shadow playback")
                self.root.after(0, self._resume_playback)
        
        # If both playing and not paused, periodically sync playhead (correct drift)
        elif backup_playing and self.is_playing and not backup_paused:
            # Compensate for network latency using timestamp
            msg_timestamp = state.get('timestamp', 0)
            if msg_timestamp > 0:
                network_delay = time.time() - msg_timestamp
                # Adjust playhead for network delay (clamp to reasonable range)
                network_delay = max(0, min(network_delay, 0.5))
                backup_playhead += network_delay
            
            # Only correct if drift is significant (> 100ms)
            drift = abs(self.playhead_pos - backup_playhead)
            if drift > 0.1:
                self.root.after(0, lambda ph=backup_playhead: self._shadow_sync_playhead(ph))
    
    def _shadow_load_cue(self, cue_index: int):
        """Load a cue for shadow playback (no outputs)."""
        if not self.cuesheet or cue_index < 0 or cue_index >= len(self.cuesheet.cues):
            return
        
        # Just select the cue in the UI, don't start playback
        try:
            item_id = f"cue_{cue_index}"
            if self.cue_tree.exists(item_id):
                self.cue_tree.selection_set(item_id)
                self.cue_tree.see(item_id)
        except Exception:
            pass
        print(f"[Redundancy] Shadow loaded cue {cue_index}")
    
    def _shadow_start_playback(self, cue_index: int, start_position: float):
        """Start shadow playback (outputs muted via _is_output_enabled)."""
        if not self.cuesheet:
            print(f"[Redundancy] Shadow playback failed: no cuesheet loaded")
            return
        if cue_index < 0 or cue_index >= len(self.cuesheet.cues):
            print(f"[Redundancy] Shadow playback failed: cue_index {cue_index} out of range (cuesheet has {len(self.cuesheet.cues)} cues)")
            return
        
        if self.is_playing:
            return  # Already playing
        
        # Start playback at the specified position
        # The _playback_loop will check _is_output_enabled() before sending any outputs
        self._play_cue(cue_index, start_position=start_position)
        print(f"[Redundancy] Shadow playback started cue {cue_index} at {start_position:.2f}s")
    
    def _shadow_stop_playback(self):
        """Stop shadow playback."""
        if self.is_playing:
            self._stop()
            print("[Redundancy] Shadow playback stopped")
    
    def _shadow_sync_playhead(self, target_position: float):
        """Sync playhead to match primary (correct drift)."""
        if hasattr(self, '_playback_start_time') and self.is_playing:
            # Adjust the start time to correct the playhead position
            import time as time_module
            current_elapsed = time_module.perf_counter() - self._playback_start_time
            drift = current_elapsed - target_position
            self._playback_start_time += drift
            
            # Seek video player to keep in sync (video has its own audio)
            if getattr(self, '_video_player', None) and getattr(self, 'video_file', None):
                try:
                    self._video_player.seek(target_position)
                    print(f"[Redundancy] Corrected drift: {drift:.3f}s (video synced)")
                except Exception as e:
                    print(f"[Redundancy] Video seek error: {e}")
            # Also seek audio player to keep in sync (audio-only cues)
            elif self.audio_player and self.audio_player.is_playing:
                self.audio_player.seek(target_position)
                print(f"[Redundancy] Corrected drift: {drift:.3f}s (audio synced)")
            else:
                print(f"[Redundancy] Corrected drift: {drift:.3f}s")
    
    def _send_state_response(self, addr):
        """Send current state to requesting partner."""
        try:
            state = {
                'type': 'state_response',
                'timestamp': time.time(),
                'cue_index': self.current_cue_index,
                'playhead': self.playhead_pos,
                'is_playing': self.is_playing,
                'cuesheet_path': self.cuesheet.file_path if self.cuesheet else None
            }
            packet = json.dumps(state).encode('utf-8')
            self._redundancy_socket.sendto(packet, addr)
        except Exception as e:
            print(f"[Redundancy] Failed to send state response: {e}")
    
    # ========== File Sync System ==========
    
    def _collect_external_files_to_home(self):
        """Collect any external files referenced by cues and copy them to home folder.
        
        This ensures all audio files and timeline files are in the home folder
        so they can be synced to the backup system.
        """
        if not self.cuesheet or not self._sync_home_folder:
            return
        
        if not os.path.isdir(self._sync_home_folder):
            os.makedirs(self._sync_home_folder, exist_ok=True)
        
        import shutil
        
        files_copied = 0
        
        for cue in self.cuesheet.cues:
            # Get paths from cue (handle both Cue objects and dicts)
            timeline_path = cue.timeline_path if hasattr(cue, 'timeline_path') else cue.get('timeline_path')
            audio_path = cue.audio_path if hasattr(cue, 'audio_path') else cue.get('audio_path')
            
            # Check timeline file
            if timeline_path and os.path.exists(timeline_path):
                if not self._is_in_home_folder(timeline_path):
                    new_path = self._copy_to_home_folder(timeline_path)
                    if new_path:
                        if hasattr(cue, 'timeline_path'):
                            cue.timeline_path = new_path
                        else:
                            cue['timeline_path'] = new_path
                        files_copied += 1
                        
                        # Also copy the .meta file if it exists
                        meta_path = timeline_path + ".meta"
                        if os.path.exists(meta_path):
                            meta_new = self._copy_to_home_folder(meta_path)
                            if meta_new:
                                files_copied += 1
                                # Check for audio inside the .meta file
                                self._collect_meta_audio_to_home(meta_new)
                else:
                    # Timeline is in home folder, but check .meta for external audio
                    meta_path = timeline_path + ".meta"
                    if os.path.exists(meta_path):
                        self._collect_meta_audio_to_home(meta_path)
            
            # Check audio file (for audio-only cues)
            if audio_path and os.path.exists(audio_path):
                if not self._is_in_home_folder(audio_path):
                    new_path = self._copy_to_home_folder(audio_path)
                    if new_path:
                        if hasattr(cue, 'audio_path'):
                            cue.audio_path = new_path
                        else:
                            cue['audio_path'] = new_path
                        files_copied += 1
        
        if files_copied > 0:
            print(f"[FileSync] Copied {files_copied} external file(s) to home folder")
            # Save cuesheet with updated paths
            if self.cuesheet.file_path:
                self.cuesheet.save()
    
    def _is_in_home_folder(self, filepath: str) -> bool:
        """Check if a file path is inside the home folder."""
        if not self._sync_home_folder:
            return False
        try:
            relpath = os.path.relpath(filepath, self._sync_home_folder)
            return not relpath.startswith('..')
        except ValueError:
            return False  # Different drive on Windows
    
    def _copy_to_home_folder(self, filepath: str) -> Optional[str]:
        """Copy a file to the home folder. Returns new path or None on failure."""
        import shutil
        
        if not os.path.exists(filepath):
            return None
        
        filename = os.path.basename(filepath)
        dest_path = os.path.join(self._sync_home_folder, filename)
        
        # Handle name collision
        if os.path.exists(dest_path) and not os.path.samefile(filepath, dest_path):
            # File exists but is different - add a number suffix
            base, ext = os.path.splitext(filename)
            counter = 1
            while os.path.exists(dest_path):
                dest_path = os.path.join(self._sync_home_folder, f"{base}_{counter}{ext}")
                counter += 1
        
        try:
            if not os.path.exists(dest_path):
                shutil.copy2(filepath, dest_path)
                print(f"[FileSync] Copied external file to home: {filename}")
            return dest_path
        except Exception as e:
            print(f"[FileSync] Failed to copy {filepath}: {e}")
            return None
    
    def _collect_meta_audio_to_home(self, meta_path: str):
        """Check a .meta file for audio path and copy if external."""
        try:
            with open(meta_path, 'r', encoding='utf-8') as f:
                meta_data = json.load(f)
            
            audio_path = meta_data.get('audio_file')
            if audio_path and os.path.exists(audio_path):
                if not self._is_in_home_folder(audio_path):
                    new_audio = self._copy_to_home_folder(audio_path)
                    if new_audio:
                        # Update the .meta file with new audio path
                        meta_data['audio_file'] = new_audio
                        with open(meta_path, 'w', encoding='utf-8') as f:
                            json.dump(meta_data, f, indent=2)
                        print(f"[FileSync] Updated .meta with home folder audio path")
        except Exception as e:
            print(f"[FileSync] Error processing meta file {meta_path}: {e}")
    
    def _generate_file_manifest(self) -> Dict[str, str]:
        """Generate a manifest of files in the home folder with their checksums.
        
        Returns dict mapping relative file paths to their MD5 checksums.
        Only includes timeline-related files: .timeline, .meta, .cuesheet, .wav, .mp3, .ogg, .flac, .aiff
        """
        import hashlib
        
        manifest = {}
        if not self._sync_home_folder or not os.path.isdir(self._sync_home_folder):
            return manifest
        
        # File extensions to sync
        sync_extensions = {'.timeline', '.meta', '.cuesheet', '.wav', '.mp3', '.ogg', '.flac', '.aiff', '.aif'}
        
        for root, dirs, files in os.walk(self._sync_home_folder):
            # Skip hidden directories and common non-essential dirs
            dirs[:] = [d for d in dirs if not d.startswith('.') and d not in {'__pycache__', '.git'}]
            
            for filename in files:
                ext = os.path.splitext(filename)[1].lower()
                if ext not in sync_extensions:
                    continue
                
                filepath = os.path.join(root, filename)
                relpath = os.path.relpath(filepath, self._sync_home_folder)
                
                try:
                    # Calculate MD5 checksum
                    hasher = hashlib.md5()
                    with open(filepath, 'rb') as f:
                        while chunk := f.read(8192):
                            hasher.update(chunk)
                    manifest[relpath] = hasher.hexdigest()
                except Exception as e:
                    print(f"[FileSync] Error hashing {filepath}: {e}")
        
        return manifest
    
    def _get_file_size(self, relpath: str) -> int:
        """Get file size for a relative path in home folder."""
        if not self._sync_home_folder:
            return 0
        filepath = os.path.join(self._sync_home_folder, relpath)
        try:
            return os.path.getsize(filepath)
        except Exception:
            return 0
    
    def _on_force_sync_click(self):
        """Handle Force Sync button click - force file sync from primary to backup."""
        if self._redundancy_mode != 'primary':
            return
        if not self._redundancy_partner_connected:
            messagebox.showwarning("Not Connected", "Backup is not connected.")
            return
        if not self._sync_home_folder:
            messagebox.showwarning("No Home Folder", "Set a home folder first in Settings → Home Folder.")
            return
        
        # Reset sync state to allow re-sync
        self._sync_state = "idle"
        
        # Start the sync
        print("[FileSync] Force sync initiated by user")
        self._start_file_sync_check()
    
    def _start_file_sync_check(self):
        """Start checking files with partner when connected (runs on primary)."""
        if self._redundancy_mode != 'primary' or not self._sync_home_folder:
            return
        
        if self._sync_state in ('checking', 'syncing'):
            return  # Already in progress
        
        print("[FileSync] Starting file sync check...")
        self._sync_state = "checking"
        
        # First, collect any external files into home folder
        self._collect_external_files_to_home()
        self._sync_manifest = self._generate_file_manifest()
        
        # Get relative path of current cuesheet (if in home folder)
        cuesheet_relpath = None
        if self.cuesheet and self.cuesheet.file_path:
            try:
                cuesheet_relpath = os.path.relpath(self.cuesheet.file_path, self._sync_home_folder)
                # Only use if it's actually inside the home folder (not starting with ..)
                if cuesheet_relpath.startswith('..'):
                    cuesheet_relpath = None
            except ValueError:
                cuesheet_relpath = None  # Different drive on Windows
        
        # Send manifest to backup
        try:
            manifest_msg = {
                'type': 'file_manifest',
                'manifest': self._sync_manifest,
                'home_folder': os.path.basename(self._sync_home_folder),
                'cuesheet_relpath': cuesheet_relpath
            }
            packet = json.dumps(manifest_msg).encode('utf-8')
            target = (self._redundancy_partner_ip, self._redundancy_partner_port)
            self._redundancy_socket.sendto(packet, target)
            print(f"[FileSync] Sent manifest with {len(self._sync_manifest)} files")
        except Exception as e:
            print(f"[FileSync] Failed to send manifest: {e}")
            self._sync_state = "error"
        
        self.root.after(0, self._update_sync_status)
    
    def _handle_file_manifest(self, message: dict, addr):
        """Backup receives file manifest from primary and responds with needed files."""
        if self._redundancy_mode != 'backup':
            return
        
        primary_manifest = message.get('manifest', {})
        primary_home = message.get('home_folder', '')
        self._sync_cuesheet_relpath = message.get('cuesheet_relpath')  # Store for later
        
        print(f"[FileSync] Received manifest with {len(primary_manifest)} files from primary")
        
        # Generate our own manifest
        our_manifest = self._generate_file_manifest()
        
        # Find files that need syncing (different or missing)
        files_needed = []
        for relpath, checksum in primary_manifest.items():
            if relpath not in our_manifest or our_manifest[relpath] != checksum:
                files_needed.append(relpath)
        
        # Send response with list of needed files
        try:
            response = {
                'type': 'file_request',
                'files_needed': files_needed,
                'total_files': len(files_needed)
            }
            packet = json.dumps(response).encode('utf-8')
            self._redundancy_socket.sendto(packet, addr)
            print(f"[FileSync] Requesting {len(files_needed)} files from primary")
            
            if files_needed:
                self._sync_state = "syncing"
                self._sync_files_total = len(files_needed)
                self._sync_files_done = 0
            else:
                self._sync_state = "synced"
                # Files already in sync - still need to load cuesheet if primary has one
                if self._sync_cuesheet_relpath:
                    self.root.after(100, self._load_synced_cuesheet)
            
            self.root.after(0, self._update_redundancy_status)
        except Exception as e:
            print(f"[FileSync] Failed to send file request: {e}")
    
    def _handle_file_request(self, message: dict, addr):
        """Primary receives list of files backup needs and starts sending them."""
        if self._redundancy_mode != 'primary':
            return
        
        files_needed = message.get('files_needed', [])
        total = message.get('total_files', 0)
        
        if not files_needed:
            # All files in sync
            print("[FileSync] All files are in sync!")
            self._sync_state = "synced"
            self.root.after(0, self._update_sync_status)
            return
        
        print(f"[FileSync] Backup needs {len(files_needed)} files")
        self._sync_state = "syncing"
        self._sync_files_total = len(files_needed)
        self._sync_files_done = 0
        self.root.after(0, self._update_sync_status)
        
        # Start sending files in a thread
        self._sync_thread = threading.Thread(
            target=self._send_files_to_backup,
            args=(files_needed, addr),
            daemon=True
        )
        self._sync_thread.start()
    
    def _send_files_to_backup(self, files: list, addr):
        """Send requested files to backup (runs in thread)."""
        import base64
        
        CHUNK_SIZE = 16384  # 16KB chunks - keeps base64+JSON under UDP limit
        
        for relpath in files:
            filepath = os.path.join(self._sync_home_folder, relpath)
            self._sync_current_file = relpath
            
            try:
                file_size = os.path.getsize(filepath)
                chunks_total = (file_size + CHUNK_SIZE - 1) // CHUNK_SIZE
                chunk_num = 0
                
                with open(filepath, 'rb') as f:
                    while True:
                        chunk = f.read(CHUNK_SIZE)
                        if not chunk:
                            break
                        
                        # Send chunk
                        msg = {
                            'type': 'file_data',
                            'path': relpath,
                            'chunk': chunk_num,
                            'total_chunks': chunks_total,
                            'data': base64.b64encode(chunk).decode('ascii'),
                            'is_last': len(chunk) < CHUNK_SIZE
                        }
                        packet = json.dumps(msg).encode('utf-8')
                        self._redundancy_socket.sendto(packet, addr)
                        chunk_num += 1
                        
                        # Brief delay to avoid overwhelming the network
                        time.sleep(0.01)
                
                print(f"[FileSync] Sent {relpath} ({chunks_total} chunks)")
                
            except Exception as e:
                print(f"[FileSync] Error sending {relpath}: {e}")
            
            self._sync_files_done += 1
            self.root.after(0, self._update_sync_status)
        
        # Send completion message
        try:
            complete_msg = {'type': 'file_sync_complete', 'total_sent': len(files)}
            packet = json.dumps(complete_msg).encode('utf-8')
            self._redundancy_socket.sendto(packet, addr)
        except Exception:
            pass
        
        self._sync_state = "synced"
        self._sync_current_file = ""
        self.root.after(0, self._update_sync_status)
        print("[FileSync] File sync complete!")
    
    def _handle_file_data(self, message: dict, addr):
        """Backup receives file data chunks from primary.
        
        Buffers chunks to handle UDP out-of-order delivery, then writes
        the complete file once all chunks are received.
        """
        if self._redundancy_mode != 'backup':
            return
        
        import base64
        
        relpath = message.get('path', '')
        chunk_num = message.get('chunk', 0)
        total_chunks = message.get('total_chunks', 1)
        data_b64 = message.get('data', '')
        is_last = message.get('is_last', False)
        
        if not relpath or not self._sync_home_folder:
            return
        
        try:
            # Decode chunk data
            data = base64.b64decode(data_b64)
            
            # Initialize buffer for this file if needed
            if relpath not in self._sync_file_chunks:
                self._sync_file_chunks[relpath] = {}
                self._sync_file_info[relpath] = total_chunks
            
            # Store this chunk in buffer
            self._sync_file_chunks[relpath][chunk_num] = data
            
            # Check if we have all chunks for this file
            received_chunks = len(self._sync_file_chunks[relpath])
            expected_chunks = self._sync_file_info[relpath]
            
            if received_chunks >= expected_chunks:
                # We have all chunks - write the complete file in order
                filepath = os.path.join(self._sync_home_folder, relpath)
                os.makedirs(os.path.dirname(filepath), exist_ok=True)
                
                with open(filepath, 'wb') as f:
                    for i in range(expected_chunks):
                        if i in self._sync_file_chunks[relpath]:
                            f.write(self._sync_file_chunks[relpath][i])
                        else:
                            print(f"[FileSync] Warning: Missing chunk {i} for {relpath}")
                
                print(f"[FileSync] Received {relpath} ({received_chunks} chunks)")
                self._sync_files_done += 1
                
                # Clean up buffer for this file
                del self._sync_file_chunks[relpath]
                del self._sync_file_info[relpath]
                
                self.root.after(0, self._update_redundancy_status)
                
        except Exception as e:
            print(f"[FileSync] Error receiving {relpath}: {e}")
    
    def _handle_file_sync_complete(self, message: dict, addr):
        """Backup receives sync complete notification from primary."""
        if self._redundancy_mode != 'backup':
            return
        
        total_received = message.get('total_sent', 0)
        print(f"[FileSync] Sync complete - received {total_received} files")
        self._sync_state = "synced"
        self.root.after(0, self._update_redundancy_status)
        
        # Rebase audio paths in all .meta files to point to local home folder
        self._rebase_meta_audio_paths_to_home()
        
        # Auto-load/reload the cuesheet from our home folder
        # Force reload if files were actually transferred (cuesheet may have been updated)
        force_reload = total_received > 0
        
        # First try the specific cuesheet that primary has loaded
        if hasattr(self, '_sync_cuesheet_relpath') and self._sync_cuesheet_relpath:
            self.root.after(100, lambda: self._load_synced_cuesheet(force_reload=force_reload))
        else:
            # No specific cuesheet from primary - find the most recent one in home folder
            self.root.after(100, lambda: self._load_most_recent_cuesheet(force_reload=force_reload))
    
    def _rebase_meta_audio_paths_to_home(self):
        """Rebase all audio paths in .meta files to point to local home folder.
        
        After syncing files from primary, .meta files may contain audio paths
        that reference the primary's file system. This method updates those
        paths to point to local copies in the backup's home folder.
        """
        if not self._sync_home_folder or not os.path.isdir(self._sync_home_folder):
            return
        
        rebased_count = 0
        
        # Find all .meta files in home folder
        for root, dirs, files in os.walk(self._sync_home_folder):
            dirs[:] = [d for d in dirs if not d.startswith('.')]
            
            for filename in files:
                if not filename.endswith('.meta'):
                    continue
                
                meta_path = os.path.join(root, filename)
                try:
                    with open(meta_path, 'r', encoding='utf-8') as f:
                        meta_data = json.load(f)
                    
                    audio_path = meta_data.get('audio_file')
                    if not audio_path:
                        continue
                    
                    # Check if audio path needs rebasing
                    audio_filename = os.path.basename(audio_path)
                    local_audio_path = os.path.join(self._sync_home_folder, audio_filename)
                    
                    # If the original path doesn't exist locally but we have the file in home folder
                    if not os.path.exists(audio_path) and os.path.exists(local_audio_path):
                        meta_data['audio_file'] = local_audio_path
                        with open(meta_path, 'w', encoding='utf-8') as f:
                            json.dump(meta_data, f, indent=2)
                        print(f"[FileSync] Rebased audio in {filename}: {audio_path} -> {local_audio_path}")
                        rebased_count += 1
                    # Also rebase if path exists but points outside home folder
                    elif os.path.exists(audio_path) and not self._is_in_home_folder(audio_path):
                        if os.path.exists(local_audio_path):
                            meta_data['audio_file'] = local_audio_path
                            with open(meta_path, 'w', encoding='utf-8') as f:
                                json.dump(meta_data, f, indent=2)
                            print(f"[FileSync] Rebased audio in {filename}: {audio_path} -> {local_audio_path}")
                            rebased_count += 1
                
                except Exception as e:
                    print(f"[FileSync] Error processing {meta_path}: {e}")
        
        if rebased_count > 0:
            print(f"[FileSync] Rebased {rebased_count} audio path(s) in .meta files")
    
    def _load_most_recent_cuesheet(self, force_reload: bool = False):
        """Find and load the most recently modified cuesheet from the home folder.
        
        Args:
            force_reload: If True, reload even if the same file is already loaded.
        """
        if not self._sync_home_folder or not os.path.isdir(self._sync_home_folder):
            print(f"[FileSync] No home folder set or invalid: {self._sync_home_folder}")
            return
        
        # Find all .cuesheet files in the home folder
        cuesheet_files = []
        for root, dirs, files in os.walk(self._sync_home_folder):
            for f in files:
                if f.endswith('.cuesheet'):
                    filepath = os.path.join(root, f)
                    try:
                        mtime = os.path.getmtime(filepath)
                        cuesheet_files.append((filepath, mtime))
                    except OSError:
                        pass
        
        if not cuesheet_files:
            print(f"[FileSync] No cuesheet files found in: {self._sync_home_folder}")
            return
        
        # Sort by modification time (newest first)
        cuesheet_files.sort(key=lambda x: x[1], reverse=True)
        most_recent = cuesheet_files[0][0]
        
        # Check if we already have this cuesheet loaded (skip unless force_reload)
        if not force_reload and self.cuesheet and self.cuesheet.file_path == most_recent:
            print(f"[FileSync] Most recent cuesheet already loaded: {most_recent}")
            return
        
        # Load the most recent cuesheet
        action = "Reloading" if force_reload else "Auto-loading"
        print(f"[FileSync] {action} most recent cuesheet: {most_recent}")
        try:
            self._load_cuesheet_file(most_recent)
            self._show_status(f"Loaded cuesheet: {os.path.basename(most_recent)}")
        except Exception as e:
            print(f"[FileSync] Error loading cuesheet: {e}")
    
    def _load_synced_cuesheet(self, force_reload: bool = False):
        """Load the cuesheet from our home folder that matches what primary has loaded.
        
        Args:
            force_reload: If True, reload even if the same file is already loaded.
        """
        if not self._sync_cuesheet_relpath or not self._sync_home_folder:
            # Fallback to most recent if no specific cuesheet specified
            self._load_most_recent_cuesheet(force_reload=force_reload)
            return
        
        # Build the full path in our home folder
        cuesheet_path = os.path.join(self._sync_home_folder, self._sync_cuesheet_relpath)
        
        # Check if file exists
        if not os.path.exists(cuesheet_path):
            print(f"[FileSync] Cuesheet not found at: {cuesheet_path}, trying most recent")
            self._load_most_recent_cuesheet(force_reload=force_reload)
            return
        
        # Check if we already have this cuesheet loaded (skip unless force_reload)
        if not force_reload and self.cuesheet and self.cuesheet.file_path == cuesheet_path:
            print(f"[FileSync] Cuesheet already loaded: {cuesheet_path}")
            return
        
        # Load the cuesheet
        action = "Reloading" if force_reload else "Auto-loading"
        print(f"[FileSync] {action} cuesheet: {cuesheet_path}")
        try:
            self._load_cuesheet_file(cuesheet_path)
            status_msg = "Reloaded" if force_reload else "Loaded"
            self._show_status(f"{status_msg} synced cuesheet: {os.path.basename(cuesheet_path)}")
        except Exception as e:
            print(f"[FileSync] Error loading cuesheet: {e}")
    
    def _is_sync_blocking_go(self) -> bool:
        """Check if file sync is blocking the GO button.
        
        Returns True if we're primary, connected to backup, have a home folder set,
        files are not yet in sync, AND we're not currently playing.
        
        If already playing, sync happens in background without blocking.
        This allows reconnection sync to not interrupt an active show.
        """
        if not self._redundancy_enabled:
            return False
        if self._redundancy_mode != 'primary':
            return False
        if not self._redundancy_partner_connected:
            return False
        if not self._sync_home_folder:
            return False
        
        # Don't block if already playing - sync can happen in background
        if self.is_playing:
            return False
        
        # Block if not synced and not playing
        return self._sync_state not in ('synced', 'idle')
    
    def _update_toolbar_color(self):
        """Update toolbar background color based on redundancy state.
        
        Color scheme:
        - Primary + Active = Green (#2e7d32)
        - Backup + Standby = Yellow/Amber (#f9a825)
        - Backup + Active (took over) = Green (#2e7d32)
        - Standalone or Primary Standby = Default theme color (strip hidden)
        """
        if not self._redundancy_enabled or self._redundancy_mode == 'standalone':
            # Standalone - hide the strip
            strip_bg = self.theme.transport_bg
            strip_height = 0
            toolbar_fg = "#ffffff" if self.theme.bg.lower() in ('#1e1e1e', '#252526', '#2d2d2d') else "#000000"
        elif self._redundancy_mode == 'primary':
            if self._redundancy_is_active:
                # Primary and LIVE - Green strip
                strip_bg = "#2e7d32"  # Dark green
                strip_height = 12
                toolbar_fg = "#ffffff"
            else:
                # Primary in standby (backup took over) - Amber strip
                strip_bg = "#f9a825"  # Amber yellow
                strip_height = 12
                toolbar_fg = "#000000"
        else:  # backup
            if self._redundancy_is_active:
                # Backup took over and is LIVE - Green strip
                strip_bg = "#2e7d32"  # Dark green
                strip_height = 12
                toolbar_fg = "#ffffff"
            else:
                # Backup in standby - Yellow/Amber strip
                strip_bg = "#f9a825"  # Amber yellow
                strip_height = 12
                toolbar_fg = "#000000"
        
        # Update the redundancy status strip
        if hasattr(self, 'redundancy_strip'):
            self.redundancy_strip.configure(bg=strip_bg, height=strip_height)
        
        # Keep transport frame colors as default theme
        self.transport_frame.configure(bg=self.theme.transport_bg)
        self.fader_frame.configure(bg=self.theme.transport_bg)
        fader_fg = "#ffffff" if self.theme.bg.lower() in ('#1e1e1e', '#252526', '#2d2d2d') else "#000000"
        self.fader_title_label.configure(bg=self.theme.transport_bg, fg=fader_fg)
        self.intensity_slider.configure(bg=self.theme.transport_bg, fg=fader_fg)
        self.intensity_label.configure(bg=self.theme.transport_bg, fg=fader_fg)
        self.lock_indicator.configure(bg=self.theme.transport_bg)
    
    def _update_redundancy_status(self):
        """Update the redundancy status indicator in the UI."""
        if not self._redundancy_enabled or self._redundancy_mode == 'standalone':
            # Standalone mode
            self.mode_label.configure(text="STANDALONE", fg=self.theme.panel_fg)
            self.redundancy_indicator.configure(text="", fg=self.theme.panel_fg)
            # Hide release button in standalone
            if hasattr(self, 'release_btn') and self.release_btn.winfo_ismapped():
                self.release_btn.pack_forget()
            # Hide force failover button in standalone
            if hasattr(self, 'force_failover_btn') and self.force_failover_btn.winfo_ismapped():
                self.force_failover_btn.pack_forget()
            # Reset toolbar color to default in standalone
            self._update_toolbar_color()
            # Enable transport buttons in standalone
            self._update_transport_state()
            return
        
        # Update connection indicator based on our mode
        if self._redundancy_partner_connected:
            partner_state = self._redundancy_partner_state
            partner_playing = partner_state.get('is_playing', False)
            partner_cue = partner_state.get('cue_index', -1)
            partner_mode = partner_state.get('mode', '')
            
            if self._redundancy_mode == 'primary':
                # We're primary, show backup status
                if partner_playing:
                    self.redundancy_indicator.configure(
                        text=f"🔗 Backup: Synced (Cue {partner_cue})",
                        fg=self.theme.success)
                else:
                    self.redundancy_indicator.configure(
                        text="🔗 Backup: Connected",
                        fg="#2196F3")  # Blue
            else:
                # We're backup, show primary status
                if partner_playing:
                    self.redundancy_indicator.configure(
                        text=f"🔗 Primary: Playing Cue {partner_cue}",
                        fg=self.theme.success)
                else:
                    self.redundancy_indicator.configure(
                        text="🔗 Primary: Connected",
                        fg="#2196F3")  # Blue
        else:
            if self._redundancy_mode == 'primary':
                self.redundancy_indicator.configure(
                    text="⚠ Backup: Not Connected",
                    fg=self.theme.warning)
            else:
                self.redundancy_indicator.configure(
                    text="⚠ Primary: Not Connected",
                    fg=self.theme.warning)
        
        # Update mode label
        if self._redundancy_mode == 'primary':
            if self._redundancy_is_active:
                if self._redundancy_partner_connected:
                    self.mode_label.configure(text="PRIMARY ● SYNC", fg="#2196F3")  # Blue
                else:
                    self.mode_label.configure(text="PRIMARY ● LIVE", fg=self.theme.success)
            else:
                # Primary but backup took over
                self.mode_label.configure(text="PRIMARY ○ STANDBY", fg=self.theme.warning)
        else:  # backup
            if self._redundancy_is_active:
                # Backup is active (took over)
                self.mode_label.configure(text="BACKUP ● LIVE", fg="#FF9800")  # Orange
            else:
                if self._redundancy_partner_connected:
                    self.mode_label.configure(text="BACKUP ○ STANDBY", fg=self.theme.warning)
                else:
                    self.mode_label.configure(text="BACKUP ○ WAITING", fg=self.theme.panel_fg)
        
        # Update toolbar background color based on redundancy state
        self._update_toolbar_color()
        
        # Show/hide Release button - only visible when backup is LIVE and primary is connected
        if hasattr(self, 'release_btn'):
            if (self._redundancy_mode == 'backup' and 
                self._redundancy_is_active and 
                self._redundancy_partner_connected and
                self._redundancy_enabled):
                # Show the release button
                if not self.release_btn.winfo_ismapped():
                    self.release_btn.pack(side="left", padx=(0, 10), before=self.file_label)
            else:
                # Hide the release button
                if self.release_btn.winfo_ismapped():
                    self.release_btn.pack_forget()
        
        # Show/hide Force Failover button - only visible when primary is LIVE and backup is connected
        if hasattr(self, 'force_failover_btn'):
            if (self._redundancy_mode == 'primary' and 
                self._redundancy_is_active and 
                self._redundancy_partner_connected and
                self._redundancy_enabled):
                # Show the force failover button
                if not self.force_failover_btn.winfo_ismapped():
                    self.force_failover_btn.pack(side="left", padx=(0, 10), before=self.file_label)
            else:
                # Hide the force failover button
                if self.force_failover_btn.winfo_ismapped():
                    self.force_failover_btn.pack_forget()
        
        # Show/hide Force Sync button - visible when primary is connected to backup and home folder is set
        if hasattr(self, 'force_sync_btn'):
            if (self._redundancy_mode == 'primary' and 
                self._redundancy_partner_connected and
                self._redundancy_enabled and
                self._sync_home_folder):
                # Show the force sync button
                if not self.force_sync_btn.winfo_ismapped():
                    self.force_sync_btn.pack(side="left", padx=(0, 10), before=self.file_label)
            else:
                # Hide the force sync button
                if self.force_sync_btn.winfo_ismapped():
                    self.force_sync_btn.pack_forget()
        
        # Update file sync status
        self._update_sync_status()
        
        # Enable/disable transport buttons based on redundancy state
        # Buttons should be disabled when backup is in STANDBY mode
        self._update_transport_state()
        
        # Auto-mute based on redundancy state:
        # - Primary active: unmuted
        # - Primary in shadow (backup took over): muted
        # - Backup standby: muted
        # - Backup active (took over): unmuted
        if self._redundancy_mode == 'primary':
            should_mute = not self._redundancy_is_active  # Mute when in shadow mode
        else:  # backup
            should_mute = not self._redundancy_is_active  # Mute when in standby
        
        # Only change if different to avoid UI flicker
        if self._audio_muted != should_mute:
            self._set_muted(should_mute)
    
    def _update_sync_status(self):
        """Update the file sync status indicator."""
        if not self._redundancy_enabled or self._redundancy_mode == 'standalone':
            self.sync_indicator.configure(text="", fg=self.theme.panel_fg)
            return
        
        if not self._redundancy_partner_connected:
            self.sync_indicator.configure(text="", fg=self.theme.panel_fg)
            return
        
        # Show sync status for both primary and backup (if home folder is set)
        if not self._sync_home_folder:
            self.sync_indicator.configure(text="", fg=self.theme.panel_fg)
            return
        
        if self._sync_state == "idle":
            self.sync_indicator.configure(text="", fg=self.theme.panel_fg)
        elif self._sync_state == "checking":
            self.sync_indicator.configure(text="🔍 Checking files...", fg="#2196F3")
        elif self._sync_state == "syncing":
            if self._sync_files_total > 0:
                progress = int((self._sync_files_done / self._sync_files_total) * 100)
                if self._redundancy_mode == 'primary':
                    self.sync_indicator.configure(
                        text=f"📤 Syncing... {progress}%",
                        fg="#FF9800")  # Orange
                else:
                    self.sync_indicator.configure(
                        text=f"📥 Receiving... {progress}%",
                        fg="#FF9800")  # Orange
            else:
                if self._redundancy_mode == 'primary':
                    self.sync_indicator.configure(text="📤 Syncing...", fg="#FF9800")
                else:
                    self.sync_indicator.configure(text="📥 Receiving...", fg="#FF9800")
        elif self._sync_state == "synced":
            self.sync_indicator.configure(text="✅ Files In Sync", fg=self.theme.success)
        elif self._sync_state == "error":
            self.sync_indicator.configure(text="❌ Sync Error", fg=self.theme.error)
    
    def _is_output_enabled(self) -> bool:
        """Check if control outputs (Art-Net, MIDI, OSC, TTS) should be active.
        
        Note: Audio is NOT gated - it plays on both primary and backup
        for sync and monitoring purposes.
        
        Returns True if:
        - Redundancy is disabled (standalone)
        - We are the active player (primary or backup after takeover)
        """
        if not self._redundancy_enabled or self._redundancy_mode == 'standalone':
            return True
        return self._redundancy_is_active
    
    def _update_transport_state(self):
        """Enable or disable transport buttons based on redundancy state.
        
        Buttons are disabled when:
        - Backup is in STANDBY mode (not active)
        - Primary is in STANDBY mode (backup took over)
        - Primary is syncing files to backup
        This prevents accidental control from the standby unit or during sync.
        """
        # Determine if transport should be enabled
        # Enabled when: standalone, or active (primary LIVE or backup LIVE)
        should_enable_controls = True
        if self._redundancy_enabled:
            if self._redundancy_mode == 'backup':
                should_enable_controls = self._redundancy_is_active  # Only enable when LIVE
            elif self._redundancy_mode == 'primary':
                should_enable_controls = self._redundancy_is_active  # Only enable when LIVE (not standby)
        
        # Also disable if file sync is blocking (primary syncing to backup)
        if self._is_sync_blocking_go():
            should_enable_controls = False

        control_state = "normal" if should_enable_controls else "disabled"
        nav_state = "normal" if (self.cuesheet and getattr(self.cuesheet, 'cues', None)) else "disabled"
        
        # Gray out colors for disabled state
        disabled_bg = "#3a3a3a"
        disabled_fg = "#666666"
        
        # Update transport control buttons (output-affecting actions)
        control_buttons = [
            ('go_btn', self.theme.transport_play, "#ffffff"),
            ('stop_btn', self.theme.transport_stop, "#ffffff"),
            ('panic_btn', self.theme.error, "#ffffff"),
        ]
        
        for btn_name, normal_bg, normal_fg in control_buttons:
            btn = getattr(self, btn_name, None)
            if btn and btn.winfo_exists():
                btn.configure(state=control_state)
                if should_enable_controls:
                    btn.configure(bg=normal_bg, fg=normal_fg)
                else:
                    btn.configure(bg=disabled_bg, fg=disabled_fg)

        # Navigation buttons are safe (selection only) - keep enabled even when standby/syncing
        nav_buttons = [
            ('prev_btn', "#505050", "#ffffff"),
            ('next_btn', "#505050", "#ffffff"),
            ('skip_prev_btn', "#404040", "#ffffff"),
            ('skip_next_btn', "#404040", "#ffffff"),
        ]

        for btn_name, normal_bg, normal_fg in nav_buttons:
            btn = getattr(self, btn_name, None)
            if btn and btn.winfo_exists():
                btn.configure(state=nav_state)
                if nav_state == "normal":
                    btn.configure(bg=normal_bg, fg=normal_fg)
                else:
                    btn.configure(bg=disabled_bg, fg=disabled_fg)
    
    def _manual_takeover(self):
        """Manually force a takeover (for testing or emergency)."""
        if self._redundancy_mode == 'backup' and not self._redundancy_is_active:
            self._do_takeover()
        elif self._redundancy_mode == 'primary' and self._redundancy_is_active:
            # Primary can voluntarily release to backup
            self._redundancy_is_active = False
            self._update_redundancy_status()
            self._show_status("Control released to backup")
    
    def _show_osc_commands_help(self):
        """Show OSC commands help dialog."""
        dialog = tk.Toplevel(self.root)
        dialog.title("OSC Commands Reference")
        dialog.geometry("550x520")
        dialog.transient(self.root)
        dialog.grab_set()
        dialog.configure(bg=self._c_bg)
        
        # Main frame with padding
        frame = tk.Frame(dialog, bg=self._c_bg, padx=20, pady=15)
        frame.pack(fill="both", expand=True)
        
        # Title
        tk.Label(frame, text="Global OSC Commands", font=("Segoe UI", 14, "bold"),
                 bg=self._c_bg, fg=self._c_fg).pack(anchor="w", pady=(0, 5))
        tk.Label(frame, text="These commands work regardless of ARM state when OSC is enabled.",
                 font=("Segoe UI", 9), bg=self._c_bg, fg=self.theme.panel_fg).pack(anchor="w", pady=(0, 15))
        
        # Create text widget for commands
        text_frame = tk.Frame(frame, bg=self._c_bg)
        text_frame.pack(fill="both", expand=True)
        
        text = tk.Text(text_frame, wrap="word", bg=self._c_entry_bg, fg=self._c_entry_fg,
                       font=("Consolas", 10), relief="flat", padx=10, pady=10)
        scrollbar = ttk.Scrollbar(text_frame, orient="vertical", command=text.yview)
        text.configure(yscrollcommand=scrollbar.set)
        
        text.pack(side="left", fill="both", expand=True)
        scrollbar.pack(side="right", fill="y")
        
        # OSC commands content
        commands = """
TRANSPORT CONTROLS
─────────────────────────────────────────
/player/go              Fire next cue (GO)
/player/stop            Stop playback
/player/pause           Pause playback
/player/resume          Resume playback
/player/next            Select next cue
/player/previous        Select previous cue
/player/stopall         Stop all + blackout

CUE CONTROL
─────────────────────────────────────────
/player/cue/fire <num>  Fire cue by number
/player/cue/select <num> Select cue (no fire)

TRIGGER CONTROL
─────────────────────────────────────────
/player/arm             Arm triggers
/player/arm 0           Disarm triggers
/player/arm 1           Arm triggers
/player/disarm          Disarm triggers

AUDIO CONTROL
─────────────────────────────────────────
/player/mute            Mute audio
/player/mute 0          Unmute audio
/player/mute 1          Mute audio
/player/unmute          Unmute audio

TIMELINE-COMPATIBLE ALIASES
─────────────────────────────────────────
/timeline/play          Same as /player/go
/timeline/stop          Same as /player/stop
/timeline/pause         Same as /player/pause

NOTES
─────────────────────────────────────────
• Commands are case-insensitive
• Default OSC listen port: 8000
• Configure in Settings > OSC Settings
"""
        text.insert("1.0", commands.strip())
        text.configure(state="disabled")
        
        # Close button
        tk.Button(frame, text="Close", command=dialog.destroy,
                  bg=self._c_button_bg, fg=self._c_button_fg,
                  relief="flat", padx=20, pady=5).pack(pady=(15, 0))
    
    def _show_keyboard_shortcuts(self):
        """Show keyboard shortcuts help dialog."""
        dialog = tk.Toplevel(self.root)
        dialog.title("Keyboard Shortcuts")
        dialog.geometry("450x400")
        dialog.transient(self.root)
        dialog.grab_set()
        dialog.configure(bg=self._c_bg)
        
        # Main frame with padding
        frame = tk.Frame(dialog, bg=self._c_bg, padx=20, pady=15)
        frame.pack(fill="both", expand=True)
        
        # Title
        tk.Label(frame, text="Keyboard Shortcuts", font=("Segoe UI", 14, "bold"),
                 bg=self._c_bg, fg=self._c_fg).pack(anchor="w", pady=(0, 15))
        
        # Create text widget
        text_frame = tk.Frame(frame, bg=self._c_bg)
        text_frame.pack(fill="both", expand=True)
        
        text = tk.Text(text_frame, wrap="word", bg=self._c_entry_bg, fg=self._c_entry_fg,
                       font=("Consolas", 10), relief="flat", padx=10, pady=10)
        scrollbar = ttk.Scrollbar(text_frame, orient="vertical", command=text.yview)
        text.configure(yscrollcommand=scrollbar.set)
        
        text.pack(side="left", fill="both", expand=True)
        scrollbar.pack(side="right", fill="y")
        
        shortcuts = """
TRANSPORT
─────────────────────────────────────────
Space           GO (fire next cue)
Escape          Panic (stop all & blackout)

NAVIGATION
─────────────────────────────────────────
Up Arrow        Select previous cue
Down Arrow      Select next cue
Enter           Edit selected cue

FILE OPERATIONS
─────────────────────────────────────────
Ctrl+N          New cuesheet
Ctrl+O          Open cuesheet
Ctrl+S          Save cuesheet
Ctrl+Shift+S    Save cuesheet as...

EDITING
─────────────────────────────────────────
Delete          Delete selected cue

TRIGGERS
─────────────────────────────────────────
A               Arm/disarm trigger listening
"""
        text.insert("1.0", shortcuts.strip())
        text.configure(state="disabled")
        
        # Close button
        tk.Button(frame, text="Close", command=dialog.destroy,
                  bg=self._c_button_bg, fg=self._c_button_fg,
                  relief="flat", padx=20, pady=5).pack(pady=(15, 0))
    
    def _show_user_manual(self):
        """Show searchable user manual dialog."""
        dialog = tk.Toplevel(self.root)
        dialog.title("Timeline Player - User Manual")
        dialog.geometry("800x700")
        dialog.transient(self.root)
        dialog.configure(bg=self._c_bg)
        
        # Main frame with padding
        frame = tk.Frame(dialog, bg=self._c_bg, padx=20, pady=15)
        frame.pack(fill="both", expand=True)
        
        # Title
        tk.Label(frame, text="Timeline Player User Manual", font=("Segoe UI", 16, "bold"),
                 bg=self._c_bg, fg=self._c_fg).pack(anchor="w", pady=(0, 5))
        
        # Search frame
        search_frame = tk.Frame(frame, bg=self._c_bg)
        search_frame.pack(fill="x", pady=(10, 15))
        
        tk.Label(search_frame, text="Search:", font=("Segoe UI", 10),
                 bg=self._c_bg, fg=self._c_fg).pack(side="left", padx=(0, 10))
        
        search_var = tk.StringVar()
        search_entry = tk.Entry(search_frame, textvariable=search_var, width=40,
                                bg=self._c_entry_bg, fg=self._c_entry_fg,
                                insertbackground=self._c_entry_fg, relief="flat")
        search_entry.pack(side="left", fill="x", expand=True, padx=(0, 10))
        
        match_label = tk.Label(search_frame, text="", font=("Segoe UI", 9),
                               bg=self._c_bg, fg=self.theme.panel_fg)
        match_label.pack(side="right")
        
        # Create text widget for manual
        text_frame = tk.Frame(frame, bg=self._c_bg)
        text_frame.pack(fill="both", expand=True)
        
        text = tk.Text(text_frame, wrap="word", bg=self._c_entry_bg, fg=self._c_entry_fg,
                       font=("Segoe UI", 10), relief="flat", padx=15, pady=15)
        scrollbar = ttk.Scrollbar(text_frame, orient="vertical", command=text.yview)
        text.configure(yscrollcommand=scrollbar.set)
        
        text.pack(side="left", fill="both", expand=True)
        scrollbar.pack(side="right", fill="y")
        
        # Configure text tags for formatting
        text.tag_configure("h1", font=("Segoe UI", 14, "bold"), spacing1=20, spacing3=10)
        text.tag_configure("h2", font=("Segoe UI", 12, "bold"), spacing1=15, spacing3=8)
        text.tag_configure("h3", font=("Segoe UI", 10, "bold"), spacing1=10, spacing3=5)
        text.tag_configure("highlight", background="#FFEB3B", foreground="#000000")
        text.tag_configure("code", font=("Consolas", 9), background="#333333")
        
        # Manual content
        manual_content = '''
OVERVIEW
════════════════════════════════════════════════════════════════════════════════

Timeline Player is a professional cue-based playback system designed for live 
events, theatrical productions, and broadcast applications. It plays back 
Timeline files created with Timeline Editor, executing audio, DMX lighting 
(Art-Net), OSC, MIDI, and TTS cues with precise timing.

Key Features:
• Cue-based playback with auto-follow and manual GO triggers
• Art-Net DMX output for lighting control
• OSC and MIDI trigger input/output
• Redundant backup system with automatic failover
• File synchronization between primary and backup systems


GETTING STARTED
════════════════════════════════════════════════════════════════════════════════

1. Loading a Cuesheet
   File > Open Cuesheet (Ctrl+O) to load a .cuesheet file.
   The cue list will populate with all cues from the file.

2. Basic Playback
   • Press the GO button or Spacebar to fire the next cue
   • Press STOP or Escape to stop playback
   • Use the progress bar to scrub through the current cue

3. Navigation
   • Click on any cue in the list to select it
   • Use Up/Down arrows to navigate between cues
   • PREV/NEXT buttons navigate through cues and markers


CUE LIST
════════════════════════════════════════════════════════════════════════════════

The cue list displays all cues in the current cuesheet:

Column          Description
──────────────  ───────────────────────────────────────────────────────────────
#               Cue number (can contain decimals like 1.5)
Name            Descriptive name for the cue
Duration        Length of the cue's audio/timeline
Follow          Auto-follow behavior (see below)
Status          Current playback state

Cue States:
• READY     - Cue is loaded and ready to fire
• RUNNING   - Cue is currently playing
• COMPLETE  - Cue has finished playing

Follow Modes:
• Manual    - Wait for GO command to fire next cue
• Auto      - Automatically fire next cue when this one completes
• Time      - Fire next cue after specified delay


TRANSPORT CONTROLS
════════════════════════════════════════════════════════════════════════════════

Button          Action                          Notes
──────────────  ──────────────────────────────  ────────────────────────────────
|◀ SKIP         Jump to previous cue            Parent cues only
◀◀ PREV         Select previous item            Includes markers
⏹ STOP          Stop playback                   Single click
▶ GO            Fire selected cue               Main action button
▶▶ NEXT         Select next item                Includes markers
▶| SKIP         Jump to next cue                Parent cues only
⚠ PANIC         Emergency stop + blackout       HOLD 2 SECONDS to activate
🔊 MUTE         Toggle audio mute               HOLD 2 SECONDS to toggle

Master Fader:
The vertical slider on the right controls the global DMX intensity (0-100%).
All DMX output is scaled by this value.


TRIGGERS AND REMOTE CONTROL
════════════════════════════════════════════════════════════════════════════════

ARM Button:
The ARM button (top of screen) enables/disables trigger listening.
When ARMED (green), the system responds to incoming triggers.
When DISARMED (gray), external triggers are ignored.

OSC Triggers:
Each cue can have an OSC address assigned as a trigger.
When that address is received, the cue fires (if ARM is enabled).

MIDI Triggers:
Cues can be triggered by MIDI Note On, CC, or Program Change messages.
Configure the MIDI input device in Settings > MIDI Settings.

Global OSC Commands:
These work regardless of ARM state:
• /player/go          - Fire next cue
• /player/stop        - Stop playback
• /player/pause       - Pause playback
• /player/resume      - Resume playback
• /player/cue/fire N  - Fire cue number N
• /player/arm         - Arm triggers
• /player/disarm      - Disarm triggers
• /player/mute        - Mute audio
• /player/unmute      - Unmute audio


REDUNDANCY SYSTEM
════════════════════════════════════════════════════════════════════════════════

Timeline Player supports hot-standby redundancy with automatic failover.

Modes:
• Standalone  - No redundancy (default)
• Primary     - Active system, sends sync to backup
• Backup      - Standby system, receives sync from primary

Setup:
1. Go to Settings > Redundancy
2. Set Mode to "Primary" on the main system
3. Set Mode to "Backup" on the standby system
4. Enter the partner's IP address on both systems
5. Configure sync ports (default: 9999)

Failover Behavior:
• Backup automatically takes over if Primary heartbeat is lost
• Backup continues playback from where Primary stopped
• Primary can force failover using "Force Failover" button (hold 3s)
• Backup can release control back to Primary using "Release" button

File Sync:
When configured with a Home Folder, Primary automatically syncs files to Backup:
• Timeline files (.timeline)
• Audio files (mp3, wav, etc.)
• Cuesheet files (.cuesheet)

Audio Mute:
• Primary: Unmuted when active, muted when in shadow mode
• Backup: Muted in standby, unmuted when active (after takeover)
• Mute button requires 2-second hold to manually override


NETWORK SETTINGS
════════════════════════════════════════════════════════════════════════════════

Art-Net Output:
• Target IP: Destination for DMX packets (default: 255.255.255.255 broadcast)
• Network Interface: Select specific NIC or use all interfaces
• Universes: Configure which universes to output

OSC Settings:
• Listen Port: Port for incoming OSC (default: 8000)
• Output Address: Target for outgoing OSC messages
• Enable/disable OSC server

MIDI Settings:
• Input Device: Select MIDI input for triggers
• Output Device: Select MIDI output for sending


ACTIVITY MONITOR
════════════════════════════════════════════════════════════════════════════════

The right panel shows real-time I/O activity:

Art-Net:
• Packets sent counter
• Last universe transmitted

OSC:
• Last message received/sent

MIDI:
• Last note/CC/program received/sent

Triggers:
• Last trigger received
• Trigger activity indicator


KEYBOARD SHORTCUTS
════════════════════════════════════════════════════════════════════════════════

Key               Action
────────────────  ───────────────────────────────────────────────────────────────
Space             GO (fire next cue)
Escape            Stop playback
Up Arrow          Select previous cue
Down Arrow        Select next cue
Ctrl+N            New cuesheet
Ctrl+O            Open cuesheet
Ctrl+S            Save cuesheet
Ctrl+Shift+S      Save cuesheet as...
Delete            Delete selected cue


TROUBLESHOOTING
════════════════════════════════════════════════════════════════════════════════

No Audio Output:
• Check that an audio device is selected in Settings > Audio
• Verify the audio file exists and is accessible
• Check the MUTE button is not active
• Verify Master Fader is not at 0%

No DMX Output:
• Verify Art-Net target IP is correct
• Check network interface selection
• Ensure Master Fader is not at 0%
• In redundancy backup mode, DMX only outputs when LIVE

OSC Not Receiving:
• Check that the OSC server is enabled
• Verify the listen port matches sender configuration
• Ensure firewall allows incoming UDP on the configured port

Redundancy Not Connecting:
• Verify both systems have correct partner IP addresses
• Check that sync ports match (our port = partner's target)
• Ensure firewall allows UDP traffic between systems
• Try specifying the network interface explicitly

Audio Out of Sync (Redundancy):
• Sync correction occurs automatically when drift > 100ms
• Network latency is compensated using timestamps
• If persistent, check network quality between systems
'''
        
        text.insert("1.0", manual_content.strip())
        text.configure(state="disabled")
        
        # Search functionality
        def do_search(*args):
            search_term = search_var.get().strip().lower()
            
            # Remove previous highlights
            text.tag_remove("highlight", "1.0", "end")
            
            if not search_term:
                match_label.configure(text="")
                return
            
            # Find all matches
            matches = []
            start = "1.0"
            while True:
                pos = text.search(search_term, start, nocase=True, stopindex="end")
                if not pos:
                    break
                end = f"{pos}+{len(search_term)}c"
                text.tag_add("highlight", pos, end)
                matches.append(pos)
                start = end
            
            # Update match count
            if matches:
                match_label.configure(text=f"{len(matches)} matches found")
                # Scroll to first match
                text.see(matches[0])
            else:
                match_label.configure(text="No matches found")
        
        search_var.trace_add("write", do_search)
        search_entry.focus_set()
        
        # Close button
        btn_frame = tk.Frame(frame, bg=self._c_bg)
        btn_frame.pack(fill="x", pady=(15, 0))
        tk.Button(btn_frame, text="Close", command=dialog.destroy,
                  bg=self._c_button_bg, fg=self._c_button_fg,
                  relief="flat", padx=20, pady=5).pack(side="right")

    def _show_register(self):
        """Show license status and allow entering a license key."""
        from shared.licensing import show_license_dialog_tk
        def _on_activated():
            self._is_licensed = True
        self._is_licensed = show_license_dialog_tk(
            self._PLAYER_API_KEY, parent=self.root,
            app_label="Timeline Player", on_activated=_on_activated,
            unlicensed_message="Save and Open are disabled until registered.",
        )
        self._update_player_title()

    def _check_license_on_startup(self):
        """Show license dialog on startup if not licensed."""
        self._update_player_title()
        if not self._is_licensed:
            self._show_register()
        self._update_player_title()

    def _update_player_title(self, suffix=None):
        """Update window title, appending UNREGISTERED if not licensed."""
        if suffix:
            title = suffix
        elif self.cuesheet and self.cuesheet.file_path:
            name = os.path.basename(self.cuesheet.file_path)
            dirty = " *" if self._dirty else ""
            title = f"Timeline Player - {name}{dirty}"
        else:
            title = "Timeline Player"
        if not self._is_licensed:
            title += "  [UNREGISTERED]"
        self.root.title(title)

    def _require_license(self, action_description: str = "save or open files") -> bool:
        """Guard: returns True if licensed, else shows license dialog."""
        if self._is_licensed:
            return True
        from shared.licensing import require_license_tk
        def _on_activated():
            self._is_licensed = True
        result = require_license_tk(
            self._PLAYER_API_KEY, parent=self.root,
            app_label="Timeline Player",
            action_description=action_description,
            unlicensed_message="Save and Open are disabled until registered.",
        )
        if result:
            self._is_licensed = True
        return result

    def _show_about(self):
        """Show about dialog with build time."""
        import datetime
        
        # Try to read build time from build_info.json
        build_time_str = "Unknown"
        try:
            # In a PyInstaller frozen build, data files are in sys._MEIPASS
            if getattr(sys, 'frozen', False):
                here = os.path.join(sys._MEIPASS, 'player')
            else:
                here = os.path.dirname(__file__)
            bi_path = os.path.join(here, "build_info.json")
            if os.path.exists(bi_path):
                with open(bi_path, "r", encoding="utf-8") as f:
                    info = json.load(f)
                ts = info.get("build_time")
                if ts:
                    # Parse ISO format
                    s = str(ts)
                    if s.endswith('Z'):
                        s = s[:-1] + '+00:00'
                    dt = datetime.datetime.fromisoformat(s)
                    try:
                        dt_local = dt.astimezone()
                    except Exception:
                        dt_local = dt
                    build_time_str = dt_local.strftime("%Y-%m-%d %H:%M:%S")
        except Exception:
            pass
        
        # Read version from build_info.json
        version = self.VERSION
        try:
            # In a PyInstaller frozen build, data files are in sys._MEIPASS
            if getattr(sys, 'frozen', False):
                here = os.path.join(sys._MEIPASS, 'player')
            else:
                here = os.path.dirname(__file__)
            bi_path = os.path.join(here, "build_info.json")
            if os.path.exists(bi_path):
                with open(bi_path, "r", encoding="utf-8") as f:
                    bi = json.load(f)
                version = bi.get("version", version)
        except Exception:
            pass
        messagebox.showinfo("About Timeline Player",
                           f"Timeline Player v{version}\n\n"
                           f"Build: {build_time_str}\n\n"
                           "All rights reserved. This program is copyright and owned by Nanuvation.\n"
                           "Do not replicate or distribute without written permission.")
    
    # ========== Logging ==========

    # Levels sent to Appertini SDK (USAGE is local-only)
    _APPERTINI_LOG_LEVELS = {"ERROR", "WARNING", "DEBUG", "STARTUP"}
    # Map custom levels to server-accepted levels; tag with metadata
    _APPERTINI_LEVEL_MAP = {
        "STARTUP": "INFO",
    }

    def _log(self, level: str, message: str):
        """Log to file and optionally send to Appertini."""
        if self._logger:
            log_fn = getattr(self._logger, level.lower(), self._logger.info)
            log_fn(message)
        upper = level.upper()
        if self._appertini_client and upper in self._APPERTINI_LOG_LEVELS:
            try:
                sdk_level = self._APPERTINI_LEVEL_MAP.get(upper, upper)
                metadata = {"category": upper} if upper != sdk_level else None
                self._appertini_client.log(message, level=sdk_level, metadata=metadata)
            except Exception:
                pass

    def _flush_logs(self):
        """Flush any buffered log entries to Appertini."""
        if self._logger:
            for handler in self._logger.handlers:
                handler.flush()

    def _get_uptime_str(self):
        """Return a human-readable uptime string."""
        import time as _t
        elapsed = _t.time() - getattr(self, '_start_time', _t.time())
        h, rem = divmod(int(elapsed), 3600)
        m, s = divmod(rem, 60)
        return f"{h}h{m:02d}m{s:02d}s"

    # ========== Lifecycle ==========
    
    def _on_close(self):
        """Handle window close."""
        self._log("STARTUP", f"Application closing (cuesheet={'loaded' if self.cuesheet else 'none'})")
        # Save window geometry before closing
        self._save_window_geometry()
        
        # Check for unsaved changes
        if self._has_unsaved_changes():
            response = messagebox.askyesnocancel(
                "Unsaved Changes",
                "You have unsaved changes. Do you want to save before exiting?"
            )
            if response is None:  # Cancel
                return
            elif response:  # Yes - save
                self._save_cuesheet()
        
        if self.is_playing:
            self._stop()
        
        # Stop trigger listening
        if self._triggers_armed:
            self._stop_trigger_listening()
        
        # Stop redundancy system
        self._stop_redundancy()
        
        # Cleanup effect engine
        if self._effect_engine:
            try:
                self._effect_engine.stop()
            except Exception:
                pass
            self._effect_engine = None
        
        # Cleanup I/O
        if self.artnet_sender:
            self.artnet_sender.close()
        if self.osc_server:
            self.osc_server.stop()
        if self.midi_receiver:
            self.midi_receiver.stop()
        if self.midi_sender:
            self.midi_sender.close()
        
        # Cleanup video player
        if self._video_player:
            try:
                self._video_player.release()
            except Exception:
                pass
        
        self.settings.save()
        self._log("STARTUP", f"Application closed (uptime={self._get_uptime_str()})")
        self._flush_logs()
        self.root.destroy()

    def run(self):
        """Start the application."""
        # Catch Tk callback exceptions that sys.excepthook doesn't see
        def _tk_exception_handler(exc_type, exc_value, exc_tb):
            import traceback
            self._log("ERROR", f"Tk callback exception: {exc_type.__name__}: {exc_value}")
            tb_text = "".join(traceback.format_exception(exc_type, exc_value, exc_tb))
            self._log("ERROR", tb_text)
            if self._appertini_client:
                try:
                    self._appertini_client.report_error(
                        exc_value,
                        severity="high",
                        extra_context={
                            "action": "tk_callback_exception",
                            "error_type": exc_type.__name__,
                            "error_message": str(exc_value),
                            "traceback": tb_text,
                        }
                    )
                except Exception:
                    pass
        self.root.report_callback_exception = _tk_exception_handler
        import time as _t
        self._start_time = _t.time()
        import platform as _plat
        self._log("STARTUP", f"Application started v{self.VERSION} on {_plat.system()} {_plat.release()} (Python {_plat.python_version()})")
        self.root.mainloop()


if __name__ == "__main__":
    app = TimelinePlayerGUI()
    app.run()
