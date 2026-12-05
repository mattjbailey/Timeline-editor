# Shared modules for Timeline Editor and Timeline Player
# These provide common functionality for both applications

__version__ = "1.0.0"

# Settings
from .settings import SettingsManager, get_editor_settings, get_player_settings

# Art-Net
from .artnet import (
    ArtNetPacket, ArtNetSender, ArtNetReceiver,
    build_artnet_packet, parse_artnet_packet, ARTNET_PORT
)

# OSC
from .osc_io import OSCClient, OSCServer, osc_available

# MIDI
from .midi_io import (
    MIDISender, MIDIReceiver, 
    get_midi_outputs, get_midi_inputs, midi_available
)

# Timecode
from .timecode import (
    Timecode, FrameRate, TimecodeListener,
    seconds_to_timecode_string, timecode_string_to_seconds, format_time_display
)

# Audio
from .audio import (
    AudioPlayer, get_audio_devices, get_audio_duration, 
    get_audio_metadata, audio_available
)

# Cuesheet
from .cuesheet import (
    Cuesheet, Cue, Trigger, OutputAction,
    TriggerType, OutputType, CueState,
    create_timecode_trigger, create_midi_note_trigger,
    create_midi_cc_trigger, create_osc_trigger,
    create_osc_output, create_midi_note_output
)

# Theme
from .theme import (
    Theme, LIGHT_THEME, DARK_THEME, get_theme,
    apply_theme_to_tk, get_cue_color
)
