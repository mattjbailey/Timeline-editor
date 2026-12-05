"""
Shared Settings Manager for Timeline Editor and Timeline Player.

Provides persistent JSON-based settings storage with a common interface.
Both applications use the same settings format but can have app-specific keys.
"""

import os
import json
import threading
from typing import Any, Dict, Optional


class SettingsManager:
    """
    Thread-safe settings manager with automatic persistence.
    
    Usage:
        settings = SettingsManager("~/.myapp_settings.json")
        settings.set("volume", 0.8)
        vol = settings.get("volume", 1.0)
        settings.save()
    """
    
    def __init__(self, settings_path: str, defaults: Optional[Dict[str, Any]] = None):
        """
        Initialize settings manager.
        
        Args:
            settings_path: Path to settings file (supports ~ expansion)
            defaults: Default values for settings
        """
        self._path = os.path.expanduser(settings_path)
        self._defaults = defaults or {}
        self._data: Dict[str, Any] = {}
        self._lock = threading.RLock()
        self._dirty = False
        self.load()
    
    def load(self) -> bool:
        """Load settings from file. Returns True if successful."""
        with self._lock:
            try:
                if os.path.exists(self._path):
                    with open(self._path, 'r', encoding='utf-8') as f:
                        self._data = json.load(f)
                    return True
            except Exception as e:
                print(f"Warning: Could not load settings from {self._path}: {e}")
            self._data = dict(self._defaults)
            return False
    
    def save(self) -> bool:
        """Save settings to file. Returns True if successful."""
        with self._lock:
            try:
                # Ensure directory exists
                dir_path = os.path.dirname(self._path)
                if dir_path and not os.path.exists(dir_path):
                    os.makedirs(dir_path, exist_ok=True)
                
                with open(self._path, 'w', encoding='utf-8') as f:
                    json.dump(self._data, f, indent=2)
                self._dirty = False
                return True
            except Exception as e:
                print(f"Warning: Could not save settings to {self._path}: {e}")
                return False
    
    def get(self, key: str, default: Any = None) -> Any:
        """Get a setting value."""
        with self._lock:
            return self._data.get(key, self._defaults.get(key, default))
    
    def __getitem__(self, key: str) -> Any:
        """Get a setting value using bracket notation."""
        return self.get(key)
    
    def set(self, key: str, value: Any, auto_save: bool = False) -> None:
        """Set a setting value."""
        with self._lock:
            self._data[key] = value
            self._dirty = True
            if auto_save:
                self.save()
    
    def __setitem__(self, key: str, value: Any) -> None:
        """Set a setting value using bracket notation."""
        self.set(key, value)
    
    def delete(self, key: str) -> bool:
        """Delete a setting. Returns True if key existed."""
        with self._lock:
            if key in self._data:
                del self._data[key]
                self._dirty = True
                return True
            return False
    
    def get_all(self) -> Dict[str, Any]:
        """Get all settings as a dictionary."""
        with self._lock:
            return dict(self._data)
    
    def update(self, data: Dict[str, Any], auto_save: bool = False) -> None:
        """Update multiple settings at once."""
        with self._lock:
            self._data.update(data)
            self._dirty = True
            if auto_save:
                self.save()
    
    @property
    def is_dirty(self) -> bool:
        """Check if settings have unsaved changes."""
        return self._dirty
    
    @property
    def path(self) -> str:
        """Get the settings file path."""
        return self._path


# Default settings for Timeline applications
TIMELINE_DEFAULTS = {
    # Network
    'network_interface': '0.0.0.0',
    'artnet_target': '255.255.255.255',
    
    # Audio
    'audio_device': None,
    'dmx_audio_sync_offset': 0.05,  # 50ms default latency compensation
    
    # Video
    'dmx_video_sync_offset': 0.05,  # 50ms default latency compensation for video
    
    # SMPTE
    'smpte_device': None,
    'smpte_fps': 30,
    
    # MIDI
    'midi_input_port': None,
    'midi_output_port': None,
    
    # OSC
    'osc_listen_port': 8000,
    'osc_interface': '0.0.0.0',
    
    # UI
    'theme': 'light',
    'show_dmx_monitor': True,
    
    # Recording
    'record_changes_only': True,
    
    # Player-specific (used by Timeline Player)
    'player_mode': 'primary',  # 'primary' or 'backup'
    'backup_sync_port': 9999,
    'auto_follow': False,
    'last_cuesheet': None,
}


def get_editor_settings() -> SettingsManager:
    """Get settings manager for Timeline Editor."""
    return SettingsManager(
        "~/.timeline_settings.json",
        defaults=TIMELINE_DEFAULTS
    )


def get_player_settings() -> SettingsManager:
    """Get settings manager for Timeline Player."""
    return SettingsManager(
        "~/.timeline_player_settings.json",
        defaults=TIMELINE_DEFAULTS
    )
