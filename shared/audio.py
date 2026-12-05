"""
Audio playback utilities for Timeline Editor and Timeline Player.

Provides:
- Audio file loading and metadata extraction
- Synchronized playback with callbacks
- Position tracking
- Multiple backend support (sounddevice, pygame fallback)
"""

import os
import threading
import time
from typing import Any, Callable, Dict, Optional, Tuple


# Try to import audio backends
HAS_SOUNDDEVICE = False
HAS_SOUNDFILE = False
HAS_NUMPY = False
HAS_MUTAGEN = False

try:
    import sounddevice as sd
    HAS_SOUNDDEVICE = True
except ImportError:
    pass

try:
    import soundfile as sf
    HAS_SOUNDFILE = True
except ImportError:
    pass

try:
    import numpy as np
    HAS_NUMPY = True
except ImportError:
    pass

try:
    import mutagen
    from mutagen.mp3 import MP3
    from mutagen.flac import FLAC
    from mutagen.oggvorbis import OggVorbis
    from mutagen.wave import WAVE
    HAS_MUTAGEN = True
except ImportError:
    pass


def audio_available() -> bool:
    """Check if audio playback is available."""
    return HAS_SOUNDDEVICE and HAS_SOUNDFILE and HAS_NUMPY


def get_audio_devices() -> Dict[str, Any]:
    """
    Get available audio output devices.
    
    Returns:
        Dict with 'outputs' list and 'default' index
    """
    result = {'outputs': [], 'default': None}
    
    if not HAS_SOUNDDEVICE:
        return result
    
    try:
        devices = sd.query_devices()
        default_output = sd.default.device[1]
        
        for i, dev in enumerate(devices):
            if dev['max_output_channels'] > 0:
                result['outputs'].append({
                    'index': i,
                    'name': dev['name'],
                    'channels': dev['max_output_channels'],
                    'sample_rate': dev['default_samplerate']
                })
                if i == default_output:
                    result['default'] = len(result['outputs']) - 1
    except Exception as e:
        print(f"Error querying audio devices: {e}")
    
    return result


def get_audio_duration(file_path: str) -> Optional[float]:
    """
    Get duration of an audio file in seconds.
    
    Args:
        file_path: Path to audio file
    
    Returns:
        Duration in seconds, or None if unable to determine
    """
    if not os.path.exists(file_path):
        return None
    
    # Try mutagen first (handles more formats)
    if HAS_MUTAGEN:
        try:
            ext = os.path.splitext(file_path)[1].lower()
            if ext == '.mp3':
                audio = MP3(file_path)
            elif ext == '.flac':
                audio = FLAC(file_path)
            elif ext == '.ogg':
                audio = OggVorbis(file_path)
            elif ext == '.wav':
                audio = WAVE(file_path)
            else:
                audio = mutagen.File(file_path)
            
            if audio and audio.info:
                return audio.info.length
        except Exception:
            pass
    
    # Try soundfile
    if HAS_SOUNDFILE:
        try:
            info = sf.info(file_path)
            return info.duration
        except Exception:
            pass
    
    return None


def get_audio_metadata(file_path: str) -> Dict[str, Any]:
    """
    Get metadata from an audio file.
    
    Args:
        file_path: Path to audio file
    
    Returns:
        Dict with 'duration', 'sample_rate', 'channels', 'title', 'artist'
    """
    result = {
        'duration': None,
        'sample_rate': None,
        'channels': None,
        'title': None,
        'artist': None,
        'album': None
    }
    
    if not os.path.exists(file_path):
        return result
    
    # Get technical info
    if HAS_SOUNDFILE:
        try:
            info = sf.info(file_path)
            result['duration'] = info.duration
            result['sample_rate'] = info.samplerate
            result['channels'] = info.channels
        except Exception:
            pass
    
    # Get tags
    if HAS_MUTAGEN:
        try:
            audio = mutagen.File(file_path, easy=True)
            if audio:
                if not result['duration'] and hasattr(audio, 'info'):
                    result['duration'] = audio.info.length
                
                result['title'] = audio.get('title', [None])[0]
                result['artist'] = audio.get('artist', [None])[0]
                result['album'] = audio.get('album', [None])[0]
        except Exception:
            pass
    
    return result


class AudioPlayer:
    """
    Thread-safe audio player with position tracking.
    
    Usage:
        player = AudioPlayer()
        player.load("music.wav")
        player.play()
        print(f"Position: {player.position:.2f}s")
        player.stop()
    """
    
    def __init__(self, device_index: Optional[int] = None):
        """
        Initialize audio player.
        
        Args:
            device_index: Output device index (None = default)
        """
        self.device_index = device_index
        
        self._file_path: Optional[str] = None
        self._data: Optional[Any] = None
        self._sample_rate: int = 44100
        self._channels: int = 2
        self._duration: float = 0.0
        
        self._stream: Optional[Any] = None
        self._position: float = 0.0
        self._frame_index: int = 0
        self._playing: bool = False
        self._speed: float = 1.0
        self._volume: float = 1.0  # Volume level 0.0 to 1.0
        self._muted: bool = False  # Mute state
        
        self._lock = threading.Lock()
        
        # Callbacks
        self.on_position_update: Optional[Callable[[float], None]] = None
        self.on_playback_complete: Optional[Callable[[], None]] = None
    
    def load(self, file_path: str) -> bool:
        """
        Load an audio file.
        
        Args:
            file_path: Path to audio file
        
        Returns:
            True if loaded successfully
        """
        if not audio_available():
            print("Audio playback not available")
            return False
        
        if not os.path.exists(file_path):
            print(f"File not found: {file_path}")
            return False
        
        with self._lock:
            self.stop_internal()
            
            try:
                self._data, self._sample_rate = sf.read(file_path, dtype='float32')
                
                # Ensure stereo
                if len(self._data.shape) == 1:
                    self._data = np.column_stack([self._data, self._data])
                
                self._channels = self._data.shape[1]
                self._duration = len(self._data) / self._sample_rate
                self._file_path = file_path
                self._position = 0.0
                self._frame_index = 0
                
                return True
                
            except Exception as e:
                print(f"Error loading audio: {e}")
                return False
    
    def play(self, start_position: float = 0.0, speed: float = 1.0) -> bool:
        """
        Start playback.
        
        Args:
            start_position: Start position in seconds
            speed: Playback speed multiplier
        
        Returns:
            True if playback started
        """
        if not audio_available() or self._data is None:
            return False
        
        with self._lock:
            self.stop_internal()
            
            self._speed = max(0.1, min(4.0, speed))
            self._position = max(0.0, min(self._duration, start_position))
            self._frame_index = int(self._position * self._sample_rate)
            self._playing = True
            
            try:
                def callback(outdata, frames, time_info, status):
                    try:
                        with self._lock:
                            if not self._playing:
                                outdata.fill(0)
                                return
                            
                            end_idx = self._frame_index + frames
                            
                            if end_idx > len(self._data):
                                # End of file
                                remaining = len(self._data) - self._frame_index
                                if remaining > 0:
                                    outdata[:remaining] = self._data[self._frame_index:]
                                outdata[remaining:].fill(0)
                                
                                self._playing = False
                                if self.on_playback_complete:
                                    threading.Thread(
                                        target=self.on_playback_complete,
                                        daemon=True
                                    ).start()
                            else:
                                outdata[:] = self._data[self._frame_index:end_idx]
                            
                            # Apply volume and mute
                            if self._muted:
                                outdata *= 0.0
                            else:
                                outdata *= self._volume
                            
                            self._frame_index = min(end_idx, len(self._data))
                            self._position = self._frame_index / self._sample_rate
                            
                            if self.on_position_update:
                                try:
                                    self.on_position_update(self._position)
                                except Exception:
                                    pass
                    except Exception:
                        try:
                            outdata.fill(0)
                        except Exception:
                            pass
                
                self._stream = sd.OutputStream(
                    samplerate=int(self._sample_rate * self._speed),
                    channels=self._channels,
                    callback=callback,
                    device=self.device_index,
                    blocksize=2048
                )
                self._stream.start()
                return True
                
            except Exception as e:
                print(f"Error starting playback: {e}")
                self._playing = False
                return False
    
    def stop_internal(self) -> None:
        """Stop playback without locking (internal use)."""
        self._playing = False
        if self._stream:
            try:
                self._stream.stop()
                self._stream.close()
            except Exception:
                pass
            self._stream = None
    
    def stop(self) -> None:
        """Stop playback."""
        with self._lock:
            self.stop_internal()
    
    def pause(self) -> None:
        """Pause playback (retains position)."""
        with self._lock:
            if self._stream:
                try:
                    self._stream.stop()
                except Exception:
                    pass
            self._playing = False
    
    def resume(self) -> bool:
        """Resume from current position."""
        return self.play(self._position, self._speed)
    
    def seek(self, position: float) -> None:
        """Seek to position in seconds."""
        with self._lock:
            self._position = max(0.0, min(self._duration, position))
            self._frame_index = int(self._position * self._sample_rate)
    
    def set_volume(self, volume: float) -> None:
        """Set volume level (0.0 to 1.0)."""
        with self._lock:
            self._volume = max(0.0, min(1.0, volume))
    
    def get_volume(self) -> float:
        """Get current volume level."""
        return self._volume
    
    def set_muted(self, muted: bool) -> None:
        """Set mute state."""
        with self._lock:
            self._muted = muted
    
    @property
    def muted(self) -> bool:
        """Check if audio is muted."""
        return self._muted
    
    @property
    def volume(self) -> float:
        """Current volume level."""
        return self._volume
    
    @property
    def position(self) -> float:
        """Current playback position in seconds."""
        return self._position
    
    @property
    def duration(self) -> float:
        """Total duration in seconds."""
        return self._duration
    
    @property
    def is_playing(self) -> bool:
        """Check if currently playing."""
        return self._playing
    
    @property
    def is_loaded(self) -> bool:
        """Check if a file is loaded."""
        return self._data is not None
    
    def unload(self) -> None:
        """Unload current audio file."""
        with self._lock:
            self.stop_internal()
            self._data = None
            self._file_path = None
            self._duration = 0.0
            self._position = 0.0
