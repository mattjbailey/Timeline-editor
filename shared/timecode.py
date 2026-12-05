"""
Timecode utilities for Timeline Editor and Timeline Player.

Provides:
- SMPTE timecode parsing and formatting
- Frame rate handling (24, 25, 29.97df, 30)
- Timecode to seconds conversion
- LTC decoder integration helpers
"""

from typing import Optional, Tuple
from dataclasses import dataclass
from enum import Enum


class FrameRate(Enum):
    """Standard SMPTE frame rates."""
    FPS_24 = 24
    FPS_25 = 25
    FPS_29_97_DF = 29.97  # Drop-frame
    FPS_29_97_NDF = 29.97  # Non-drop-frame
    FPS_30 = 30
    FPS_30_DF = 30  # Drop-frame (rarely used)


@dataclass
class Timecode:
    """
    Represents a SMPTE timecode value.
    
    Attributes:
        hours: Hours (0-23)
        minutes: Minutes (0-59)
        seconds: Seconds (0-59)
        frames: Frames (0 to fps-1)
        fps: Frame rate
        drop_frame: Whether this is drop-frame timecode
    """
    hours: int = 0
    minutes: int = 0
    seconds: int = 0
    frames: int = 0
    fps: float = 30
    drop_frame: bool = False
    
    def __post_init__(self):
        """Validate and clamp values."""
        self.hours = max(0, min(23, int(self.hours)))
        self.minutes = max(0, min(59, int(self.minutes)))
        self.seconds = max(0, min(59, int(self.seconds)))
        max_frames = int(self.fps) - 1 if self.fps == int(self.fps) else int(self.fps)
        self.frames = max(0, min(max_frames, int(self.frames)))
    
    def to_seconds(self) -> float:
        """Convert timecode to seconds."""
        if self.drop_frame and self.fps in (29.97, 30):
            # Drop-frame calculation
            # 29.97 drops frames 0 and 1 at the start of each minute,
            # except every 10th minute
            total_minutes = self.hours * 60 + self.minutes
            drop_frames = 2 * (total_minutes - total_minutes // 10)
            
            total_frames = (
                self.hours * 3600 * 30 +
                self.minutes * 60 * 30 +
                self.seconds * 30 +
                self.frames -
                drop_frames
            )
            return total_frames / 29.97
        else:
            # Non-drop-frame
            return (
                self.hours * 3600 +
                self.minutes * 60 +
                self.seconds +
                self.frames / self.fps
            )
    
    def to_string(self, include_frames: bool = True) -> str:
        """
        Format as string.
        
        Args:
            include_frames: Whether to include frame number
        
        Returns:
            Formatted string like "01:23:45:12" or "01:23:45"
        """
        separator = ';' if self.drop_frame else ':'
        
        if include_frames:
            return f"{self.hours:02d}:{self.minutes:02d}:{self.seconds:02d}{separator}{self.frames:02d}"
        else:
            return f"{self.hours:02d}:{self.minutes:02d}:{self.seconds:02d}"
    
    def __str__(self) -> str:
        return self.to_string()
    
    def __repr__(self) -> str:
        return f"Timecode({self.to_string()}, fps={self.fps})"
    
    @classmethod
    def from_seconds(cls, seconds: float, fps: float = 30, 
                     drop_frame: bool = False) -> 'Timecode':
        """
        Create timecode from seconds.
        
        Args:
            seconds: Time in seconds
            fps: Frame rate
            drop_frame: Whether to use drop-frame format
        
        Returns:
            Timecode object
        """
        if drop_frame and fps in (29.97, 30):
            # Convert to frames at 29.97
            total_frames = int(seconds * 29.97)
            
            # Add back dropped frames
            d = total_frames // 17982  # Frames per 10 minutes at 29.97
            m = total_frames % 17982
            total_frames += 18 * d + 2 * ((m - 2) // 1798)
            
            frames = total_frames % 30
            total_seconds = total_frames // 30
            secs = total_seconds % 60
            total_minutes = total_seconds // 60
            mins = total_minutes % 60
            hours = total_minutes // 60
        else:
            # Non-drop-frame
            total_frames = int(seconds * fps)
            frames = int(total_frames % fps)
            total_seconds = int(seconds)
            secs = total_seconds % 60
            mins = (total_seconds // 60) % 60
            hours = total_seconds // 3600
        
        return cls(
            hours=hours,
            minutes=mins,
            seconds=secs,
            frames=frames,
            fps=fps,
            drop_frame=drop_frame
        )
    
    @classmethod
    def from_string(cls, tc_string: str, fps: float = 30) -> Optional['Timecode']:
        """
        Parse timecode from string.
        
        Args:
            tc_string: String like "01:23:45:12" or "01:23:45;12"
            fps: Frame rate to use
        
        Returns:
            Timecode object or None if parsing fails
        """
        try:
            # Detect drop-frame from separator
            drop_frame = ';' in tc_string
            
            # Normalize separators
            tc_string = tc_string.replace(';', ':')
            parts = tc_string.split(':')
            
            if len(parts) == 4:
                hours, minutes, seconds, frames = map(int, parts)
            elif len(parts) == 3:
                hours, minutes, seconds = map(int, parts)
                frames = 0
            else:
                return None
            
            return cls(
                hours=hours,
                minutes=minutes,
                seconds=seconds,
                frames=frames,
                fps=fps,
                drop_frame=drop_frame
            )
        except Exception:
            return None
    
    def add_frames(self, num_frames: int) -> 'Timecode':
        """Return a new Timecode with frames added."""
        total_seconds = self.to_seconds() + num_frames / self.fps
        return Timecode.from_seconds(total_seconds, self.fps, self.drop_frame)


def seconds_to_timecode_string(seconds: float, fps: float = 30,
                                drop_frame: bool = False,
                                include_frames: bool = True) -> str:
    """
    Convert seconds to timecode string.
    
    Convenience function for simple conversions.
    """
    tc = Timecode.from_seconds(seconds, fps, drop_frame)
    return tc.to_string(include_frames)


def timecode_string_to_seconds(tc_string: str, fps: float = 30) -> Optional[float]:
    """
    Convert timecode string to seconds.
    
    Convenience function for simple conversions.
    Returns None if parsing fails.
    """
    tc = Timecode.from_string(tc_string, fps)
    return tc.to_seconds() if tc else None


def format_time_display(seconds: float, show_frames: bool = False,
                        fps: float = 30) -> str:
    """
    Format time for display in UI.
    
    Args:
        seconds: Time in seconds
        show_frames: Whether to show frame numbers
        fps: Frame rate (only used if show_frames=True)
    
    Returns:
        Formatted string like "1:23:45" or "1:23:45.12"
    """
    if seconds < 0:
        seconds = 0
    
    hours = int(seconds // 3600)
    minutes = int((seconds % 3600) // 60)
    secs = int(seconds % 60)
    
    if show_frames:
        frames = int((seconds % 1) * fps)
        if hours > 0:
            return f"{hours}:{minutes:02d}:{secs:02d}:{frames:02d}"
        else:
            return f"{minutes}:{secs:02d}:{frames:02d}"
    else:
        if hours > 0:
            return f"{hours}:{minutes:02d}:{secs:02d}"
        else:
            return f"{minutes}:{secs:02d}"


class TimecodeListener:
    """
    Base class for timecode input (SMPTE/LTC) listeners.
    
    Subclasses should implement the actual decoder integration.
    This provides the interface that Timeline Player expects.
    """
    
    def __init__(self, fps: float = 30, drop_frame: bool = False):
        self.fps = fps
        self.drop_frame = drop_frame
        self._callback = None
        self._running = False
        self._last_timecode: Optional[Timecode] = None
    
    def set_callback(self, callback) -> None:
        """Set callback for timecode updates: callback(Timecode)."""
        self._callback = callback
    
    def start(self) -> bool:
        """Start listening for timecode. Returns True if successful."""
        raise NotImplementedError
    
    def stop(self) -> None:
        """Stop listening for timecode."""
        raise NotImplementedError
    
    @property
    def last_timecode(self) -> Optional[Timecode]:
        """Get the last received timecode."""
        return self._last_timecode
    
    @property
    def is_running(self) -> bool:
        """Check if listener is active."""
        return self._running
