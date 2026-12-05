"""
Cuesheet file format for Timeline Player.

A cuesheet contains:
- List of cues (each referencing a timeline file)
- Triggers for each cue (OSC, MIDI, Timecode)
- Output actions for cue start/end
- Playback options (auto-follow, pre-roll, etc.)
"""

import json
import os
from dataclasses import dataclass, field, asdict
from typing import Any, Dict, List, Optional
from enum import Enum


class TriggerType(Enum):
    """Types of input triggers."""
    TIMECODE = "timecode"
    MIDI_NOTE = "midi_note"
    MIDI_CC = "midi_cc"
    MIDI_PROGRAM = "midi_program"
    OSC = "osc"
    MSC = "msc"  # MIDI Show Control
    MMC = "mmc"  # MIDI Machine Control


class OutputType(Enum):
    """Types of output actions."""
    OSC = "osc"
    MIDI_NOTE = "midi_note"
    MIDI_CC = "midi_cc"
    MIDI_PROGRAM = "midi_program"
    MSC = "msc"


class CueState(Enum):
    """Cue playback states."""
    STANDBY = "standby"
    ARMED = "armed"
    RUNNING = "running"
    COMPLETE = "complete"
    STOPPED = "stopped"


@dataclass
class Trigger:
    """
    A trigger that can start a cue.
    """
    type: str  # TriggerType value
    enabled: bool = True
    
    # Timecode trigger
    timecode: Optional[str] = None  # "HH:MM:SS:FF"
    timecode_tolerance: float = 0.5  # seconds
    
    # MIDI trigger
    midi_channel: int = 0  # 0-15
    midi_note: Optional[int] = None  # 0-127
    midi_cc: Optional[int] = None  # CC number 0-127
    midi_cc_value: Optional[int] = None  # CC value to trigger on
    midi_program: Optional[int] = None  # 0-127
    midi_velocity_threshold: int = 1  # Minimum velocity
    
    # OSC trigger
    osc_address: Optional[str] = None  # e.g., "/cue/1/go"
    osc_args: Optional[List[Any]] = None  # Expected arguments
    
    def to_dict(self) -> Dict[str, Any]:
        """Convert to dictionary for JSON serialization."""
        return {k: v for k, v in asdict(self).items() if v is not None}
    
    @classmethod
    def from_dict(cls, data: Dict[str, Any]) -> 'Trigger':
        """Create from dictionary."""
        return cls(**{k: v for k, v in data.items() if k in cls.__dataclass_fields__})


@dataclass
class OutputAction:
    """
    An action to perform when a cue starts or ends.
    """
    type: str  # OutputType value
    when: str = "start"  # "start" or "end"
    enabled: bool = True
    
    # OSC output
    osc_ip: Optional[str] = None
    osc_port: Optional[int] = None
    osc_address: Optional[str] = None
    osc_args: Optional[List[Any]] = None
    
    # MIDI output
    midi_channel: int = 0
    midi_note: Optional[int] = None
    midi_velocity: int = 100
    midi_cc: Optional[int] = None
    midi_cc_value: Optional[int] = None
    midi_program: Optional[int] = None
    
    def to_dict(self) -> Dict[str, Any]:
        """Convert to dictionary for JSON serialization."""
        return {k: v for k, v in asdict(self).items() if v is not None}
    
    @classmethod
    def from_dict(cls, data: Dict[str, Any]) -> 'OutputAction':
        """Create from dictionary."""
        return cls(**{k: v for k, v in data.items() if k in cls.__dataclass_fields__})


@dataclass
class Cue:
    """
    A single cue in the cuesheet.
    """
    # Identity
    number: str = "1"  # Theater-style: "1", "1.5", "2", etc.
    name: str = ""
    description: str = ""
    color: str = "#000000"  # UI color (black default)
    
    # Timeline reference
    timeline_path: Optional[str] = None  # Path to .timeline file
    
    # Audio-only cue (no timeline, just audio playback)
    audio_path: Optional[str] = None  # Path to audio file (.wav, .mp3, etc.)
    
    # Timing options
    pre_roll: float = 0.0  # Start playback X seconds early
    post_hold: float = 0.0  # Hold after completion
    auto_follow: bool = False  # Auto-trigger next cue
    auto_follow_delay: float = 0.0  # Delay before auto-follow
    stop_at_end: bool = True  # Stop when timeline ends
    
    # Intensity
    intensity: float = 1.0  # Master intensity for DMX (0-1)
    fade_in: float = 0.0  # Fade in time (seconds)
    fade_out: float = 0.0  # Fade out time (seconds)
    
    # Triggers and outputs
    triggers: List[Dict[str, Any]] = field(default_factory=list)
    outputs: List[Dict[str, Any]] = field(default_factory=list)
    
    # Runtime state (not saved)
    state: str = "standby"  # CueState value
    
    def get_triggers(self) -> List[Trigger]:
        """Get trigger objects."""
        return [Trigger.from_dict(t) for t in self.triggers]
    
    def add_trigger(self, trigger: Trigger) -> None:
        """Add a trigger."""
        self.triggers.append(trigger.to_dict())
    
    def get_outputs(self) -> List[OutputAction]:
        """Get output action objects."""
        return [OutputAction.from_dict(o) for o in self.outputs]
    
    def add_output(self, output: OutputAction) -> None:
        """Add an output action."""
        self.outputs.append(output.to_dict())
    
    def to_dict(self) -> Dict[str, Any]:
        """Convert to dictionary for JSON serialization."""
        data = asdict(self)
        # Don't save runtime state
        data.pop('state', None)
        return data
    
    @classmethod
    def from_dict(cls, data: Dict[str, Any]) -> 'Cue':
        """Create from dictionary."""
        # Remove unknown fields
        known_fields = set(cls.__dataclass_fields__.keys())
        filtered = {k: v for k, v in data.items() if k in known_fields}
        return cls(**filtered)


@dataclass
class Cuesheet:
    """
    A cuesheet containing multiple cues.
    """
    # Metadata
    name: str = "Untitled Cuesheet"
    description: str = ""
    version: str = "1.0"
    
    # Cues
    cues: List[Dict[str, Any]] = field(default_factory=list)
    
    # Global settings
    intensity_master: float = 1.0  # Global DMX intensity
    auto_arm_next: bool = True  # Auto-arm next cue after current completes
    
    # File reference
    file_path: Optional[str] = None
    
    def get_cues(self) -> List[Cue]:
        """Get cue objects."""
        return [Cue.from_dict(c) for c in self.cues]
    
    def add_cue(self, cue: Cue) -> None:
        """Add a cue."""
        self.cues.append(cue.to_dict())
    
    def remove_cue(self, index: int) -> bool:
        """Remove cue at index. Returns True if removed."""
        if 0 <= index < len(self.cues):
            self.cues.pop(index)
            return True
        return False
    
    def move_cue(self, from_index: int, to_index: int) -> bool:
        """Move cue from one position to another."""
        if 0 <= from_index < len(self.cues) and 0 <= to_index < len(self.cues):
            cue = self.cues.pop(from_index)
            self.cues.insert(to_index, cue)
            return True
        return False
    
    def get_next_cue_number(self) -> str:
        """Generate the next cue number."""
        if not self.cues:
            return "1"
        
        # Find highest integer cue number
        max_num = 0
        for cue in self.cues:
            try:
                num = float(cue.get('number', '0'))
                max_num = max(max_num, int(num))
            except (ValueError, TypeError):
                pass
        
        return str(max_num + 1)
    
    def to_dict(self) -> Dict[str, Any]:
        """Convert to dictionary for JSON serialization."""
        return {
            'name': self.name,
            'description': self.description,
            'version': self.version,
            'cues': self.cues,
            'intensity_master': self.intensity_master,
            'auto_arm_next': self.auto_arm_next
        }
    
    @classmethod
    def from_dict(cls, data: Dict[str, Any]) -> 'Cuesheet':
        """Create from dictionary."""
        sheet = cls(
            name=data.get('name', 'Untitled Cuesheet'),
            description=data.get('description', ''),
            version=data.get('version', '1.0'),
            intensity_master=data.get('intensity_master', 1.0),
            auto_arm_next=data.get('auto_arm_next', True)
        )
        sheet.cues = data.get('cues', [])
        return sheet
    
    def save(self, file_path: Optional[str] = None) -> bool:
        """
        Save cuesheet to file.
        
        Args:
            file_path: Path to save to (uses self.file_path if None)
        
        Returns:
            True if saved successfully
        """
        path = file_path or self.file_path
        if not path:
            return False
        
        try:
            # Ensure .cuesheet extension
            if not path.endswith('.cuesheet'):
                path += '.cuesheet'
            
            with open(path, 'w', encoding='utf-8') as f:
                json.dump(self.to_dict(), f, indent=2)
            
            self.file_path = path
            return True
            
        except Exception as e:
            print(f"Error saving cuesheet: {e}")
            return False
    
    @classmethod
    def load(cls, file_path: str) -> Optional['Cuesheet']:
        """
        Load cuesheet from file.
        
        Args:
            file_path: Path to cuesheet file
        
        Returns:
            Cuesheet object or None if failed
        """
        try:
            with open(file_path, 'r', encoding='utf-8') as f:
                data = json.load(f)
            
            sheet = cls.from_dict(data)
            sheet.file_path = file_path
            return sheet
            
        except Exception as e:
            print(f"Error loading cuesheet: {e}")
            return None


def create_timecode_trigger(timecode: str, tolerance: float = 0.5) -> Trigger:
    """Helper to create a timecode trigger."""
    return Trigger(
        type=TriggerType.TIMECODE.value,
        timecode=timecode,
        timecode_tolerance=tolerance
    )


def create_midi_note_trigger(note: int, channel: int = 0, 
                              velocity_threshold: int = 1) -> Trigger:
    """Helper to create a MIDI note trigger."""
    return Trigger(
        type=TriggerType.MIDI_NOTE.value,
        midi_note=note,
        midi_channel=channel,
        midi_velocity_threshold=velocity_threshold
    )


def create_midi_cc_trigger(cc: int, value: int, channel: int = 0) -> Trigger:
    """Helper to create a MIDI CC trigger."""
    return Trigger(
        type=TriggerType.MIDI_CC.value,
        midi_cc=cc,
        midi_cc_value=value,
        midi_channel=channel
    )


def create_osc_trigger(address: str, args: Optional[List[Any]] = None) -> Trigger:
    """Helper to create an OSC trigger."""
    return Trigger(
        type=TriggerType.OSC.value,
        osc_address=address,
        osc_args=args
    )


def create_osc_output(ip: str, port: int, address: str,
                      args: Optional[List[Any]] = None,
                      when: str = "start") -> OutputAction:
    """Helper to create an OSC output action."""
    return OutputAction(
        type=OutputType.OSC.value,
        when=when,
        osc_ip=ip,
        osc_port=port,
        osc_address=address,
        osc_args=args or []
    )


def create_midi_note_output(note: int, velocity: int = 100,
                            channel: int = 0, when: str = "start") -> OutputAction:
    """Helper to create a MIDI note output action."""
    return OutputAction(
        type=OutputType.MIDI_NOTE.value,
        when=when,
        midi_note=note,
        midi_velocity=velocity,
        midi_channel=channel
    )
