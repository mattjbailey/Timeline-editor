"""
MIDI utilities for Timeline Editor and Timeline Player.

Provides:
- MIDI input/output port discovery
- Note sending with duration
- CC (Control Change) messages
- Program Change messages
- Thread-safe operations

Supports multiple backends:
- mido (cross-platform, preferred)
- Windows native MIDI (fallback on Windows)
"""

import threading
import time
from typing import Callable, Dict, List, Optional, Tuple, Any


# Try to import mido
try:
    import mido
    HAS_MIDO = True
except ImportError:
    HAS_MIDO = False

# Try Windows native MIDI
HAS_WINDOWS_MIDI = False
try:
    import ctypes
    from ctypes import wintypes
    winmm = ctypes.windll.winmm
    HAS_WINDOWS_MIDI = True
except Exception:
    pass


def midi_available() -> bool:
    """Check if any MIDI backend is available."""
    return HAS_MIDO or HAS_WINDOWS_MIDI


def get_midi_outputs() -> List[str]:
    """Get list of available MIDI output ports."""
    ports = []
    
    if HAS_MIDO:
        try:
            ports.extend(mido.get_output_names())
        except Exception:
            pass
    
    if HAS_WINDOWS_MIDI:
        try:
            # Get Windows MIDI devices
            num_devs = winmm.midiOutGetNumDevs()
            for i in range(num_devs):
                # Use different naming to distinguish from mido
                ports.append(f"[Windows MIDI {i}]")
        except Exception:
            pass
    
    return ports


def get_midi_inputs() -> List[str]:
    """Get list of available MIDI input ports."""
    ports = []
    
    if HAS_MIDO:
        try:
            ports.extend(mido.get_input_names())
        except Exception:
            pass
    
    if HAS_WINDOWS_MIDI:
        try:
            num_devs = winmm.midiInGetNumDevs()
            for i in range(num_devs):
                ports.append(f"[Windows MIDI In {i}]")
        except Exception:
            pass
    
    return ports


class MIDISender:
    """
    Thread-safe MIDI message sender.
    
    Usage:
        sender = MIDISender("IAC Driver Bus 1")
        sender.note_on(60, 100, channel=0)  # Middle C, velocity 100
        sender.note_off(60, channel=0)
        sender.send_note(60, 100, channel=0, duration=0.5)  # Auto note-off
        sender.close()
    """
    
    def __init__(self, port_name: Optional[str] = None):
        """
        Initialize MIDI sender.
        
        Args:
            port_name: Name of MIDI output port (None = don't open yet)
        """
        self.port_name = port_name
        self._port: Optional[Any] = None
        self._windows_handle: Optional[int] = None
        self._lock = threading.Lock()
        
        if port_name:
            self.open(port_name)
    
    def open(self, port_name: str) -> bool:
        """
        Open a MIDI output port.
        
        Args:
            port_name: Name of port to open
        
        Returns:
            True if opened successfully
        """
        with self._lock:
            self.close_internal()
            self.port_name = port_name
            
            # Try Windows MIDI first if it's a Windows port
            if HAS_WINDOWS_MIDI and port_name.startswith("[Windows MIDI"):
                try:
                    # Extract device index
                    idx = int(port_name.split()[2].rstrip(']'))
                    handle = ctypes.c_uint()
                    result = winmm.midiOutOpen(
                        ctypes.byref(handle), idx, 0, 0, 0
                    )
                    if result == 0:
                        self._windows_handle = handle.value
                        return True
                except Exception as e:
                    print(f"Error opening Windows MIDI: {e}")
            
            # Try mido
            if HAS_MIDO:
                try:
                    self._port = mido.open_output(port_name)
                    return True
                except Exception as e:
                    print(f"Error opening MIDI port {port_name}: {e}")
            
            return False
    
    def close_internal(self) -> None:
        """Close port without locking (internal use)."""
        if self._port:
            try:
                self._port.close()
            except Exception:
                pass
            self._port = None
        
        if self._windows_handle is not None:
            try:
                winmm.midiOutClose(self._windows_handle)
            except Exception:
                pass
            self._windows_handle = None
    
    def close(self) -> None:
        """Close the MIDI port."""
        with self._lock:
            self.close_internal()
    
    def _send_short_message(self, status: int, data1: int, data2: int) -> bool:
        """Send a 3-byte MIDI message."""
        with self._lock:
            if self._windows_handle is not None:
                try:
                    msg = status | (data1 << 8) | (data2 << 16)
                    winmm.midiOutShortMsg(self._windows_handle, msg)
                    return True
                except Exception:
                    return False
            
            if self._port and HAS_MIDO:
                try:
                    # Determine message type from status byte
                    msg_type = status & 0xF0
                    channel = status & 0x0F
                    
                    if msg_type == 0x90:  # Note On
                        msg = mido.Message('note_on', channel=channel, 
                                          note=data1, velocity=data2)
                    elif msg_type == 0x80:  # Note Off
                        msg = mido.Message('note_off', channel=channel,
                                          note=data1, velocity=data2)
                    elif msg_type == 0xB0:  # Control Change
                        msg = mido.Message('control_change', channel=channel,
                                          control=data1, value=data2)
                    elif msg_type == 0xC0:  # Program Change
                        msg = mido.Message('program_change', channel=channel,
                                          program=data1)
                    else:
                        return False
                    
                    self._port.send(msg)
                    return True
                except Exception as e:
                    print(f"MIDI send error: {e}")
                    return False
        
        return False
    
    def note_on(self, note: int, velocity: int = 100, 
                channel: int = 0) -> bool:
        """
        Send Note On message.
        
        Args:
            note: MIDI note number (0-127)
            velocity: Note velocity (0-127)
            channel: MIDI channel (0-15)
        """
        return self._send_short_message(0x90 | (channel & 0x0F), 
                                         note & 0x7F, velocity & 0x7F)
    
    def note_off(self, note: int, velocity: int = 0, 
                 channel: int = 0) -> bool:
        """
        Send Note Off message.
        
        Args:
            note: MIDI note number (0-127)
            velocity: Release velocity (0-127)
            channel: MIDI channel (0-15)
        """
        return self._send_short_message(0x80 | (channel & 0x0F),
                                         note & 0x7F, velocity & 0x7F)
    
    def send_note(self, note: int, velocity: int = 100, 
                  channel: int = 0, duration: float = 0.1) -> None:
        """
        Send Note On followed by Note Off after duration.
        
        Args:
            note: MIDI note number (0-127)
            velocity: Note velocity (0-127)
            channel: MIDI channel (0-15)
            duration: Note duration in seconds
        """
        self.note_on(note, velocity, channel)
        
        def note_off_later():
            time.sleep(duration)
            self.note_off(note, 0, channel)
        
        threading.Thread(target=note_off_later, daemon=True).start()
    
    def control_change(self, control: int, value: int, 
                       channel: int = 0) -> bool:
        """
        Send Control Change message.
        
        Args:
            control: CC number (0-127)
            value: CC value (0-127)
            channel: MIDI channel (0-15)
        """
        return self._send_short_message(0xB0 | (channel & 0x0F),
                                         control & 0x7F, value & 0x7F)
    
    def program_change(self, program: int, channel: int = 0) -> bool:
        """
        Send Program Change message.
        
        Args:
            program: Program number (0-127)
            channel: MIDI channel (0-15)
        """
        return self._send_short_message(0xC0 | (channel & 0x0F),
                                         program & 0x7F, 0)
    
    @property
    def is_open(self) -> bool:
        """Check if port is open."""
        return self._port is not None or self._windows_handle is not None


class MIDIReceiver:
    """
    MIDI input receiver with callback support.
    
    Usage:
        def on_note(note, velocity, channel):
            print(f"Note {note} vel {velocity} ch {channel}")
        
        receiver = MIDIReceiver("USB MIDI Interface", on_note=on_note)
        receiver.start()
        # ... later ...
        receiver.stop()
    """
    
    def __init__(self, port_name: Optional[str] = None,
                 on_note: Optional[Callable[[int, int, int], None]] = None,
                 on_cc: Optional[Callable[[int, int, int], None]] = None,
                 on_program: Optional[Callable[[int, int], None]] = None,
                 on_any: Optional[Callable[[Any], None]] = None):
        """
        Initialize MIDI receiver.
        
        Args:
            port_name: Name of MIDI input port
            on_note: Callback for note messages (note, velocity, channel)
            on_cc: Callback for CC messages (control, value, channel)
            on_program: Callback for program change (program, channel)
            on_any: Callback for any message (mido Message object)
        """
        self.port_name = port_name
        self.on_note = on_note
        self.on_cc = on_cc
        self.on_program = on_program
        self.on_any = on_any
        
        self._port: Optional[Any] = None
        self._thread: Optional[threading.Thread] = None
        self._running = False
        self._lock = threading.Lock()
    
    def start(self) -> bool:
        """Start receiving MIDI. Returns True if started successfully."""
        if not HAS_MIDO:
            print("Error: mido not installed for MIDI input")
            return False
        
        with self._lock:
            if self._running:
                return True
            
            if not self.port_name:
                print("Error: No MIDI port specified")
                return False
            
            try:
                self._port = mido.open_input(self.port_name)
                self._running = True
                self._thread = threading.Thread(target=self._receive_loop, daemon=True)
                self._thread.start()
                return True
            except Exception as e:
                print(f"Error opening MIDI input {self.port_name}: {e}")
                return False
    
    def stop(self) -> None:
        """Stop receiving MIDI."""
        with self._lock:
            self._running = False
        
        if self._port:
            try:
                self._port.close()
            except Exception:
                pass
            self._port = None
        
        if self._thread:
            self._thread.join(timeout=1.0)
            self._thread = None
    
    def _receive_loop(self) -> None:
        """Internal receive loop."""
        while self._running:
            try:
                if not self._port:
                    break
                
                for msg in self._port.iter_pending():
                    if not self._running:
                        break
                    
                    # Call specific handlers
                    if msg.type == 'note_on' and self.on_note:
                        self.on_note(msg.note, msg.velocity, msg.channel)
                    elif msg.type == 'note_off' and self.on_note:
                        self.on_note(msg.note, 0, msg.channel)
                    elif msg.type == 'control_change' and self.on_cc:
                        self.on_cc(msg.control, msg.value, msg.channel)
                    elif msg.type == 'program_change' and self.on_program:
                        self.on_program(msg.program, msg.channel)
                    
                    # Call general handler
                    if self.on_any:
                        self.on_any(msg)
                
                time.sleep(0.001)  # Small sleep to prevent busy-wait
                
            except Exception as e:
                if self._running:
                    print(f"MIDI receive error: {e}")
                    time.sleep(0.1)
    
    @property
    def is_running(self) -> bool:
        """Check if receiver is running."""
        return self._running
