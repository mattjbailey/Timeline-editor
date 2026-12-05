"""
Art-Net Protocol Implementation for Timeline Editor and Timeline Player.

Provides:
- Art-Net packet construction and parsing
- UDP send/receive with proper binding
- Universe management
- Thread-safe socket operations
"""

import socket
import struct
import threading
import time
from typing import Callable, Optional, Tuple, List, Dict, Any


# Art-Net constants
ARTNET_PORT = 6454
ARTNET_HEADER = b"Art-Net\x00"
ARTNET_OPCODE_DMX = 0x5000
ARTNET_PROTOCOL_VERSION = 14


class ArtNetPacket:
    """Represents a single Art-Net DMX packet."""
    
    __slots__ = ('universe', 'data', 'sequence', 'physical')
    
    def __init__(self, universe: int = 0, data: bytes = b'', 
                 sequence: int = 0, physical: int = 0):
        self.universe = universe
        self.data = data if isinstance(data, bytes) else bytes(data)
        self.sequence = sequence
        self.physical = physical
    
    @classmethod
    def from_raw(cls, raw_data: bytes) -> Optional['ArtNetPacket']:
        """
        Parse raw UDP data into an ArtNetPacket.
        Returns None if data is not a valid Art-Net DMX packet.
        """
        if len(raw_data) < 18:
            return None
        if raw_data[:8] != ARTNET_HEADER:
            return None
        
        opcode = struct.unpack('<H', raw_data[8:10])[0]
        if opcode != ARTNET_OPCODE_DMX:
            return None
        
        sequence = raw_data[12]
        physical = raw_data[13]
        universe = struct.unpack('<H', raw_data[14:16])[0]
        length = struct.unpack('>H', raw_data[16:18])[0]  # Big-endian
        data = raw_data[18:18+length]
        
        return cls(universe=universe, data=data, sequence=sequence, physical=physical)
    
    def to_raw(self) -> bytes:
        """Convert to raw UDP packet bytes."""
        length = len(self.data)
        header = (
            ARTNET_HEADER +
            struct.pack('<H', ARTNET_OPCODE_DMX) +  # Opcode (little-endian)
            struct.pack('>H', ARTNET_PROTOCOL_VERSION) +  # Protocol version (big-endian)
            bytes([self.sequence & 0xFF, self.physical & 0xFF]) +
            struct.pack('<H', self.universe) +  # Universe (little-endian)
            struct.pack('>H', length)  # Length (big-endian)
        )
        return header + self.data


class ArtNetSender:
    """
    Thread-safe Art-Net packet sender.
    
    Usage:
        sender = ArtNetSender(target="192.168.1.255", interface="192.168.1.100")
        sender.send_dmx(universe=0, data=bytes(512))
        sender.close()
    """
    
    def __init__(self, target: str = "255.255.255.255", 
                 interface: str = "0.0.0.0"):
        """
        Initialize Art-Net sender.
        
        Args:
            target: Target IP address (broadcast or unicast)
            interface: Network interface to bind to
        """
        self.target = target
        self.interface = interface
        self._socket: Optional[socket.socket] = None
        self._lock = threading.Lock()
        self._sequence = 0
        self._open_socket()
    
    def _open_socket(self) -> None:
        """Create and configure UDP socket."""
        with self._lock:
            if self._socket is not None:
                return
            
            self._socket = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            self._socket.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
            
            # Bind to specific interface if provided
            if self.interface and self.interface != "0.0.0.0":
                try:
                    self._socket.bind((self.interface, 0))
                except Exception as e:
                    print(f"Warning: Could not bind to {self.interface}: {e}")
    
    def send_dmx(self, universe: int, data: bytes, 
                 physical: int = 0) -> bool:
        """
        Send DMX data to a universe.
        
        Args:
            universe: Universe number (0-32767)
            data: DMX channel data (up to 512 bytes)
            physical: Physical port number (0-255)
        
        Returns:
            True if sent successfully
        """
        with self._lock:
            if self._socket is None:
                return False
            
            try:
                packet = ArtNetPacket(
                    universe=universe,
                    data=data[:512],  # Clamp to 512 channels
                    sequence=self._sequence,
                    physical=physical
                )
                self._socket.sendto(packet.to_raw(), (self.target, ARTNET_PORT))
                self._sequence = (self._sequence + 1) & 0xFF
                return True
            except Exception as e:
                print(f"Error sending Art-Net: {e}")
                return False
    
    def send_raw(self, packet_bytes: bytes) -> bool:
        """
        Send a raw Art-Net packet (already formatted).
        
        Args:
            packet_bytes: Complete Art-Net packet bytes
        
        Returns:
            True if sent successfully
        """
        with self._lock:
            if self._socket is None:
                return False
            
            try:
                self._socket.sendto(packet_bytes, (self.target, ARTNET_PORT))
                return True
            except Exception:
                return False
    
    def set_target(self, target: str) -> None:
        """Change the target IP address."""
        self.target = target
    
    def set_interface(self, interface: str) -> None:
        """Change the network interface (requires socket recreation)."""
        self.interface = interface
        
        # Close old socket outside the lock to avoid blocking sends
        old_socket = None
        with self._lock:
            old_socket = self._socket
            self._socket = None
        
        if old_socket:
            try:
                old_socket.close()
            except Exception:
                pass
        
        # Create new socket
        try:
            new_socket = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            new_socket.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
            if self.interface and self.interface != "0.0.0.0":
                try:
                    new_socket.bind((self.interface, 0))
                    print(f"Art-Net: Bound to interface {self.interface}")
                except Exception as e:
                    print(f"Warning: Could not bind to {self.interface}: {e}")
            
            # Assign new socket atomically
            with self._lock:
                self._socket = new_socket
            print(f"Art-Net: Socket ready, target={self.target}, interface={self.interface}")
        except Exception as e:
            print(f"Error creating Art-Net socket: {e}")
    
    def close(self) -> None:
        """Close the socket."""
        with self._lock:
            if self._socket:
                self._socket.close()
                self._socket = None


class ArtNetReceiver:
    """
    Art-Net packet receiver with callback support.
    
    Usage:
        def on_packet(packet: ArtNetPacket):
            print(f"Universe {packet.universe}: {len(packet.data)} channels")
        
        receiver = ArtNetReceiver(callback=on_packet, interface="192.168.1.100")
        receiver.start()
        # ... later ...
        receiver.stop()
    """
    
    def __init__(self, callback: Callable[[ArtNetPacket], None],
                 interface: str = "0.0.0.0",
                 universe_filter: Optional[List[int]] = None):
        """
        Initialize Art-Net receiver.
        
        Args:
            callback: Function called for each received packet
            interface: Network interface to bind to
            universe_filter: Optional list of universes to accept (None = all)
        """
        self.callback = callback
        self.interface = interface
        self.universe_filter = set(universe_filter) if universe_filter else None
        
        self._socket: Optional[socket.socket] = None
        self._thread: Optional[threading.Thread] = None
        self._running = False
        self._lock = threading.Lock()
        
        # Statistics
        self.packets_received = 0
        self.packets_filtered = 0
    
    def start(self) -> bool:
        """Start receiving packets. Returns True if started successfully."""
        with self._lock:
            if self._running:
                return True
            
            try:
                self._socket = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
                self._socket.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
                
                # Large receive buffer for high packet rates
                try:
                    self._socket.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 8 * 1024 * 1024)
                except Exception:
                    pass
                
                self._socket.bind((self.interface, ARTNET_PORT))
                self._socket.setblocking(False)
                
                self._running = True
                self._thread = threading.Thread(target=self._receive_loop, daemon=True)
                self._thread.start()
                return True
                
            except Exception as e:
                print(f"Error starting Art-Net receiver: {e}")
                if self._socket:
                    self._socket.close()
                    self._socket = None
                return False
    
    def stop(self) -> None:
        """Stop receiving packets."""
        with self._lock:
            self._running = False
        
        if self._thread:
            self._thread.join(timeout=1.0)
            self._thread = None
        
        with self._lock:
            if self._socket:
                self._socket.close()
                self._socket = None
    
    def _receive_loop(self) -> None:
        """Internal receive loop (runs in thread)."""
        import select
        
        while self._running:
            try:
                # Use select with timeout for clean shutdown
                readable, _, _ = select.select([self._socket], [], [], 0.01)
                if not readable:
                    continue
                
                # Drain all pending packets
                while True:
                    try:
                        data, addr = self._socket.recvfrom(600)
                        packet = ArtNetPacket.from_raw(data)
                        
                        if packet is None:
                            continue
                        
                        self.packets_received += 1
                        
                        # Apply universe filter
                        if self.universe_filter is not None:
                            if packet.universe not in self.universe_filter:
                                self.packets_filtered += 1
                                continue
                        
                        # Invoke callback
                        try:
                            self.callback(packet)
                        except Exception as e:
                            print(f"Error in Art-Net callback: {e}")
                        
                    except BlockingIOError:
                        break
                    except Exception:
                        break
                        
            except Exception as e:
                if self._running:
                    print(f"Error in Art-Net receive loop: {e}")
                    time.sleep(0.1)
    
    @property
    def is_running(self) -> bool:
        """Check if receiver is running."""
        return self._running


def build_artnet_packet(universe: int, dmx_data: bytes, 
                        sequence: int = 0, physical: int = 0) -> bytes:
    """
    Build a raw Art-Net DMX packet.
    
    Convenience function for cases where you just need the bytes.
    """
    return ArtNetPacket(universe, dmx_data, sequence, physical).to_raw()


def parse_artnet_packet(raw_data: bytes) -> Optional[Tuple[int, bytes]]:
    """
    Parse raw Art-Net data and return (universe, dmx_data).
    
    Convenience function for simple parsing.
    Returns None if not a valid Art-Net DMX packet.
    """
    packet = ArtNetPacket.from_raw(raw_data)
    if packet:
        return (packet.universe, packet.data)
    return None
