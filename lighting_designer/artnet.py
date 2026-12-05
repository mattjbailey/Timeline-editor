"""
Art-Net Output for Lighting Designer
Sends DMX data over Art-Net protocol.
"""

import socket
import struct
import threading
import time
from dataclasses import dataclass, field


# Art-Net constants
ARTNET_PORT = 6454
ARTNET_HEADER = b'Art-Net\x00'
ARTNET_OPCODE_DMX = 0x5000


@dataclass
class ArtNetUniverse:
    """Represents a single DMX universe."""
    universe: int  # 0-based universe number
    data: bytearray = field(default_factory=lambda: bytearray(512))
    sequence: int = 0
    lock: threading.RLock = field(default_factory=threading.RLock, repr=False)
    
    def set_channel(self, channel: int, value: int):
        """Set a single channel value (1-indexed).
        
        If this universe has a parent ArtNetOutput with position override channels,
        writes to overridden channels are silently skipped (position faders win).
        """
        if 1 <= channel <= 512:
            # Check position override — skip if this channel is overridden
            parent = getattr(self, '_parent_output', None)
            if parent is not None:
                override_set = getattr(parent, '_position_override_channels', None)
                if override_set and (self.universe, channel) in override_set:
                    return  # Position fader owns this channel
            with self.lock:
                self.data[channel - 1] = max(0, min(255, value))
    
    def get_channel(self, channel: int) -> int:
        """Get a single channel value (1-indexed)."""
        if 1 <= channel <= 512:
            with self.lock:
                return self.data[channel - 1]
        return 0
    
    def set_channels(self, start_channel: int, values: list[int]):
        """Set multiple channels starting from start_channel (1-indexed)."""
        with self.lock:
            for i, value in enumerate(values):
                if 1 <= (start_channel + i) <= 512:
                    self.data[start_channel + i - 1] = max(0, min(255, value))
    
    def clear(self):
        """Set all channels to 0."""
        with self.lock:
            self.data = bytearray(512)
    
    def full_on(self, start_channel: int, count: int):
        """Set a range of channels to 255."""
        with self.lock:
            for i in range(count):
                if 1 <= (start_channel + i) <= 512:
                    self.data[start_channel + i - 1] = 255


class ArtNetOutput:
    """Art-Net DMX output controller."""
    
    def __init__(self, ip: str = "255.255.255.255", fps: int = 44):
        self.ip = ip
        self.fps = fps
        self.universes: dict[int, ArtNetUniverse] = {}
        self.socket: socket.socket | None = None
        self.running = False
        self._thread: threading.Thread | None = None
        self._lock = threading.Lock()
        
        # Master fader (0.0 to 1.0)
        self.master_level = 1.0
        
        # Dimmer channels that master fader affects: {universe: set of 1-indexed channels}
        self.dimmer_channels: dict[int, set[int]] = {}
        
        # Shutter channels for blackout: {universe: set of 1-indexed channels}
        self.shutter_channels: dict[int, set[int]] = {}
        
        # Blackout state - suppresses dimmer/shutter channels without stopping effects
        self.blackout_active = False
        
        # Suppress output - pauses continuous sending (for when playback loop handles Art-Net)
        self.suppress_output = False
        
        # Position fader override — channels in this set are owned by position faders.
        # Effect engine writes to these channels are blocked at the ArtNetUniverse level.
        # Format: {(universe_number, 1-indexed_channel), ...}
        self._position_override_channels: set[tuple[int, int]] = set()
        
        # Statistics
        self.packets_sent = 0
        self.last_send_time = 0.0
    
    def start(self):
        """Start the Art-Net output."""
        if self.running:
            return
        
        self.socket = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        self.socket.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
        self.running = True
        
        self._thread = threading.Thread(target=self._output_loop, daemon=True)
        self._thread.start()
    
    def stop(self):
        """Stop the Art-Net output."""
        self.running = False
        if self._thread:
            self._thread.join(timeout=1.0)
        if self.socket:
            self.socket.close()
            self.socket = None
    
    def get_universe(self, universe: int) -> ArtNetUniverse:
        """Get or create a universe.
        
        Note: Universe numbers are 1-based in the UI (1-16) and map directly
        to Art-Net universe numbers (0-15 internally for the protocol, but
        most Art-Net devices display as 1-16). We subtract 1 for the protocol.
        
        Actually, most Art-Net implementations use the universe number directly
        in the packet, so Universe 1 in the UI should send Art-Net universe 1.
        """
        with self._lock:
            if universe not in self.universes:
                # Use universe number directly - most Art-Net devices expect Universe 1 = 1
                self.universes[universe] = ArtNetUniverse(universe=universe)
                self.universes[universe]._parent_output = self
            return self.universes[universe]
    
    def set_channel(self, universe: int, channel: int, value: int):
        """Set a single channel value."""
        uni = self.get_universe(universe)
        uni.set_channel(channel, value)
    
    def force_set_channel(self, universe: int, channel: int, value: int):
        """Set a channel value bypassing position override checks.
        
        Used by position faders to write DMX even when channels are in the override set.
        """
        uni = self.get_universe(universe)
        if 1 <= channel <= 512:
            with uni.lock:
                uni.data[channel - 1] = max(0, min(255, value))
    
    def get_channel(self, universe: int, channel: int) -> int:
        """Get a single channel value."""
        uni = self.get_universe(universe)
        return uni.get_channel(channel)
    
    def set_fixture(self, universe: int, start_address: int, values: list[int]):
        """Set values for a fixture."""
        uni = self.get_universe(universe)
        uni.set_channels(start_address, values)
    
    def blackout(self):
        """Set all universes to 0."""
        with self._lock:
            for uni in self.universes.values():
                uni.clear()
    
    def test_fixture(self, universe: int, start_address: int, channel_count: int):
        """Send all channels of a fixture to 255 for testing."""
        uni = self.get_universe(universe)
        uni.full_on(start_address, channel_count)
    
    def _build_artnet_packet(self, universe: ArtNetUniverse) -> bytes:
        """Build an Art-Net DMX packet."""
        # Increment sequence
        universe.sequence = (universe.sequence + 1) % 256
        
        # Start with a consistent snapshot of the data
        with universe.lock:
            scaled_data = bytearray(universe.data)
        
        # Apply blackout - zero out dimmer and shutter channels
        if self.blackout_active:
            dimmer_chs = self.dimmer_channels.get(universe.universe, set())
            shutter_chs = self.shutter_channels.get(universe.universe, set())
            for ch in dimmer_chs | shutter_chs:
                if 1 <= ch <= 512:
                    scaled_data[ch - 1] = 0
        # Apply master level to dimmer AND shutter channels - this ensures master fader works in real-time
        # for ALL output, not just effects that go through apply_static()
        elif self.master_level < 1.0:
            dimmer_chs = self.dimmer_channels.get(universe.universe, set())
            shutter_chs = self.shutter_channels.get(universe.universe, set())
            channels_to_scale = dimmer_chs | shutter_chs
            if channels_to_scale:
                # Scale dimmer AND shutter channels by master level
                for ch in channels_to_scale:
                    if 1 <= ch <= 512:
                        idx = ch - 1
                        scaled_data[idx] = int(scaled_data[idx] * self.master_level)
            else:
                # No dimmer/shutter channels defined - scale ALL channels (fallback)
                scaled_data = bytearray(int(v * self.master_level) for v in scaled_data)
        
        packet = bytearray()
        packet.extend(ARTNET_HEADER)
        packet.extend(struct.pack('<H', ARTNET_OPCODE_DMX))  # OpCode (little-endian)
        packet.extend(struct.pack('>H', 14))  # Protocol version (big-endian)
        packet.append(universe.sequence)  # Sequence
        packet.append(0)  # Physical port
        packet.extend(struct.pack('<H', universe.universe))  # Universe (little-endian)
        packet.extend(struct.pack('>H', 512))  # Length (big-endian)
        packet.extend(scaled_data)
        
        return bytes(packet)
    
    def _output_loop(self):
        """Main output loop - sends DMX data at configured FPS."""
        interval = 1.0 / self.fps
        
        while self.running:
            start_time = time.perf_counter()
            
            # Skip sending when output is suppressed (playback loop handles Art-Net)
            if not self.suppress_output:
                with self._lock:
                    for uni in self.universes.values():
                        try:
                            packet = self._build_artnet_packet(uni)
                            self.socket.sendto(packet, (self.ip, ARTNET_PORT))
                            self.packets_sent += 1
                        except Exception as e:
                            print(f"Art-Net send error: {e}")
                
                self.last_send_time = time.perf_counter()
            
            # Sleep for remaining time
            elapsed = time.perf_counter() - start_time
            sleep_time = interval - elapsed
            if sleep_time > 0:
                time.sleep(sleep_time)
    
    def send_once(self, universe: int):
        """Send a single packet immediately (for testing)."""
        if not self.socket:
            self.socket = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            self.socket.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
        
        uni = self.get_universe(universe)
        packet = self._build_artnet_packet(uni)
        self.socket.sendto(packet, (self.ip, ARTNET_PORT))
        self.packets_sent += 1


# Global output instance
_output: ArtNetOutput | None = None


def get_artnet_output() -> ArtNetOutput:
    """Get the global Art-Net output instance."""
    global _output
    if _output is None:
        _output = ArtNetOutput()
    return _output


def start_artnet():
    """Start global Art-Net output."""
    get_artnet_output().start()


def stop_artnet():
    """Stop global Art-Net output."""
    global _output
    if _output:
        _output.stop()
        _output = None
