"""Test multi-MIDI controller support."""

import sys
import os

# Set up path like lighting_designer/main.py does
sys.path.insert(0, os.path.join(os.path.dirname(__file__), 'lighting_designer'))

from PyQt6.QtWidgets import QApplication
from gui import get_midi_manager

def test_multi_midi():
    """Test that MIDI manager supports multiple connections."""
    app = QApplication(sys.argv)
    
    midi_mgr = get_midi_manager()
    
    print("[TEST] MIDI available:", midi_mgr.is_available)
    print("[TEST] Available ports:", midi_mgr.get_input_ports())
    print("[TEST] Initially connected:", midi_mgr.is_connected)
    print("[TEST] Connected devices:", midi_mgr.get_connected_devices())
    
    # Test data structure
    print("\n[TEST] Connection structure test:")
    print(f"  _connections type: {type(midi_mgr._connections)}")
    print(f"  _connections value: {midi_mgr._connections}")
    
    # Test get_connected_devices returns empty list
    assert isinstance(midi_mgr.get_connected_devices(), list), "get_connected_devices should return list"
    assert midi_mgr.get_connected_devices() == [], "Should start with no connections"
    
    # Test is_connected returns False when no connections
    assert not midi_mgr.is_connected, "is_connected should be False with no connections"
    
    # Test connecting to multiple non-existent devices doesn't crash
    result1 = midi_mgr.connect("FakeDevice1")
    result2 = midi_mgr.connect("FakeDevice2")
    print(f"\n[TEST] Connect to fake devices: result1={result1}, result2={result2}")
    print(f"[TEST] Connected devices after fake connects: {midi_mgr.get_connected_devices()}")
    
    # Test disconnect_port with non-existent device doesn't crash
    midi_mgr.disconnect_port("NonExistent")
    print("[TEST] disconnect_port on non-existent device: OK")
    
    # Test disconnect all
    midi_mgr.disconnect()
    print(f"[TEST] After disconnect_all, connections: {midi_mgr.get_connected_devices()}")
    assert len(midi_mgr._connections) == 0, "All connections should be cleared"
    
    print("\n✓ All multi-MIDI structure tests passed!")
    
    sys.exit(0)

if __name__ == '__main__':
    test_multi_midi()
