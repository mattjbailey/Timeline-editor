"""Test multi-MIDI controller support with real device."""

import sys
import os

# Set up path like lighting_designer/main.py does
sys.path.insert(0, os.path.join(os.path.dirname(__file__), 'lighting_designer'))

from PyQt6.QtWidgets import QApplication
from gui import get_midi_manager

def test_real_multi_midi():
    """Test that MIDI manager can connect to multiple real devices."""
    app = QApplication(sys.argv)
    
    midi_mgr = get_midi_manager()
    
    print("[TEST] MIDI available:", midi_mgr.is_available)
    available = midi_mgr.get_input_ports()
    print(f"[TEST] Available ports ({len(available)}):")
    for port in available:
        print(f"  - {port}")
    
    if len(available) == 0:
        print("\n[TEST] No MIDI devices available, cannot test real connection")
        sys.exit(0)
    
    # Test connecting to first available device
    first_port = available[0]
    print(f"\n[TEST] Connecting to first device: {first_port}")
    result = midi_mgr.connect(first_port)
    print(f"[TEST] Connection result: {result}")
    print(f"[TEST] Is connected: {midi_mgr.is_connected}")
    print(f"[TEST] Connected devices: {midi_mgr.get_connected_devices()}")
    
    # Test connecting to same device again (should return True without duplicate)
    print(f"\n[TEST] Attempting to connect to same device again...")
    result2 = midi_mgr.connect(first_port)
    print(f"[TEST] Second connection result: {result2}")
    print(f"[TEST] Connected devices: {midi_mgr.get_connected_devices()}")
    assert len(midi_mgr.get_connected_devices()) == 1, "Should not have duplicate connections"
    
    # If there's a second device, connect to it too
    if len(available) > 1:
        second_port = available[1]
        print(f"\n[TEST] Connecting to second device: {second_port}")
        result3 = midi_mgr.connect(second_port)
        print(f"[TEST] Connection result: {result3}")
        print(f"[TEST] Connected devices: {midi_mgr.get_connected_devices()}")
        
        if result3:
            assert len(midi_mgr.get_connected_devices()) == 2, "Should have 2 connections"
            print("✓ Successfully connected to 2 devices simultaneously!")
            
            # Test disconnecting specific port
            print(f"\n[TEST] Disconnecting first device: {first_port}")
            midi_mgr.disconnect_port(first_port)
            print(f"[TEST] Connected devices: {midi_mgr.get_connected_devices()}")
            assert len(midi_mgr.get_connected_devices()) == 1, "Should have 1 connection left"
            assert midi_mgr.get_connected_devices()[0] == second_port, "Second device should remain"
            print("✓ Successfully disconnected specific device!")
    
    # Disconnect all
    print(f"\n[TEST] Disconnecting all devices...")
    midi_mgr.disconnect()
    print(f"[TEST] Connected devices: {midi_mgr.get_connected_devices()}")
    assert len(midi_mgr.get_connected_devices()) == 0, "All connections should be cleared"
    assert not midi_mgr.is_connected, "is_connected should be False"
    
    print("\n✓ All real multi-MIDI tests passed!")
    
    sys.exit(0)

if __name__ == '__main__':
    test_real_multi_midi()
