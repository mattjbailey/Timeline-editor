#!/usr/bin/env python3
"""
Test fader scaling functionality in EffectEngine.
This test verifies that fader_level is properly applied to dimmer values.
"""

import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from lighting_designer.effect_engine import EffectEngine

# Mock fixture and project classes for testing
class MockChannel:
    def __init__(self, name, channel_type):
        self.name = name
        self.type = channel_type

class MockMode:
    def __init__(self):
        self.channels = [
            MockChannel("Dimmer", "dimmer"),
            MockChannel("Red", "red"), 
            MockChannel("Green", "green"),
            MockChannel("Blue", "blue")
        ]

class MockProfile:
    def __init__(self):
        self.name = "Test LED Wash"
    
    def get_mode(self, mode_name):
        return MockMode()

class MockFixture:
    def __init__(self):
        self.universe = 1
        self.address = 1
        self.mode_name = "4ch"
        self.profile = MockProfile()
        self.label = "Test Fixture"
        self.home_pan = None
        self.home_tilt = None

class MockProject:
    def get_fixture_by_id(self, fid):
        return None

class MockArtNet:
    def __init__(self):
        self.universes = {}
        self.sent_values = {}  # Track what was sent: {channel_addr: value}
    
    def get_universe(self, universe_id):
        if universe_id not in self.universes:
            self.universes[universe_id] = MockUniverse(universe_id, self)
        return self.universes[universe_id]

class MockUniverse:
    def __init__(self, universe_id, artnet):
        self.universe_id = universe_id
        self.artnet = artnet
        self.channels = {}
    
    def set_channel(self, addr, value):
        """Store the DMX value for verification."""
        key = f"uni{self.universe_id}_ch{addr}"
        self.artnet.sent_values[key] = value
        print(f"[Test] Set {key} = {value}")

def test_fader_scaling():
    """Test that fader_level properly scales dimmer values."""
    print("=== Testing Fader Scaling ===")
    
    # Setup
    artnet = MockArtNet()
    project = MockProject()
    engine = EffectEngine(artnet, project)
    fixture = MockFixture()
    
    # Test 1: Full intensity (100%) with full fader (1.0) should output 255
    print("\nTest 1: Full intensity + Full fader")
    engine._fader_level = 1.0
    engine.apply_static([fixture], "#FFFFFF", 100)
    
    dimmer_value = artnet.sent_values.get("uni1_ch1", 0)
    expected = 255
    print(f"Expected dimmer: {expected}, Actual: {dimmer_value}")
    assert dimmer_value == expected, f"Full fader should output {expected}, got {dimmer_value}"
    
    # Test 2: Full intensity (100%) with half fader (0.5) should output ~128
    print("\nTest 2: Full intensity + Half fader")
    artnet.sent_values.clear()
    engine._fader_level = 0.5
    engine.apply_static([fixture], "#FFFFFF", 100)
    
    dimmer_value = artnet.sent_values.get("uni1_ch1", 0)
    expected = 127  # int(255 * 0.5)
    print(f"Expected dimmer: {expected}, Actual: {dimmer_value}")
    assert dimmer_value == expected, f"Half fader should output {expected}, got {dimmer_value}"
    
    # Test 3: Half intensity (50%) with half fader (0.5) should output ~64
    print("\nTest 3: Half intensity + Half fader")
    artnet.sent_values.clear()
    engine._fader_level = 0.5
    engine.apply_static([fixture], "#FFFFFF", 50)
    
    dimmer_value = artnet.sent_values.get("uni1_ch1", 0)
    # 50% intensity = 127, then scaled by 0.5 fader = 63
    expected = int(127 * 0.5)  # int(int(255 * 0.5) * 0.5)
    print(f"Expected dimmer: {expected}, Actual: {dimmer_value}")
    assert dimmer_value == expected, f"Half intensity + half fader should output {expected}, got {dimmer_value}"
    
    # Test 4: Zero fader should output 0
    print("\nTest 4: Full intensity + Zero fader")
    artnet.sent_values.clear()
    engine._fader_level = 0.0
    engine.apply_static([fixture], "#FFFFFF", 100)
    
    dimmer_value = artnet.sent_values.get("uni1_ch1", 0)
    expected = 0
    print(f"Expected dimmer: {expected}, Actual: {dimmer_value}")
    assert dimmer_value == expected, f"Zero fader should output {expected}, got {dimmer_value}"
    
    print("\n✓ All fader scaling tests passed!")

if __name__ == "__main__":
    test_fader_scaling()