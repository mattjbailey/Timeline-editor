#!/usr/bin/env python3
"""
Test fader scaling for RGB-only fixtures (no dimmer channel).
This test verifies that fader_level is applied to RGB values when no dimmer exists.
"""

import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from lighting_designer.effect_engine import EffectEngine

# Mock classes for testing RGB-only fixture
class MockChannel:
    def __init__(self, name, channel_type):
        self.name = name
        self.type = channel_type

class MockModeRGB:
    """Mode with only RGB channels, no dimmer."""
    def __init__(self):
        self.channels = [
            MockChannel("Red", "red"), 
            MockChannel("Green", "green"),
            MockChannel("Blue", "blue")
        ]

class MockProfile:
    def __init__(self):
        self.name = "Test RGB Strip"
    
    def get_mode(self, mode_name):
        return MockModeRGB()

class MockFixture:
    def __init__(self):
        self.universe = 1
        self.address = 1
        self.mode_name = "3ch"
        self.profile = MockProfile()
        self.label = "RGB Strip"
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

def test_rgb_fader_scaling():
    """Test that fader_level properly scales RGB values when no dimmer exists."""
    print("=== Testing RGB Fader Scaling (No Dimmer) ===")
    
    # Setup
    artnet = MockArtNet()
    project = MockProject()
    engine = EffectEngine(artnet, project)
    fixture = MockFixture()
    
    # Test 1: Full intensity + Full fader should output full RGB
    print("\nTest 1: Full intensity + Full fader")
    engine._fader_level = 1.0
    engine.apply_static([fixture], "#FF8040", 100)  # Red=255, Green=128, Blue=64
    
    red_value = artnet.sent_values.get("uni1_ch1", 0)
    green_value = artnet.sent_values.get("uni1_ch2", 0)
    blue_value = artnet.sent_values.get("uni1_ch3", 0)
    
    print(f"RGB Values: {red_value}, {green_value}, {blue_value}")
    assert red_value == 255, f"Expected red=255, got {red_value}"
    assert green_value == 128, f"Expected green=128, got {green_value}"
    assert blue_value == 64, f"Expected blue=64, got {blue_value}"
    
    # Test 2: Full intensity + Half fader should halve RGB values
    print("\nTest 2: Full intensity + Half fader")
    artnet.sent_values.clear()
    engine._fader_level = 0.5
    engine.apply_static([fixture], "#FF8040", 100)  # Red=255, Green=128, Blue=64
    
    red_value = artnet.sent_values.get("uni1_ch1", 0)
    green_value = artnet.sent_values.get("uni1_ch2", 0)
    blue_value = artnet.sent_values.get("uni1_ch3", 0)
    
    print(f"RGB Values: {red_value}, {green_value}, {blue_value}")
    expected_red = int(255 * 0.5)    # 127
    expected_green = int(128 * 0.5)  # 64  
    expected_blue = int(64 * 0.5)    # 32
    assert red_value == expected_red, f"Expected red={expected_red}, got {red_value}"
    assert green_value == expected_green, f"Expected green={expected_green}, got {green_value}"
    assert blue_value == expected_blue, f"Expected blue={expected_blue}, got {blue_value}"
    
    # Test 3: Half intensity + Half fader should quarter RGB values
    print("\nTest 3: Half intensity + Half fader")
    artnet.sent_values.clear()
    engine._fader_level = 0.5
    engine.apply_static([fixture], "#FF8040", 50)  # 50% intensity
    
    red_value = artnet.sent_values.get("uni1_ch1", 0)
    green_value = artnet.sent_values.get("uni1_ch2", 0)
    blue_value = artnet.sent_values.get("uni1_ch3", 0)
    
    print(f"RGB Values: {red_value}, {green_value}, {blue_value}")
    # 50% intensity first: 255*0.5=127.5, 128*0.5=64, 64*0.5=32
    # Then 50% fader: 127*0.5=63.5, 64*0.5=32, 32*0.5=16
    expected_red = int(255 * 0.5 * 0.5)    # ~63
    expected_green = int(128 * 0.5 * 0.5)  # 32
    expected_blue = int(64 * 0.5 * 0.5)    # 16
    assert red_value == expected_red, f"Expected red={expected_red}, got {red_value}"
    assert green_value == expected_green, f"Expected green={expected_green}, got {green_value}"
    assert blue_value == expected_blue, f"Expected blue={expected_blue}, got {blue_value}"
    
    print("\n✓ All RGB fader scaling tests passed!")

if __name__ == "__main__":
    test_rgb_fader_scaling()