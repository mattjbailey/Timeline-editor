#!/usr/bin/env python3
"""
Test Movement Positions at very low fader levels (near threshold)
"""

import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from lighting_designer.effect_engine import EffectEngine

# Same mock classes as before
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
            MockChannel("Blue", "blue"),
            MockChannel("Pan", "pan"),
            MockChannel("Tilt", "tilt")
        ]

class MockProfile:
    def get_mode(self, mode_name): return MockMode()

class MockFixture:
    def __init__(self):
        self.id = "fixture_1"
        self.universe = 1
        self.address = 1
        self.mode_name = "6ch"
        self.profile = MockProfile()
        self.label = "Test Mover"
        self.home_pan = 128
        self.home_tilt = 128

class MockProject:
    def get_fixture_by_id(self, fid): return None

class MockUniverse:
    def __init__(self, universe_id, artnet):
        self.universe_id = universe_id
        self.artnet = artnet
    
    def set_channel(self, addr, value):
        key = f"uni{self.universe_id}_ch{addr}"
        self.artnet.sent_values[key] = value
        print(f"[DMX] {key} = {value}")

class MockArtNet:
    def __init__(self):
        self.universes = {}
        self.sent_values = {}
    
    def get_universe(self, universe_id):
        if universe_id not in self.universes:
            self.universes[universe_id] = MockUniverse(universe_id, self)
        return self.universes[universe_id]

def test_very_low_fader():
    """Test Movement Positions at very low fader levels."""
    print("=== TESTING VERY LOW FADER LEVELS ===")
    
    artnet = MockArtNet()
    engine = EffectEngine(artnet, MockProject())
    fixture = MockFixture()
    
    test_levels = [0.06, 0.05, 0.04, 0.02, 0.01]  # 6%, 5%, 4%, 2%, 1%
    
    for fader_level in test_levels:
        artnet.sent_values.clear()
        engine._fader_level = fader_level
        
        print(f"\nFader at {fader_level*100:.1f}%:")
        engine.apply_static([fixture], "#ffbf00", 100, skip_pan_tilt=True)
        
        dimmer_value = artnet.sent_values.get("uni1_ch1", 0)
        percentage = (dimmer_value / 255) * 100
        
        print(f"  Dimmer output: {dimmer_value}/255 ({percentage:.1f}%)")
        
        if dimmer_value == 0:
            print(f"  ❌ NO LIGHT - This could be the issue!")
        elif dimmer_value < 10:
            print(f"  ⚠️  Very dim - might appear as no light")
        else:
            print(f"  ✅ Should be visible")

def test_zero_fader_level():
    """Test what happens when fader level is exactly zero."""
    print("\n=== TESTING ZERO FADER LEVEL ===")
    
    artnet = MockArtNet()
    engine = EffectEngine(artnet, MockProject())
    fixture = MockFixture()
    
    # Test exact zero
    engine._fader_level = 0.0
    engine.apply_static([fixture], "#ffbf00", 100)
    
    dimmer_value = artnet.sent_values.get("uni1_ch1", 0)
    print(f"Zero fader: Dimmer = {dimmer_value} (should be 0)")
    
    # Test None (should default to 1.0)
    artnet.sent_values.clear()
    engine._fader_level = None
    engine.apply_static([fixture], "#ffbf00", 100)
    
    dimmer_value = artnet.sent_values.get("uni1_ch1", 0)
    print(f"None fader: Dimmer = {dimmer_value} (should be 255)")

def test_fader_level_persistence():
    """Test that fader level persists through multiple operations."""
    print("\n=== TESTING FADER LEVEL PERSISTENCE ===")
    
    artnet = MockArtNet()
    engine = EffectEngine(artnet, MockProject())
    fixture = MockFixture()
    
    # Set fader level
    engine._fader_level = 0.3
    print(f"Initial fader level: {engine._fader_level}")
    
    # Apply effect
    engine.apply_static([fixture], "#ffbf00", 100)
    print(f"After apply_static: {getattr(engine, '_fader_level', 'NOT SET')}")
    
    # Check if it's still there
    artnet.sent_values.clear()
    engine.apply_static([fixture], "#ff0000", 100)
    dimmer_value = artnet.sent_values.get("uni1_ch1", 0)
    print(f"Second call: Dimmer = {dimmer_value} (should be ~76)")

if __name__ == "__main__":
    test_very_low_fader()
    test_zero_fader_level()
    test_fader_level_persistence()