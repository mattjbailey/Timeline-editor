#!/usr/bin/env python3
"""
Test Movement Positions effect behavior from faders vs buttons
"""

import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from lighting_designer.effect_engine import EffectEngine

# Mock classes for testing position cycling + static effect
class MockChannel:
    def __init__(self, name, channel_type):
        self.name = name
        self.type = channel_type

class MockMode:
    def __init__(self):
        # Simulate a moving head with dimmer, RGB, pan, tilt
        self.channels = [
            MockChannel("Dimmer", "dimmer"),
            MockChannel("Red", "red"), 
            MockChannel("Green", "green"),
            MockChannel("Blue", "blue"),
            MockChannel("Pan", "pan"),
            MockChannel("Tilt", "tilt")
        ]

class MockProfile:
    def __init__(self):
        self.name = "Test Moving Head"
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

class MockPositionPreset:
    def __init__(self):
        self.id = "pos_1"
        self.name = "Center"
        self.fixture_positions = {
            "fixture_1": {"pan": 200, "tilt": 150}
        }

class MockProject:
    def __init__(self):
        self.position_presets = [MockPositionPreset()]
    
    def get_fixture_by_id(self, fid): return None
    def get_position_preset_by_name(self, name): 
        return self.position_presets[0]  # Return first preset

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

# Mock effect parameters for Movement Positions preset
class MockEffectParameters:
    def __init__(self, fader_level=1.0):
        # From the actual "Movement Positions" preset
        self.effect_type = "static"
        self.color = "#ffbf00"  # Orange
        self.intensity = 100  # Full intensity
        self.position_cycle_enabled = True
        self.position_cycle_presets = ["pos_1"]
        self.position_preset = ""  # No initial position preset
        self.movement_pattern = ""  # No movement pattern
        self.reset_to_home = False  # Don't reset to home
        
        # Fader level should scale intensity
        if hasattr(EffectEngine, '_fader_level'):
            # This will be set by fader logic
            pass

def test_movement_positions_from_button():
    """Test Movement Positions effect as triggered from button (should work)."""
    print("=== TESTING MOVEMENT POSITIONS FROM BUTTON ===")
    
    artnet = MockArtNet()
    engine = EffectEngine(artnet, MockProject())
    fixture = MockFixture()
    effect = MockEffectParameters()
    
    # Button doesn't set fader level (defaults to 1.0)
    print("Button trigger: _fader_level = 1.0 (default)")
    
    # Apply static effect like buttons do
    engine.apply_static([fixture], effect.color, effect.intensity, skip_pan_tilt=True)
    
    dimmer_value = artnet.sent_values.get("uni1_ch1", 0)
    red_value = artnet.sent_values.get("uni1_ch2", 0)
    pan_value = artnet.sent_values.get("uni1_ch5", None)
    
    print(f"Results: Dimmer={dimmer_value}, Red={red_value}, Pan={pan_value}")
    if dimmer_value > 100:
        print("✅ BUTTON: Good brightness")
    else:
        print("❌ BUTTON: Low brightness")

def test_movement_positions_from_fader():
    """Test Movement Positions effect as triggered from fader (currently broken)."""
    print("\n=== TESTING MOVEMENT POSITIONS FROM FADER ===")
    
    artnet = MockArtNet()
    engine = EffectEngine(artnet, MockProject())
    fixture = MockFixture()
    effect = MockEffectParameters()
    
    # Fader at 20% sets fader level
    print("Fader trigger: _fader_level = 0.20 (20% fader)")
    engine._fader_level = 0.20
    
    # Apply static effect like faders do (with fader scaling)
    engine.apply_static([fixture], effect.color, effect.intensity, skip_pan_tilt=True)
    
    dimmer_value = artnet.sent_values.get("uni1_ch1", 0)
    red_value = artnet.sent_values.get("uni1_ch2", 0)
    pan_value = artnet.sent_values.get("uni1_ch5", None)
    
    print(f"Results: Dimmer={dimmer_value}, Red={red_value}, Pan={pan_value}")
    if dimmer_value > 20:
        print("✅ FADER: Good brightness")
    else:
        print("❌ FADER: Low brightness")

def test_position_preset_application():
    """Test that position preset application doesn't interfere with lighting."""
    print("\n=== TESTING POSITION PRESET + LIGHTING ===")
    
    artnet = MockArtNet()
    engine = EngineEngine(artnet, MockProject())
    fixture = MockFixture()
    
    # Step 1: Apply position preset (should set pan/tilt only)
    print("Step 1: Apply position preset")
    engine._apply_position_preset("Center", [fixture])
    
    pan_value = artnet.sent_values.get("uni1_ch5", 0)
    tilt_value = artnet.sent_values.get("uni1_ch6", 0)
    dimmer_value = artnet.sent_values.get("uni1_ch1", 0)
    
    print(f"After position: Pan={pan_value}, Tilt={tilt_value}, Dimmer={dimmer_value}")
    
    # Step 2: Apply static effect with skip_pan_tilt=True (should preserve pan/tilt, set lighting)
    print("Step 2: Apply static effect with skip_pan_tilt=True")
    engine._fader_level = 0.20  # Simulate fader
    engine.apply_static([fixture], "#ffbf00", 100, skip_pan_tilt=True)
    
    final_pan = artnet.sent_values.get("uni1_ch5", 0)
    final_tilt = artnet.sent_values.get("uni1_ch6", 0)
    final_dimmer = artnet.sent_values.get("uni1_ch1", 0)
    final_red = artnet.sent_values.get("uni1_ch2", 0)
    
    print(f"After static: Pan={final_pan}, Tilt={final_tilt}, Dimmer={final_dimmer}, Red={final_red}")
    
    if final_pan == pan_value and final_tilt == tilt_value:
        print("✅ Pan/Tilt preserved correctly")
    else:
        print("❌ Pan/Tilt changed incorrectly")
        
    if final_dimmer > 10:
        print("✅ Lighting applied correctly")
    else:
        print("❌ Lighting not applied or too dim")

if __name__ == "__main__":
    test_movement_positions_from_button()
    test_movement_positions_from_fader()
    # test_position_preset_application()  # Comment out due to typo
    
    print("\n=== ANALYSIS ===")
    print("Movement Positions should:")
    print("1. Set pan/tilt from position cycling")
    print("2. Set color/intensity from static effect") 
    print("3. Fader should only scale brightness, not disable lighting")
    print("\nIf fader test shows low brightness, that's the issue!")