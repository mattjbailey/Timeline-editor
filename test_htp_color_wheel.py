"""
Test that HTP (fader-controlled) effects apply colors correctly to color wheel fixtures.
This tests the fader execution path that uses HTP blending.
"""

import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from lighting_designer.effect_engine import EffectEngine, EffectParameters
from lighting_designer.models import (
    LightingProject, PatchedFixture, FixtureProfile, FixtureMode,
    FixtureChannel
)
from lighting_designer.artnet import get_artnet_output, start_artnet

print("=" * 70)
print("HTP COLOR WHEEL TEST (Fader Execution)")
print("=" * 70)

# Create a test project with a spot fixture that has a color wheel
project = LightingProject(name="Test")

# Create a spot fixture profile with color wheel
profile = FixtureProfile(
    manufacturer="Test",
    name="Test Spot",
    modes=[],
    category="spot"
)

mode = FixtureMode(
    name="Full",
    channels=[
        FixtureChannel(name="Dimmer", type="dimmer"),
        FixtureChannel(
            name="Color Wheel",
            type="color_wheel",
            color_wheel_colors=[
                {"name": "White", "value": 0, "color": "#ffffff"},
                {"name": "Red", "value": 32, "color": "#ff0000"},
                {"name": "Blue", "value": 64, "color": "#0000ff"},
                {"name": "Green", "value": 96, "color": "#00ff00"},
                {"name": "Yellow", "value": 128, "color": "#ffff00"},
            ]
        ),
        FixtureChannel(name="Pan", type="pan"),
        FixtureChannel(name="Tilt", type="tilt"),
        FixtureChannel(name="Shutter", type="shutter"),
    ]
)
profile.modes = [mode]

# Patch a fixture
fixture = PatchedFixture(
    id="test-spot-1",
    profile=profile,
    mode_name="Full",
    universe=1,
    address=1,
    label="Test Spot 1"
)
project.fixtures = [fixture]

# Start Art-Net
start_artnet()
artnet = get_artnet_output()

# Create effect engine
engine = EffectEngine(artnet, project)

print("\nScenario: User triggers RED preset via MIDI fader using HTP blending")
print("-" * 70)

# Create effect parameters for a RED effect
effect = EffectParameters(
    effect_type="static",
    color="#ff0000",  # RED
    intensity=100,
    color_wheel_value=-1,  # NOT explicitly set (should be looked up)
    target_groups=["all"]
)

print(f"\nEffect configuration:")
print(f"  Type: {effect.effect_type}")
print(f"  Color: {effect.color}")
print(f"  color_wheel_value: {effect.color_wheel_value}")
print(f"  intensity: {effect.intensity}%")

print(f"\nStarting effect via HTP path (fader execution)...")
engine.start_effect_htp("test-preset-1", effect, fader_level=1.0)

# Give the merge loop a moment to run
import time
time.sleep(0.2)

# Check what was written to DMX
dimmer_val = artnet.get_universe(1).get_channel(1)
color_wheel_val = artnet.get_universe(1).get_channel(2)
shutter_val = artnet.get_universe(1).get_channel(5)

print(f"\nDMX Output:")
print(f"  Dimmer (ch 1): {dimmer_val} (expected 255)")
print(f"  Color Wheel (ch 2): {color_wheel_val} (expected 32 for RED)")
print(f"  Shutter (ch 5): {shutter_val} (expected 255)")

# Verify the fix
if color_wheel_val == 32:
    print("\n✓ SUCCESS: HTP path correctly set color wheel to RED (32)")
    print("  MIDI fader-triggered presets will show correct colors")
elif color_wheel_val == 0:
    print("\n✗ FAIL: Color wheel is at WHITE (0)")
    print("  This is the bug - HTP path not applying color wheel")
    print("  Fader-triggered spots will appear white")
    sys.exit(1)
else:
    print(f"\n? UNEXPECTED: Color wheel is at {color_wheel_val}")
    print(f"  Expected 32 for red, got {color_wheel_val}")
    sys.exit(1)

# Clean up
engine.stop_all_effects_htp(blackout=False)

print("\n" + "=" * 70)
print("TEST PASSED!")
print("=" * 70)
print("\nThe fix ensures MIDI fader-triggered presets correctly apply colors")
print("to fixtures with color wheels when using HTP blending.")
