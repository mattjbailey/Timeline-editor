"""
Test that presets apply colors correctly to fixtures with color wheels.
This reproduces the issue where MIDI-triggered presets show white spots.
"""

import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from lighting_designer.effect_engine import EffectEngine, EffectParameters
from lighting_designer.models import (
    LightingProject, PatchedFixture, FixtureProfile, FixtureMode,
    FixtureChannel, EffectPreset
)
from lighting_designer.artnet import get_artnet_output, start_artnet

print("=" * 70)
print("PRESET COLOR WHEEL TEST")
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

print("\nScenario: User saves a RED preset and triggers it via MIDI")
print("-" * 70)

# Create a preset with RED color (like a saved effect)
preset = EffectPreset(
    id="test-red",
    name="Red Static",
    category="Test",
    effect_type="static",
    color="#ff0000",  # RED
    color_name="red",
    intensity=100,
    speed_bpm=120,
    color_wheel_value=-1,  # NOT explicitly set (default)
    target_groups=["all"]
)

print(f"\nPreset configuration:")
print(f"  Name: {preset.name}")
print(f"  Color: {preset.color} ({preset.color_name})")
print(f"  color_wheel_value: {preset.color_wheel_value}")
print(f"  intensity: {preset.intensity}%")

# Convert preset to effect parameters (like _execute_preset does)
effect = EffectParameters(
    effect_type=preset.effect_type,
    color=preset.color,
    intensity=preset.intensity,
    color_wheel_value=preset.color_wheel_value,
    target_groups=preset.target_groups
)

print(f"\nApplying preset effect...")
engine.start_effect(effect)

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
    print("\n✓ SUCCESS: Color wheel was set to RED (32)")
    print("  Spots will show the correct color from the preset")
elif color_wheel_val == 0:
    print("\n✗ FAIL: Color wheel is at WHITE (0)")
    print("  This is the bug - preset color was not applied to color wheel")
    print("  Spots will appear white instead of red")
    sys.exit(1)
else:
    print(f"\n? UNEXPECTED: Color wheel is at {color_wheel_val}")
    print(f"  Expected 32 for red, got {color_wheel_val}")
    sys.exit(1)

print("\n" + "=" * 70)
print("TEST PASSED!")
print("=" * 70)
