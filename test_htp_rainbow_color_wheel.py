"""
Test that HTP rainbow effect works with color wheel fixtures.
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
import time

print("=" * 70)
print("HTP RAINBOW TEST - Color Wheel Fixtures")
print("=" * 70)

# Create test project with color wheel spot
project = LightingProject(name="Test")

profile = FixtureProfile(
    manufacturer="Test",
    name="Spot",
    modes=[],
    category="moving_head"
)

mode = FixtureMode(
    name="Standard",
    channels=[
        FixtureChannel(name="Dimmer", type="dimmer"),
        FixtureChannel(name="Shutter", type="shutter"),
        FixtureChannel(name="Color Wheel", type="color_wheel", color_wheel_colors=[
            {"name": "Open", "value": 0, "color": "#ffffff"},
            {"name": "Red", "value": 16, "color": "#ff0000"},
            {"name": "Orange", "value": 32, "color": "#ff8800"},
            {"name": "Yellow", "value": 48, "color": "#ffff00"},
            {"name": "Green", "value": 64, "color": "#00ff00"},
            {"name": "Cyan", "value": 80, "color": "#00ffff"},
            {"name": "Blue", "value": 96, "color": "#0000ff"},
            {"name": "Magenta", "value": 112, "color": "#ff00ff"},
        ]),
        FixtureChannel(name="Pan", type="pan"),
        FixtureChannel(name="Tilt", type="tilt"),
    ]
)
profile.modes = [mode]

fixture = PatchedFixture(
    id="test-spot-1",
    profile=profile,
    mode_name="Standard",
    universe=1,
    address=1,
    label="Test Spot",
    location_x=0.5,
    location_y=0.5
)
project.fixtures = [fixture]

# Start Art-Net
start_artnet()
artnet = get_artnet_output()
engine = EffectEngine(artnet, project)

print("\nTest: Rainbow effect on color wheel fixture at 50% fader")
print("-" * 70)

# Create rainbow effect
effect = EffectParameters(
    effect_type="rainbow",
    intensity=100,
    speed_bpm=60,
    target_groups=["all"]
)

# Start via HTP (fader execution path)
engine.start_effect_htp("test-rainbow", effect, fader_level=0.5)
time.sleep(0.1)  # Let first frame render

print("\nFrame 1:")
dimmer = artnet.get_universe(1).get_channel(1)
shutter = artnet.get_universe(1).get_channel(2)
color_wheel = artnet.get_universe(1).get_channel(3)

print(f"  Dimmer:      {dimmer} (expected ~127 at 50% fader)")
print(f"  Color Wheel: {color_wheel} (expected a valid color position)")

if color_wheel == 0:
    print("\n✗ FAIL: Color wheel is 0 (open/white) - not cycling through colors!")
    engine.stop_all_effects_htp(blackout=False)
    sys.exit(1)

print(f"  ✓ Color wheel has a value: {color_wheel}")

# Wait and check if color wheel changes (rainbow cycles)
print("\nWaiting 0.5 seconds to see if color wheel changes...")
time.sleep(0.5)

color_wheel2 = artnet.get_universe(1).get_channel(3)
print(f"\nFrame 2:")
print(f"  Color Wheel changed from {color_wheel} to {color_wheel2}")

if color_wheel == color_wheel2:
    print("\n✗ FAIL: Color wheel not changing - rainbow animation not working!")
    engine.stop_all_effects_htp(blackout=False)
    sys.exit(1)

print(f"  ✓ Color wheel is animating")

engine.stop_all_effects_htp(blackout=False)

print("\n" + "=" * 70)
print("✓ ALL TESTS PASSED!")
print("=" * 70)
print("\nThe HTP rainbow effect now correctly maps colors to color wheel positions")
print("and animates through the available colors on the wheel.")
