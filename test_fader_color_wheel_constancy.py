"""
Test that fader intensity correctly handles color wheel fixtures.
Color wheel position should stay constant while dimmer scales.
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
print("FADER INTENSITY TEST - Color Wheel Constancy")
print("=" * 70)

# Create test project with color wheel spot fixture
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
            {"name": "Red", "value": 32, "color": "#ff0000"},
            {"name": "Blue", "value": 64, "color": "#0000ff"},
            {"name": "Green", "value": 96, "color": "#00ff00"},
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
    label="Test Spot"
)
project.fixtures = [fixture]

# Start Art-Net
start_artnet()
artnet = get_artnet_output()
engine = EffectEngine(artnet, project)

print("\nTest: RED color wheel position at different fader levels")
print("-" * 70)

# Test at 25%, 50%, 75%, and 100% fader levels
test_levels = [25, 50, 75, 100]

for level in test_levels:
    print(f"\nFader at {level}%:")
    
    # Create RED effect with fader-controlled intensity
    effect = EffectParameters(
        effect_type="static",
        color="#ff0000",  # RED - should map to DMX 32 on color wheel
        intensity=level,   # Fader controls this
        target_groups=["all"]
    )
    
    # Start via HTP (fader execution path)
    engine.start_effect_htp(f"test-{level}", effect, fader_level=level/100.0)
    time.sleep(0.1)  # Let merge loop run
    
    # Check DMX output
    dimmer = artnet.get_universe(1).get_channel(1)
    shutter = artnet.get_universe(1).get_channel(2)
    color_wheel = artnet.get_universe(1).get_channel(3)
    pan = artnet.get_universe(1).get_channel(4)
    tilt = artnet.get_universe(1).get_channel(5)
    
    expected_dimmer = int(255 * level / 100)
    expected_color_wheel = 32  # RED position, should NEVER change
    
    print(f"  Dimmer:      {dimmer} (expected {expected_dimmer})")
    print(f"  Color Wheel: {color_wheel} (expected {expected_color_wheel})")
    print(f"  Pan:         {pan} (expected 0 - untouched)")
    print(f"  Tilt:        {tilt} (expected 0 - untouched)")
    
    # Check if color wheel stays constant
    if color_wheel != expected_color_wheel:
        print(f"\n✗ FAIL at {level}%: Color wheel is {color_wheel}, should be {expected_color_wheel}")
        print("  Color wheel position is changing with fader!")
        engine.stop_all_effects_htp(blackout=False)
        sys.exit(1)
    
    # Check if dimmer is correct
    tolerance = 2
    if abs(dimmer - expected_dimmer) > tolerance:
        print(f"\n✗ FAIL at {level}%: Dimmer is {dimmer}, expected {expected_dimmer}")
        engine.stop_all_effects_htp(blackout=False)
        sys.exit(1)
    
    # Check that pan/tilt are untouched
    if pan != 0 or tilt != 0:
        print(f"\n✗ FAIL at {level}%: Pan/Tilt should be 0 (untouched by fader)")
        engine.stop_all_effects_htp(blackout=False)
        sys.exit(1)
    
    print(f"  ✓ Correct: Color wheel stays at RED, dimmer scales properly")

engine.stop_all_effects_htp(blackout=False)

print("\n" + "=" * 70)
print("✓ ALL TESTS PASSED!")
print("=" * 70)
print("\nThe fader correctly controls only the dimmer channel for color wheel")
print("fixtures. The color wheel position stays constant (RED = DMX 32),")
print("and pan/tilt are never touched. Only brightness changes with fader.")
