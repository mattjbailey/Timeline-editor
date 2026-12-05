"""
Test that fader intensity only controls dimmer, not RGB color values.
This verifies that colors stay constant as fader moves.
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
print("FADER INTENSITY TEST - RGB Color Constancy")
print("=" * 70)

# Create test project with RGB fixture (has dimmer + RGB)
project = LightingProject(name="Test")

profile = FixtureProfile(
    manufacturer="Test",
    name="RGB Par",
    modes=[],
    category="par"
)

mode = FixtureMode(
    name="RGBW",
    channels=[
        FixtureChannel(name="Dimmer", type="dimmer"),
        FixtureChannel(name="Red", type="red"),
        FixtureChannel(name="Green", type="green"),
        FixtureChannel(name="Blue", type="blue"),
        FixtureChannel(name="Shutter", type="shutter"),
    ]
)
profile.modes = [mode]

fixture = PatchedFixture(
    id="test-rgb-1",
    profile=profile,
    mode_name="RGBW",
    universe=1,
    address=1,
    label="Test RGB Par"
)
project.fixtures = [fixture]

# Start Art-Net
start_artnet()
artnet = get_artnet_output()
engine = EffectEngine(artnet, project)

print("\nTest: RED effect at different fader levels")
print("-" * 70)

# Test at 25%, 50%, 75%, and 100% fader levels
test_levels = [25, 50, 75, 100]

for level in test_levels:
    print(f"\nFader at {level}%:")
    
    # Check fixture mode channels for debugging
    mode = fixture.profile.get_mode("RGBW")
    print(f"  Fixture channels: {[ch.name + '(' + ch.type + ')' for ch in mode.channels]}")
    has_dimmer = any(ch.type.lower() in ('dimmer', 'intensity', 'master', 'master dimmer') 
                    for ch in mode.channels)
    print(f"  Has dimmer: {has_dimmer}")
    
    # Create RED effect with fader-controlled intensity
    effect = EffectParameters(
        effect_type="static",
        color="#ff0000",  # Pure RED
        intensity=level,   # Fader controls this
        target_groups=["all"]
    )
    
    # Start via HTP (fader execution path)
    engine.start_effect_htp(f"test-{level}", effect, fader_level=level/100.0)
    time.sleep(0.1)  # Let merge loop run
    
    # Check DMX output
    dimmer = artnet.get_universe(1).get_channel(1)
    red = artnet.get_universe(1).get_channel(2)
    green = artnet.get_universe(1).get_channel(3)
    blue = artnet.get_universe(1).get_channel(4)
    
    expected_dimmer = int(255 * level / 100)
    expected_red = 255  # Should ALWAYS be full red
    expected_green = 0
    expected_blue = 0
    
    print(f"  Dimmer: {dimmer} (expected {expected_dimmer})")
    print(f"  Red:    {red} (expected {expected_red})")
    print(f"  Green:  {green} (expected {expected_green})")
    print(f"  Blue:   {blue} (expected {expected_blue})")
    
    # Check if RGB stays constant
    if red != expected_red:
        print(f"\n✗ FAIL at {level}%: Red channel is {red}, should be {expected_red}")
        print("  RGB is being scaled by fader - color will appear wrong!")
        engine.stop_all_effects_htp(blackout=False)
        sys.exit(1)
    
    # Check if dimmer is correct
    tolerance = 2  # Allow small rounding difference
    if abs(dimmer - expected_dimmer) > tolerance:
        print(f"\n✗ FAIL at {level}%: Dimmer is {dimmer}, expected {expected_dimmer}")
        engine.stop_all_effects_htp(blackout=False)
        sys.exit(1)
    
    print(f"  ✓ Correct: RGB stays at full values, dimmer scales properly")

engine.stop_all_effects_htp(blackout=False)

print("\n" + "=" * 70)
print("✓ ALL TESTS PASSED!")
print("=" * 70)
print("\nThe fader now correctly controls only the dimmer channel.")
print("RGB color values stay constant, so the color looks correct at all")
print("brightness levels. The fader acts as a master brightness control,")
print("not a color mixer.")
