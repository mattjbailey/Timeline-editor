"""
Test that HTP (fader) execution applies movement patterns correctly.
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
print("HTP MOVEMENT TEST - Fader with Circle Movement Pattern")
print("=" * 70)

# Create test project with moving head
project = LightingProject(name="Test")

profile = FixtureProfile(
    manufacturer="Test",
    name="Moving Head",
    modes=[],
    category="moving_head"
)

mode = FixtureMode(
    name="Standard",
    channels=[
        FixtureChannel(name="Dimmer", type="dimmer"),
        FixtureChannel(name="Pan", type="pan"),
        FixtureChannel(name="Tilt", type="tilt"),
        FixtureChannel(name="Red", type="red"),
        FixtureChannel(name="Green", type="green"),
        FixtureChannel(name="Blue", type="blue"),
        FixtureChannel(name="Shutter", type="shutter"),
    ]
)
profile.modes = [mode]

fixture = PatchedFixture(
    id="test-mover-1",
    profile=profile,
    mode_name="Standard",
    universe=1,
    address=1,
    label="Test Mover",
    location_x=0.5,
    location_y=0.5
)
project.fixtures = [fixture]

# Start Art-Net
start_artnet()
artnet = get_artnet_output()
engine = EffectEngine(artnet, project)

print("\nTest: RED static effect with CIRCLE movement at 50% fader")
print("-" * 70)

# Create effect with movement pattern
effect = EffectParameters(
    effect_type="static",
    color="#ff0000",  # RED
    intensity=100,
    movement_pattern="circle",  # Circle movement
    pan_min=64,
    pan_max=191,
    tilt_min=64,
    tilt_max=191,
    speed_bpm=60,  # 1 circle per second
    target_groups=["all"]
)

# Start via HTP (fader execution path)
engine.start_effect_htp("test-movement", effect, fader_level=0.5)
time.sleep(0.1)  # Let first frame render

print("\nChecking DMX output:")
dimmer = artnet.get_universe(1).get_channel(1)
pan = artnet.get_universe(1).get_channel(2)
tilt = artnet.get_universe(1).get_channel(3)
red = artnet.get_universe(1).get_channel(4)
green = artnet.get_universe(1).get_channel(5)
blue = artnet.get_universe(1).get_channel(6)

print(f"  Dimmer: {dimmer} (expected ~127 at 50% fader)")
print(f"  Pan:    {pan} (expected movement, not 0)")
print(f"  Tilt:   {tilt} (expected movement, not 0)")
print(f"  Red:    {red} (expected 255)")
print(f"  Green:  {green} (expected 0)")
print(f"  Blue:   {blue} (expected 0)")

# Check if movement is working
if pan == 0 and tilt == 0:
    print("\n✗ FAIL: Pan and tilt are both 0 - movement not working!")
    engine.stop_all_effects_htp(blackout=False)
    sys.exit(1)

if red != 255:
    print(f"\n✗ FAIL: Red should be 255, got {red}")
    engine.stop_all_effects_htp(blackout=False)
    sys.exit(1)

print("\n✓ Initial position has movement values")

# Wait and check if pan/tilt are changing (movement is animated)
print("\nWaiting 0.5 seconds to see if pan/tilt change...")
time.sleep(0.5)

pan2 = artnet.get_universe(1).get_channel(2)
tilt2 = artnet.get_universe(1).get_channel(3)

print(f"  Pan changed from {pan} to {pan2} (diff: {abs(pan2-pan)})")
print(f"  Tilt changed from {tilt} to {tilt2} (diff: {abs(tilt2-tilt)})")

if pan == pan2 and tilt == tilt2:
    print("\n✗ FAIL: Pan/tilt not changing over time - movement animation not working!")
    engine.stop_all_effects_htp(blackout=False)
    sys.exit(1)

engine.stop_all_effects_htp(blackout=False)

print("\n" + "=" * 70)
print("✓ ALL TESTS PASSED!")
print("=" * 70)
print("\nThe HTP (fader) execution path now correctly applies movement patterns.")
print("Pan/tilt values are animated and change over time, creating the circle pattern.")
