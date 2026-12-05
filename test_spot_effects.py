"""
Test that spot fixtures preserve effect and gobo channels when not explicitly set.
This verifies the fix for spots turning white instead of running effects.
"""

import sys
import os

# Add parent directory to path for imports
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from lighting_designer.effect_engine import EffectEngine, EffectParameters
from lighting_designer.models import LightingProject, PatchedFixture, FixtureProfile, FixtureMode, FixtureChannel
from lighting_designer.artnet import get_artnet_output, start_artnet

print("=" * 60)
print("SPOT FIXTURE EFFECT PRESERVATION TEST")
print("=" * 60)

# Create a test project with a spot fixture
project = LightingProject(name="Test")

# Create a spot fixture profile with effect and gobo channels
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
        FixtureChannel(name="Red", type="red"),
        FixtureChannel(name="Green", type="green"),
        FixtureChannel(name="Blue", type="blue"),
        FixtureChannel(name="Pan", type="pan"),
        FixtureChannel(name="Tilt", type="tilt"),
        FixtureChannel(name="Effect", type="effect"),  # Effect channel
        FixtureChannel(name="Gobo", type="gobo"),      # Gobo channel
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

print("\nStep 1: Manually set effect channel to 128 and gobo to 64")
artnet.set_channel(1, 7, 128)  # Effect channel
artnet.set_channel(1, 8, 64)   # Gobo channel
print(f"  Effect channel (DMX 7): {artnet.get_universe(1).get_channel(7)}")
print(f"  Gobo channel (DMX 8): {artnet.get_universe(1).get_channel(8)}")

print("\nStep 2: Apply a static white effect (no effect_channel or gobo specified)")
effect = EffectParameters(
    effect_type="static",
    color="#ffffff",
    intensity=100,
    effect_channel_value=-1,  # Not specified
    gobo_value=0,             # Not specified
)
engine.start_effect(effect)

print("\nStep 3: Check if effect and gobo channels were preserved")
effect_val = artnet.get_universe(1).get_channel(7)
gobo_val = artnet.get_universe(1).get_channel(8)
print(f"  Effect channel (DMX 7): {effect_val} (expected 128)")
print(f"  Gobo channel (DMX 8): {gobo_val} (expected 64)")

# Verify the fix
if effect_val == 128 and gobo_val == 64:
    print("\n✓ SUCCESS: Effect and gobo channels were preserved!")
    print("  Spot fixtures will now maintain their manual effect/gobo settings")
    print("  when quick effects are applied.")
else:
    print(f"\n✗ FAIL: Channels were not preserved!")
    print(f"  Effect channel: expected 128, got {effect_val}")
    print(f"  Gobo channel: expected 64, got {gobo_val}")
    sys.exit(1)

print("\nStep 4: Apply another effect with explicit gobo=20")
effect2 = EffectParameters(
    effect_type="static",
    color="#ff0000",
    intensity=80,
    effect_channel_value=-1,  # Still not specified
    gobo_value=20,            # NOW specified
)
engine.start_effect(effect2)

print("\nStep 5: Check if explicit gobo was applied, effect preserved")
effect_val2 = artnet.get_universe(1).get_channel(7)
gobo_val2 = artnet.get_universe(1).get_channel(8)
print(f"  Effect channel (DMX 7): {effect_val2} (expected 128, still preserved)")
print(f"  Gobo channel (DMX 8): {gobo_val2} (expected 20, newly set)")

if effect_val2 == 128 and gobo_val2 == 20:
    print("\n✓ SUCCESS: Effect preserved, gobo updated as requested!")
else:
    print(f"\n✗ FAIL: Values incorrect!")
    print(f"  Effect channel: expected 128, got {effect_val2}")
    print(f"  Gobo channel: expected 20, got {gobo_val2}")
    sys.exit(1)

print("\n" + "=" * 60)
print("ALL TESTS PASSED!")
print("=" * 60)
print("\nThe fix ensures spot fixtures maintain their effect/gobo settings")
print("when color/intensity adjustments are made, preventing the 'white spot'")
print("problem where all effects were being cleared.")
