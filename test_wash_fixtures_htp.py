"""
Test RGB wash fixtures (LED pars) via HTP fader execution.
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

print("=" * 80)
print("RGB WASH FIXTURE TEST - HTP Fader Execution")
print("=" * 80)

# Create RGB LED par wash fixture
project = LightingProject(name="Test")

profile = FixtureProfile(
    manufacturer="Test",
    name="LED Par RGBW",
    modes=[],
    category="par"
)

mode = FixtureMode(
    name="RGBW",
    channels=[
        FixtureChannel(name="Red", type="red"),         # Ch 1
        FixtureChannel(name="Green", type="green"),     # Ch 2
        FixtureChannel(name="Blue", type="blue"),       # Ch 3
        FixtureChannel(name="White", type="white"),     # Ch 4
        FixtureChannel(name="Dimmer", type="dimmer"),   # Ch 5
        FixtureChannel(name="Strobe", type="shutter"),  # Ch 6
    ]
)
profile.modes = [mode]

fixture = PatchedFixture(
    id="test-wash-1",
    profile=profile,
    mode_name="RGBW",
    universe=1,
    address=1,
    label="Test Wash",
    location_x=0.5,
    location_y=0.5
)
project.fixtures = [fixture]

# Start Art-Net
start_artnet()
artnet = get_artnet_output()
engine = EffectEngine(artnet, project)

def read_dmx():
    """Read all DMX channels for the fixture."""
    return {
        'red': artnet.get_universe(1).get_channel(1),
        'green': artnet.get_universe(1).get_channel(2),
        'blue': artnet.get_universe(1).get_channel(3),
        'white': artnet.get_universe(1).get_channel(4),
        'dimmer': artnet.get_universe(1).get_channel(5),
        'strobe': artnet.get_universe(1).get_channel(6),
    }

def print_dmx(dmx, label=""):
    """Print DMX values."""
    if label:
        print(f"\n{label}:")
    print(f"  Red:    {dmx['red']:3d}")
    print(f"  Green:  {dmx['green']:3d}")
    print(f"  Blue:   {dmx['blue']:3d}")
    print(f"  White:  {dmx['white']:3d}")
    print(f"  Dimmer: {dmx['dimmer']:3d}")
    print(f"  Strobe: {dmx['strobe']:3d}")

# ===========================================================================
# Test 1: Static RED at 50% fader
# ===========================================================================
print("\n" + "=" * 80)
print("TEST 1: Static RED @ 50% Fader")
print("=" * 80)

effect1 = EffectParameters(
    effect_type="static",
    color="#ff0000",  # RED
    intensity=100,
    target_groups=["all"]
)

engine.start_effect_htp("test1", effect1, fader_level=0.5)
time.sleep(0.2)

dmx1 = read_dmx()
print_dmx(dmx1, "RED at 50% fader")

errors = []
if dmx1['red'] != 255:
    errors.append(f"Red should be 255 (full), got {dmx1['red']}")
if dmx1['green'] != 0:
    errors.append(f"Green should be 0, got {dmx1['green']}")
if dmx1['blue'] != 0:
    errors.append(f"Blue should be 0, got {dmx1['blue']}")
if dmx1['dimmer'] < 120 or dmx1['dimmer'] > 135:
    errors.append(f"Dimmer should be ~127 at 50% fader, got {dmx1['dimmer']}")

if errors:
    print("\n✗ TEST 1 FAILED:")
    for err in errors:
        print(f"  - {err}")
    engine.stop_all_effects_htp(blackout=False)
    sys.exit(1)
else:
    print("\n✓ TEST 1 PASSED")

engine.stop_all_effects_htp(blackout=False)
time.sleep(0.1)

# ===========================================================================
# Test 2: Static BLUE at 25% fader
# ===========================================================================
print("\n" + "=" * 80)
print("TEST 2: Static BLUE @ 25% Fader")
print("=" * 80)

effect2 = EffectParameters(
    effect_type="static",
    color="#0000ff",  # BLUE
    intensity=100,
    target_groups=["all"]
)

engine.start_effect_htp("test2", effect2, fader_level=0.25)
time.sleep(0.2)

dmx2 = read_dmx()
print_dmx(dmx2, "BLUE at 25% fader")

errors = []
if dmx2['red'] != 0:
    errors.append(f"Red should be 0, got {dmx2['red']}")
if dmx2['green'] != 0:
    errors.append(f"Green should be 0, got {dmx2['green']}")
if dmx2['blue'] != 255:
    errors.append(f"Blue should be 255 (full), got {dmx2['blue']}")
if dmx2['dimmer'] < 60 or dmx2['dimmer'] > 68:
    errors.append(f"Dimmer should be ~64 at 25% fader, got {dmx2['dimmer']}")

if errors:
    print("\n✗ TEST 2 FAILED:")
    for err in errors:
        print(f"  - {err}")
    engine.stop_all_effects_htp(blackout=False)
    sys.exit(1)
else:
    print("\n✓ TEST 2 PASSED")

engine.stop_all_effects_htp(blackout=False)
time.sleep(0.1)

# ===========================================================================
# Test 3: Pulse GREEN at 75% fader
# ===========================================================================
print("\n" + "=" * 80)
print("TEST 3: Pulse GREEN @ 75% Fader")
print("=" * 80)

effect3 = EffectParameters(
    effect_type="pulse",
    color="#00ff00",  # GREEN
    intensity=100,
    intensity_min=20,
    intensity_max=100,
    speed_bpm=120,
    target_groups=["all"]
)

engine.start_effect_htp("test3", effect3, fader_level=0.75)
time.sleep(0.2)

dmx3 = read_dmx()
print_dmx(dmx3, "GREEN pulse at 75% fader")

errors = []
if dmx3['red'] != 0:
    errors.append(f"Red should be 0, got {dmx3['red']}")
if dmx3['green'] != 255:
    errors.append(f"Green should be 255 (full), got {dmx3['green']}")
if dmx3['blue'] != 0:
    errors.append(f"Blue should be 0, got {dmx3['blue']}")
if dmx3['dimmer'] == 0:
    errors.append(f"Dimmer should be pulsing (not 0), got {dmx3['dimmer']}")

# Check if dimmer is pulsing
time.sleep(0.3)
dmx3b = read_dmx()
print_dmx(dmx3b, "After 0.3s (dimmer should pulse)")

if dmx3['dimmer'] == dmx3b['dimmer']:
    errors.append(f"Dimmer not pulsing (no change over time)")

if errors:
    print("\n✗ TEST 3 FAILED:")
    for err in errors:
        print(f"  - {err}")
    engine.stop_all_effects_htp(blackout=False)
    sys.exit(1)
else:
    print("\n✓ TEST 3 PASSED")

engine.stop_all_effects_htp(blackout=False)
time.sleep(0.1)

# ===========================================================================
# Test 4: Rainbow at 100% fader
# ===========================================================================
print("\n" + "=" * 80)
print("TEST 4: Rainbow @ 100% Fader")
print("=" * 80)

effect4 = EffectParameters(
    effect_type="rainbow",
    intensity=100,
    speed_bpm=60,
    target_groups=["all"]
)

engine.start_effect_htp("test4", effect4, fader_level=1.0)
time.sleep(0.2)

dmx4 = read_dmx()
print_dmx(dmx4, "Rainbow at 100% fader")

errors = []
if dmx4['dimmer'] < 250:
    errors.append(f"Dimmer should be 255 at 100% fader, got {dmx4['dimmer']}")

# Check if colors are cycling
rgb_sum_1 = dmx4['red'] + dmx4['green'] + dmx4['blue']
if rgb_sum_1 == 0:
    errors.append(f"RGB values all 0 - no color output")

time.sleep(0.5)
dmx4b = read_dmx()
print_dmx(dmx4b, "After 0.5s (colors should change)")

rgb_changed = (dmx4['red'] != dmx4b['red'] or 
               dmx4['green'] != dmx4b['green'] or 
               dmx4['blue'] != dmx4b['blue'])
if not rgb_changed:
    errors.append(f"RGB not cycling (no color change over time)")

if errors:
    print("\n✗ TEST 4 FAILED:")
    for err in errors:
        print(f"  - {err}")
    engine.stop_all_effects_htp(blackout=False)
    sys.exit(1)
else:
    print("\n✓ TEST 4 PASSED")

engine.stop_all_effects_htp(blackout=False)

# ===========================================================================
# SUMMARY
# ===========================================================================
print("\n" + "=" * 80)
print("✓ ALL TESTS PASSED!")
print("=" * 80)
print("\nRGB wash fixture behavior via fader is correct:")
print("  ✓ RGB colors at full saturation")
print("  ✓ Dimmer scales with fader level")
print("  ✓ Pulse effects work correctly")
print("  ✓ Rainbow cycles through colors")
