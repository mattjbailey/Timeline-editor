"""
Comprehensive test for spot fixtures via HTP (fader) execution.
Tests: static color, movement, intensity, rainbow, pulse.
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
print("COMPREHENSIVE SPOT FIXTURE TEST - HTP Fader Execution")
print("=" * 80)

# Create realistic spot fixture with color wheel
project = LightingProject(name="Test")

profile = FixtureProfile(
    manufacturer="Test",
    name="Moving Head Spot",
    modes=[],
    category="moving_head"
)

mode = FixtureMode(
    name="Standard",
    channels=[
        FixtureChannel(name="Pan", type="pan"),           # Ch 1
        FixtureChannel(name="Tilt", type="tilt"),         # Ch 2
        FixtureChannel(name="Pan/Tilt Speed", type="pan_tilt_speed"),  # Ch 3
        FixtureChannel(name="Dimmer", type="dimmer"),     # Ch 4
        FixtureChannel(name="Shutter", type="shutter"),   # Ch 5
        FixtureChannel(name="Color Wheel", type="color_wheel", color_wheel_colors=[
            {"name": "Open", "value": 0, "color": "#ffffff"},
            {"name": "Red", "value": 18, "color": "#ff0000"},
            {"name": "Orange", "value": 36, "color": "#ff8800"},
            {"name": "Yellow", "value": 54, "color": "#ffff00"},
            {"name": "Green", "value": 72, "color": "#00ff00"},
            {"name": "Cyan", "value": 90, "color": "#00ffff"},
            {"name": "Blue", "value": 108, "color": "#0000ff"},
            {"name": "Magenta", "value": 126, "color": "#ff00ff"},
        ]),  # Ch 6
        FixtureChannel(name="Gobo", type="gobo"),         # Ch 7
        FixtureChannel(name="Prism", type="prism"),       # Ch 8
        FixtureChannel(name="Effect", type="effect"),     # Ch 9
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

def read_dmx():
    """Read all DMX channels for the fixture."""
    return {
        'pan': artnet.get_universe(1).get_channel(1),
        'tilt': artnet.get_universe(1).get_channel(2),
        'pan_tilt_speed': artnet.get_universe(1).get_channel(3),
        'dimmer': artnet.get_universe(1).get_channel(4),
        'shutter': artnet.get_universe(1).get_channel(5),
        'color_wheel': artnet.get_universe(1).get_channel(6),
        'gobo': artnet.get_universe(1).get_channel(7),
        'prism': artnet.get_universe(1).get_channel(8),
        'effect': artnet.get_universe(1).get_channel(9),
    }

def print_dmx(dmx, label=""):
    """Print DMX values."""
    if label:
        print(f"\n{label}:")
    print(f"  Pan:         {dmx['pan']:3d}  (movement)")
    print(f"  Tilt:        {dmx['tilt']:3d}  (movement)")
    print(f"  Dimmer:      {dmx['dimmer']:3d}  (brightness)")
    print(f"  Shutter:     {dmx['shutter']:3d}  (should be 255=open)")
    print(f"  Color Wheel: {dmx['color_wheel']:3d}  (color selection)")
    print(f"  Gobo:        {dmx['gobo']:3d}  (pattern)")
    print(f"  Prism:       {dmx['prism']:3d}  (effect)")
    print(f"  Effect:      {dmx['effect']:3d}  (built-in effect)")

# ===========================================================================
# Test 1: Static RED effect with CIRCLE movement at 50% fader
# ===========================================================================
print("\n" + "=" * 80)
print("TEST 1: Static RED + Circle Movement @ 50% Fader")
print("=" * 80)

effect1 = EffectParameters(
    effect_type="static",
    color="#ff0000",  # RED
    intensity=100,
    movement_pattern="circle",
    pan_min=64,
    pan_max=191,
    tilt_min=64,
    tilt_max=191,
    speed_bpm=60,
    target_groups=["all"]
)

engine.start_effect_htp("test1", effect1, fader_level=0.5)
time.sleep(0.2)

dmx1 = read_dmx()
print_dmx(dmx1, "Initial State")

# Verify expectations
errors = []
if dmx1['dimmer'] < 120 or dmx1['dimmer'] > 135:
    errors.append(f"Dimmer should be ~127 at 50% fader, got {dmx1['dimmer']}")
if dmx1['color_wheel'] != 18:  # RED = 18
    errors.append(f"Color wheel should be 18 (RED), got {dmx1['color_wheel']}")
if dmx1['shutter'] != 255:
    errors.append(f"Shutter should be 255 (open), got {dmx1['shutter']}")
if dmx1['pan'] == 0 and dmx1['tilt'] == 0:
    errors.append(f"Pan/Tilt should have movement values, got 0/0")

# Wait and check movement animation
time.sleep(0.3)
dmx1b = read_dmx()
print_dmx(dmx1b, "After 0.3s (movement should change)")

if dmx1['pan'] == dmx1b['pan'] and dmx1['tilt'] == dmx1b['tilt']:
    errors.append(f"Pan/Tilt not animating (no change over time)")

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
# Test 2: PULSE effect with BLUE at 75% fader
# ===========================================================================
print("\n" + "=" * 80)
print("TEST 2: Pulse BLUE @ 75% Fader")
print("=" * 80)

effect2 = EffectParameters(
    effect_type="pulse",
    color="#0000ff",  # BLUE
    intensity=100,
    intensity_min=20,
    intensity_max=100,
    speed_bpm=120,
    target_groups=["all"]
)

engine.start_effect_htp("test2", effect2, fader_level=0.75)
time.sleep(0.2)

dmx2 = read_dmx()
print_dmx(dmx2, "Pulse Effect State")

errors = []
if dmx2['color_wheel'] != 108:  # BLUE = 108
    errors.append(f"Color wheel should be 108 (BLUE), got {dmx2['color_wheel']}")
if dmx2['dimmer'] == 0:
    errors.append(f"Dimmer should be pulsing (not 0), got {dmx2['dimmer']}")

# Check if dimmer is pulsing
time.sleep(0.3)
dmx2b = read_dmx()
print_dmx(dmx2b, "After 0.3s (dimmer should pulse)")

if dmx2['dimmer'] == dmx2b['dimmer']:
    errors.append(f"Dimmer not pulsing (no change over time)")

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
# Test 3: RAINBOW effect at 100% fader
# ===========================================================================
print("\n" + "=" * 80)
print("TEST 3: Rainbow @ 100% Fader")
print("=" * 80)

effect3 = EffectParameters(
    effect_type="rainbow",
    intensity=100,
    speed_bpm=30,  # Slower - 2 seconds per cycle
    target_groups=["all"]
)

engine.start_effect_htp("test3", effect3, fader_level=1.0)
time.sleep(0.2)

dmx3 = read_dmx()
print_dmx(dmx3, "Rainbow Effect State")

errors = []
if dmx3['dimmer'] < 250:
    errors.append(f"Dimmer should be 255 at 100% fader, got {dmx3['dimmer']}")
if dmx3['color_wheel'] == 0:
    errors.append(f"Color wheel should have a color (not 0/white), got {dmx3['color_wheel']}")

# Check if color wheel cycles
time.sleep(1.0)  # Wait longer - rainbow cycles slowly
dmx3b = read_dmx()
print_dmx(dmx3b, "After 1.0s (color should cycle)")

if dmx3['color_wheel'] == dmx3b['color_wheel']:
    errors.append(f"Color wheel not cycling through colors")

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
# Test 4: Static GREEN + SWEEP movement at 25% fader (low intensity test)
# ===========================================================================
print("\n" + "=" * 80)
print("TEST 4: Static GREEN + Sweep @ 25% Fader (Low Intensity)")
print("=" * 80)

effect4 = EffectParameters(
    effect_type="static",
    color="#00ff00",  # GREEN
    intensity=100,
    movement_pattern="sweep",
    pan_min=50,
    pan_max=200,
    tilt_min=80,
    tilt_max=150,
    speed_bpm=80,
    target_groups=["all"]
)

engine.start_effect_htp("test4", effect4, fader_level=0.25)
time.sleep(0.2)

dmx4 = read_dmx()
print_dmx(dmx4, "Low Intensity State")

errors = []
if dmx4['dimmer'] < 60 or dmx4['dimmer'] > 68:
    errors.append(f"Dimmer should be ~64 at 25% fader, got {dmx4['dimmer']}")
if dmx4['color_wheel'] != 72:  # GREEN = 72
    errors.append(f"Color wheel should be 72 (GREEN), got {dmx4['color_wheel']}")
if dmx4['pan'] == 0 and dmx4['tilt'] == 0:
    errors.append(f"Pan/Tilt should have movement values at low intensity")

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
print("\nSpot fixture behavior via fader is now correct:")
print("  ✓ Colors map to color wheel correctly")
print("  ✓ Dimmer scales with fader level")
print("  ✓ Movement patterns animate pan/tilt")
print("  ✓ Pulse effects modulate intensity")
print("  ✓ Rainbow cycles through color wheel")
print("  ✓ Low intensity (25% fader) works correctly")
print("  ✓ Shutter stays open (255)")
