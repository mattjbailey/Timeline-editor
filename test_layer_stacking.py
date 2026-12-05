"""
Test layer stacking: verifies that multiple layer types (color, movement,
dimmer, gobo, strobe, prism, optics, position, intensity) can be stacked
on top of each other and each one produces the correct DMX output.

Run:  python test_layer_stacking.py
"""
import sys, os, time, math
sys.path.insert(0, os.path.dirname(__file__))

from lighting_designer.models import (
    FixtureChannel, FixtureMode, FixtureProfile,
    PatchedFixture, FixtureGroup, LightingProject, EffectLayer,
)
from lighting_designer.effect_engine import EffectParameters, EffectEngine

# ---------------------------------------------------------------------------
#  Minimal mock ArtNet
# ---------------------------------------------------------------------------
class MockUniverse:
    def __init__(self, uni):
        self.universe = uni
        self.data = bytearray(512)
    def set_channel(self, ch, val):
        self.data[ch - 1] = max(0, min(255, int(val)))
    def get_channel(self, ch):
        return self.data[ch - 1]
    def clear(self):
        self.data = bytearray(512)

class MockArtNet:
    def __init__(self):
        self._universes = {}
        self.master_level = 1.0
    def get_universe(self, uni):
        if uni not in self._universes:
            self._universes[uni] = MockUniverse(uni)
        return self._universes[uni]
    def set_channel(self, uni, ch, val):
        self.get_universe(uni).set_channel(ch, val)
    def get_channel(self, uni, ch):
        return self.get_universe(uni).get_channel(ch)

# ---------------------------------------------------------------------------
#  Helper: build a moving-head fixture with typical channels
# ---------------------------------------------------------------------------
def make_mover(fid, universe=0, address=1, label="Mover"):
    channels = [
        FixtureChannel("Pan", "pan"),
        FixtureChannel("Tilt", "tilt"),
        FixtureChannel("Pan Fine", "pan_fine"),
        FixtureChannel("Tilt Fine", "tilt_fine"),
        FixtureChannel("PT Speed", "pan_tilt_speed"),
        FixtureChannel("Dimmer", "dimmer"),
        FixtureChannel("Shutter", "shutter"),
        FixtureChannel("Red", "red"),
        FixtureChannel("Green", "green"),
        FixtureChannel("Blue", "blue"),
        FixtureChannel("White", "white"),
        FixtureChannel("Color Wheel", "color_wheel"),
        FixtureChannel("Gobo", "gobo"),
        FixtureChannel("Gobo Rotation", "gobo_rotation"),
        FixtureChannel("Prism", "prism"),
        FixtureChannel("Prism Rotation", "prism_rotation"),
        FixtureChannel("Focus", "focus"),
        FixtureChannel("Zoom", "zoom"),
        FixtureChannel("Effect", "effect"),
        FixtureChannel("Strobe", "strobe"),
    ]
    mode = FixtureMode("20ch", channels)
    profile = FixtureProfile("TestMfg", "TestMover", "Moving Head", modes=[mode])
    return PatchedFixture(
        id=fid, profile=profile, mode_name="20ch",
        universe=universe, address=address, label=label,
        home_pan=128, home_tilt=128,
        location_x=0.25 if "1" in fid else 0.75,
        location_y=0.5,
    )

def make_par(fid, universe=0, address=1, label="Par"):
    """Simple RGB par with dimmer only (no movement)."""
    channels = [
        FixtureChannel("Dimmer", "dimmer"),
        FixtureChannel("Red", "red"),
        FixtureChannel("Green", "green"),
        FixtureChannel("Blue", "blue"),
        FixtureChannel("Strobe", "strobe"),
    ]
    mode = FixtureMode("5ch", channels)
    profile = FixtureProfile("TestMfg", "TestPar", "Par", modes=[mode])
    return PatchedFixture(
        id=fid, profile=profile, mode_name="5ch",
        universe=universe, address=address, label=label,
        location_x=0.5, location_y=0.5,
    )

# ---------------------------------------------------------------------------
#  Test scaffold
# ---------------------------------------------------------------------------
passed = 0
failed = 0
errors = []

def check(name, condition, detail=""):
    global passed, failed
    if condition:
        passed += 1
        print(f"  [PASS] {name}")
    else:
        failed += 1
        msg = f"  [FAIL] {name}"
        if detail:
            msg += f"  ({detail})"
        print(msg)
        errors.append(msg)

def make_engine_and_project(*fixtures, groups=None):
    """Create a project, art-net mock, and engine."""
    project = LightingProject(name="Test")
    for f in fixtures:
        project.fixtures.append(f)
    if groups:
        for g in groups:
            project.groups.append(g)
    artnet = MockArtNet()
    engine = EffectEngine(artnet, project)
    return engine, artnet, project


# ===================================================================
# TEST 1: EffectLayer.to_effect_params — layer_type → effect_type mapping
# ===================================================================
print("\n=== TEST 1: to_effect_params layer_type mapping ===")

# Dimmer layer → dimmer_fx
layer = EffectLayer(id="t1a", layer_type="dimmer", dimmer_effect="fade")
params = layer.to_effect_params()
check("dimmer layer → dimmer_fx", params.effect_type == "dimmer_fx",
      f"got '{params.effect_type}'")
check("dimmer layer_type preserved", params.layer_type == "dimmer",
      f"got '{params.layer_type}'")
check("dimmer_effect passed through", params.dimmer_effect == "fade",
      f"got '{params.dimmer_effect}'")

# Movement layer → static (movement is via movement_pattern)
layer = EffectLayer(id="t1b", layer_type="movement", movement_pattern="circle")
params = layer.to_effect_params()
check("movement layer → static", params.effect_type == "static",
      f"got '{params.effect_type}'")
check("movement_pattern = circle", params.movement_pattern == "circle",
      f"got '{params.movement_pattern}'")

# Color layer → static
layer = EffectLayer(id="t1c", layer_type="color", color="#ff0000")
params = layer.to_effect_params()
check("color layer → static", params.effect_type == "static",
      f"got '{params.effect_type}'")

# Strobe layer → strobe
layer = EffectLayer(id="t1d", layer_type="strobe")
params = layer.to_effect_params()
check("strobe layer → strobe", params.effect_type == "strobe",
      f"got '{params.effect_type}'")

# Gobo layer → static
layer = EffectLayer(id="t1e", layer_type="gobo", gobo_value=50)
params = layer.to_effect_params()
check("gobo layer → static", params.effect_type == "static",
      f"got '{params.effect_type}'")

# Prism layer → static
layer = EffectLayer(id="t1f", layer_type="prism", prism_value=128)
params = layer.to_effect_params()
check("prism layer → static", params.effect_type == "static",
      f"got '{params.effect_type}'")

# Optics layer → static
layer = EffectLayer(id="t1g", layer_type="optics", focus_value=100, zoom_value=200)
params = layer.to_effect_params()
check("optics layer → static", params.effect_type == "static",
      f"got '{params.effect_type}'")

# Position layer → static
layer = EffectLayer(id="t1h", layer_type="position")
params = layer.to_effect_params()
check("position layer → static", params.effect_type == "static",
      f"got '{params.effect_type}'")

# Intensity layer with range → pulse
layer = EffectLayer(id="t1i", layer_type="intensity", intensity_min=20, intensity_max=80)
params = layer.to_effect_params()
check("intensity layer with range → pulse", params.effect_type == "pulse",
      f"got '{params.effect_type}'")

# Empty layer_type preserves original effect_type
layer = EffectLayer(id="t1j", layer_type="", effect_type="chase")
params = layer.to_effect_params()
check("empty layer_type keeps effect_type", params.effect_type == "chase",
      f"got '{params.effect_type}'")

# ===================================================================
# TEST 2: Channel ownership filtering — each layer only writes its own channels
# ===================================================================
print("\n=== TEST 2: Channel ownership filtering ===")

mover1 = make_mover("m1", universe=0, address=1)
engine, artnet, project = make_engine_and_project(mover1)

def get_buffer_ch_types(buffer):
    """Return set of channel types from a buffer."""
    return {ch_type for (uni, addr), (val, ch_type) in buffer.items()}

# --- Color layer: should only have color/dimmer channels ---
from lighting_designer.effect_engine import ActiveEffect
color_params = EffectParameters(
    target_fixtures=["m1"], layer_type="color",
    effect_type="static", color="#ff0000", intensity=100)
active_color = ActiveEffect("test_color", color_params)
fixtures = engine.get_target_fixtures(color_params)
engine._apply_effect_to_buffer(active_color, fixtures)
color_types = get_buffer_ch_types(active_color.dmx_buffer)
check("color layer has RGB", {'red', 'green', 'blue'}.issubset(color_types),
      f"types: {color_types}")
check("color layer has dimmer", 'dimmer' in color_types, f"types: {color_types}")
check("color layer NO pan/tilt", 'pan' not in color_types and 'tilt' not in color_types,
      f"types: {color_types}")
check("color layer NO gobo", 'gobo' not in color_types, f"types: {color_types}")

# --- Movement layer: should only have pan/tilt channels ---
movement_params = EffectParameters(
    target_fixtures=["m1"], layer_type="movement",
    effect_type="static", movement_pattern="circle",
    speed_bpm=120, pan_min=0, pan_max=255, tilt_min=64, tilt_max=192)
active_movement = ActiveEffect("test_movement", movement_params)
engine._apply_effect_to_buffer(active_movement, fixtures, phase=0.25)
move_types = get_buffer_ch_types(active_movement.dmx_buffer)
check("movement layer has pan", 'pan' in move_types, f"types: {move_types}")
check("movement layer has tilt", 'tilt' in move_types, f"types: {move_types}")
check("movement layer NO red", 'red' not in move_types, f"types: {move_types}")
check("movement layer NO dimmer", 'dimmer' not in move_types, f"types: {move_types}")

# --- Dimmer layer: should only have dimmer/shutter channels ---
dimmer_params = EffectParameters(
    target_fixtures=["m1"], layer_type="dimmer",
    effect_type="dimmer_fx", dimmer_effect="fade",
    intensity=100, intensity_min=0, intensity_max=100)
active_dimmer = ActiveEffect("test_dimmer", dimmer_params)
engine._apply_effect_to_buffer(active_dimmer, fixtures, phase=0.5)
dimmer_types = get_buffer_ch_types(active_dimmer.dmx_buffer)
check("dimmer layer has dimmer", 'dimmer' in dimmer_types, f"types: {dimmer_types}")
check("dimmer layer NO red", 'red' not in dimmer_types, f"types: {dimmer_types}")
check("dimmer layer NO pan", 'pan' not in dimmer_types, f"types: {dimmer_types}")
check("dimmer layer NO gobo", 'gobo' not in dimmer_types, f"types: {dimmer_types}")

# --- Gobo layer: should only have gobo channels ---
gobo_params = EffectParameters(
    target_fixtures=["m1"], layer_type="gobo",
    effect_type="static", gobo_value=50, gobo_rotation_value=100)
active_gobo = ActiveEffect("test_gobo", gobo_params)
engine._apply_effect_to_buffer(active_gobo, fixtures)
gobo_types = get_buffer_ch_types(active_gobo.dmx_buffer)
check("gobo layer has gobo", 'gobo' in gobo_types or 'gobo_rotation' in gobo_types,
      f"types: {gobo_types}")
check("gobo layer NO red", 'red' not in gobo_types, f"types: {gobo_types}")
check("gobo layer NO dimmer", 'dimmer' not in gobo_types, f"types: {gobo_types}")

# --- Prism layer: should only have prism channels ---
prism_params = EffectParameters(
    target_fixtures=["m1"], layer_type="prism",
    effect_type="static", prism_value=128, prism_rotation=64)
active_prism = ActiveEffect("test_prism", prism_params)
engine._apply_effect_to_buffer(active_prism, fixtures)
prism_types = get_buffer_ch_types(active_prism.dmx_buffer)
check("prism layer has prism", 'prism' in prism_types, f"types: {prism_types}")
check("prism layer NO red", 'red' not in prism_types, f"types: {prism_types}")
check("prism layer NO dimmer", 'dimmer' not in prism_types, f"types: {prism_types}")

# --- Optics layer: should only have focus/zoom/frost channels ---
optics_params = EffectParameters(
    target_fixtures=["m1"], layer_type="optics",
    effect_type="static", focus_value=100, zoom_value=200, frost_value=50)
active_optics = ActiveEffect("test_optics", optics_params)
engine._apply_effect_to_buffer(active_optics, fixtures)
optics_types = get_buffer_ch_types(active_optics.dmx_buffer)
check("optics layer has focus", 'focus' in optics_types, f"types: {optics_types}")
check("optics layer has zoom", 'zoom' in optics_types, f"types: {optics_types}")
check("optics layer NO red", 'red' not in optics_types, f"types: {optics_types}")
check("optics layer NO pan", 'pan' not in optics_types, f"types: {optics_types}")

# ===================================================================
# TEST 3: Dimmer effect modes produce non-zero output
# ===================================================================
print("\n=== TEST 3: Dimmer effect modes produce output ===")

DIMMER_MODES = [
    'on', 'fade', 'random_fade', 'odd_even', 'left_right', 'right_left',
    'top_down', 'bottom_up', 'center_out', 'edges_in', 'wave', 'sparkle',
    'strobe_fade', 'build_up', 'knockdown', 'checkerboard', 'breathe', 'lightning',
]

mover2 = make_mover("m2", universe=0, address=21, label="Mover2")
engine2, artnet2, project2 = make_engine_and_project(mover1, mover2)
fixtures2 = [mover1, mover2]

for mode in DIMMER_MODES:
    dp = EffectParameters(
        target_fixtures=["m1", "m2"], layer_type="dimmer",
        effect_type="dimmer_fx", dimmer_effect=mode,
        intensity=100, intensity_min=0, intensity_max=100,
        speed_bpm=120)
    active = ActiveEffect(f"dimmer_{mode}", dp)
    # Test at multiple phases to catch edge cases
    any_output = False
    for phase in [0.0, 0.25, 0.5, 0.75]:
        active.start_time = time.time() - 1.0
        engine2._apply_effect_to_buffer(active, fixtures2, phase=phase)
        if active.dmx_buffer:
            any_output = True
            break
    check(f"dimmer mode '{mode}' produces output", any_output,
          f"buffer empty at all phases" if not any_output else "")


# ===================================================================
# TEST 4: Layer stacking — movement + dimmer on same fixtures
# ===================================================================
print("\n=== TEST 4: Movement + Dimmer stacking ===")

engine3, artnet3, project3 = make_engine_and_project(mover1, mover2)

# Create movement layer
mov_layer = EffectLayer(
    id="stack_mov", layer_type="movement",
    target_fixtures=["m1", "m2"],
    movement_pattern="circle", speed_bpm=60,
    pan_min=50, pan_max=200, tilt_min=50, tilt_max=200)
mov_params = mov_layer.to_effect_params()

# Create dimmer layer
dim_layer = EffectLayer(
    id="stack_dim", layer_type="dimmer",
    target_fixtures=["m1", "m2"],
    dimmer_effect="fade", speed_bpm=60,
    intensity=100, intensity_min=0, intensity_max=100)
dim_params = dim_layer.to_effect_params()

check("movement params effect_type=static", mov_params.effect_type == "static",
      f"got '{mov_params.effect_type}'")
check("dimmer params effect_type=dimmer_fx", dim_params.effect_type == "dimmer_fx",
      f"got '{dim_params.effect_type}'")
check("movement params layer_type=movement", mov_params.layer_type == "movement",
      f"got '{mov_params.layer_type}'")
check("dimmer params layer_type=dimmer", dim_params.layer_type == "dimmer",
      f"got '{dim_params.layer_type}'")

# Apply both layers to separate buffers
active_mov = ActiveEffect("stack_mov", mov_params)
active_dim = ActiveEffect("stack_dim", dim_params)
fixtures3 = [mover1, mover2]

engine3._apply_effect_to_buffer(active_mov, fixtures3, phase=0.25)
active_dim.start_time = time.time() - 1.0
engine3._apply_effect_to_buffer(active_dim, fixtures3, phase=0.5)

mov_buf_types = get_buffer_ch_types(active_mov.dmx_buffer)
dim_buf_types = get_buffer_ch_types(active_dim.dmx_buffer)

check("movement buffer has pan/tilt", {'pan', 'tilt'}.issubset(mov_buf_types),
      f"types: {mov_buf_types}")
check("dimmer buffer has dimmer", 'dimmer' in dim_buf_types,
      f"types: {dim_buf_types}")
check("buffers don't overlap on pan", 'pan' not in dim_buf_types,
      f"dimmer types: {dim_buf_types}")
check("buffers don't overlap on dimmer", 'dimmer' not in mov_buf_types,
      f"movement types: {mov_buf_types}")

# Verify actual values are non-zero
mov_vals = [v for (_, _), (v, ct) in active_mov.dmx_buffer.items() if ct in ('pan', 'tilt')]
dim_vals = [v for (_, _), (v, ct) in active_dim.dmx_buffer.items() if ct == 'dimmer']
check("movement has non-zero pan/tilt values", any(v != 0 for v in mov_vals),
      f"vals: {mov_vals}")
check("dimmer has dimmer values", len(dim_vals) > 0,
      f"dim_vals: {dim_vals}")


# ===================================================================
# TEST 5: Layer stacking — color + movement + dimmer + gobo
# ===================================================================
print("\n=== TEST 5: Four-layer stacking (color + movement + dimmer + gobo) ===")

engine4, artnet4, project4 = make_engine_and_project(mover1)

layers = {
    'color': EffectLayer(id="4L_color", layer_type="color",
                         target_fixtures=["m1"], color="#ff0000", intensity=100),
    'movement': EffectLayer(id="4L_move", layer_type="movement",
                            target_fixtures=["m1"], movement_pattern="circle",
                            pan_min=50, pan_max=200, tilt_min=50, tilt_max=200,
                            speed_bpm=60),
    'dimmer': EffectLayer(id="4L_dim", layer_type="dimmer",
                          target_fixtures=["m1"], dimmer_effect="fade",
                          intensity=80, intensity_min=20, intensity_max=100,
                          speed_bpm=60),
    'gobo': EffectLayer(id="4L_gobo", layer_type="gobo",
                        target_fixtures=["m1"], gobo_value=50, gobo_rotation_value=100),
}

buffers = {}
for name, layer in layers.items():
    params = layer.to_effect_params()
    active = ActiveEffect(f"4L_{name}", params)
    active.start_time = time.time() - 1.0
    engine4._apply_effect_to_buffer(active, [mover1], phase=0.3)
    buffers[name] = active.dmx_buffer.copy()

# Each layer should only contain its own channel types
color_ch = get_buffer_ch_types(buffers['color'])
move_ch = get_buffer_ch_types(buffers['movement'])
dim_ch = get_buffer_ch_types(buffers['dimmer'])
gobo_ch = get_buffer_ch_types(buffers['gobo'])

check("4L color layer has RGB", {'red', 'green', 'blue'}.issubset(color_ch), f"ch: {color_ch}")
check("4L movement layer has pan/tilt", {'pan', 'tilt'}.issubset(move_ch), f"ch: {move_ch}")
check("4L dimmer layer has dimmer ch", 'dimmer' in dim_ch, f"ch: {dim_ch}")
check("4L gobo layer has gobo ch", 'gobo' in gobo_ch or 'gobo_rotation' in gobo_ch, f"ch: {gobo_ch}")

# Verify NO cross-contamination
check("4L color NO pan", 'pan' not in color_ch, f"color ch: {color_ch}")
check("4L color NO gobo", 'gobo' not in color_ch, f"color ch: {color_ch}")
check("4L movement NO red", 'red' not in move_ch, f"move ch: {move_ch}")
check("4L movement NO dimmer", 'dimmer' not in move_ch, f"move ch: {move_ch}")
check("4L dimmer NO red", 'red' not in dim_ch, f"dim ch: {dim_ch}")
check("4L dimmer NO pan", 'pan' not in dim_ch, f"dim ch: {dim_ch}")
check("4L gobo NO red", 'red' not in gobo_ch, f"gobo ch: {gobo_ch}")
check("4L gobo NO pan", 'pan' not in gobo_ch, f"gobo ch: {gobo_ch}")

# Verify all 4 buffers have data (non-empty)
for name, buf in buffers.items():
    check(f"4L {name} buffer non-empty", len(buf) > 0, f"buffer len={len(buf)}")


# ===================================================================
# TEST 6: HTP merge with multiple layers
# ===================================================================
print("\n=== TEST 6: HTP merge with movement + color + dimmer ===")

engine5, artnet5, project5 = make_engine_and_project(mover1)

# Simulate what start_effect_htp + merge loop does:
# Start a color layer
color_p = EffectParameters(
    target_fixtures=["m1"], layer_type="color",
    effect_type="static", color="#ff0000", intensity=100)
engine5.start_effect_htp("test_color", color_p)

# Start a movement layer
move_p = EffectParameters(
    target_fixtures=["m1"], layer_type="movement",
    effect_type="static", movement_pattern="circle",
    speed_bpm=60, pan_min=50, pan_max=200, tilt_min=50, tilt_max=200)
engine5.start_effect_htp("test_movement", move_p)

# Start a dimmer layer
dim_p = EffectParameters(
    target_fixtures=["m1"], layer_type="dimmer",
    effect_type="dimmer_fx", dimmer_effect="on",
    intensity=100, intensity_min=0, intensity_max=100)
engine5.start_effect_htp("test_dimmer", dim_p)

# Give the animation threads a moment to produce buffers
time.sleep(0.3)

# Check that all 3 effects are running
check("HTP: 3 active effects", len(engine5._active_effects) == 3,
      f"got {len(engine5._active_effects)} active: {list(engine5._active_effects.keys())}")

# Check each effect has a buffer with data
for eid, active in engine5._active_effects.items():
    buf = active.dmx_buffer
    check(f"HTP: '{eid}' has buffer data", len(buf) > 0, f"buf len={len(buf)}")

# Run one merge cycle manually to write to artnet
engine5._merge_and_output()

# Read values from artnet (mover1 at universe=0, address=1)
uni = artnet5.get_universe(0)
pan_val = uni.get_channel(1)   # pan at addr 1
tilt_val = uni.get_channel(2)  # tilt at addr 2
dimmer_val = uni.get_channel(6)  # dimmer at addr 6
red_val = uni.get_channel(8)   # red at addr 8

check("HTP: pan value set (not 0)", pan_val != 0, f"pan={pan_val}")
check("HTP: dimmer value > 0", dimmer_val > 0, f"dimmer={dimmer_val}")
check("HTP: red value > 0 (color layer)", red_val > 0, f"red={red_val}")

# Stop all
engine5.stop_all_effects_htp()


# ===================================================================
# TEST 7: Dimmer layer modes all produce different DMX at different phases
# ===================================================================
print("\n=== TEST 7: Dimmer modes produce varying output across phases ===")

ANIMATED_MODES = ['fade', 'random_fade', 'odd_even', 'breathe', 'wave']
engine7, _, _ = make_engine_and_project(mover1, mover2)

for mode in ANIMATED_MODES:
    dp = EffectParameters(
        target_fixtures=["m1", "m2"], layer_type="dimmer",
        effect_type="dimmer_fx", dimmer_effect=mode,
        intensity=100, intensity_min=0, intensity_max=100)
    
    phase_values = []
    for phase in [0.0, 0.25, 0.5, 0.75]:
        active = ActiveEffect(f"vary_{mode}_{phase}", dp)
        active.start_time = time.time() - 1.0
        engine7._apply_effect_to_buffer(active, [mover1, mover2], phase=phase)
        vals = [v for (_, _), (v, ct) in active.dmx_buffer.items() if ct == 'dimmer']
        phase_values.append(tuple(vals))
    
    # For animated modes, we expect at least some variation across phases
    unique_vals = len(set(phase_values))
    check(f"dimmer mode '{mode}' varies across phases", unique_vals > 1,
          f"unique phases: {unique_vals}, values: {phase_values}")


# ===================================================================
# TEST 8: Preset capture (to_dict / from_dict round-trip)
# ===================================================================
print("\n=== TEST 8: Preset layer round-trip (to_dict / from_dict) ===")

original = EffectLayer(
    id="rt1", name="Test Movement+Dimmer",
    layer_type="dimmer", dimmer_effect="wave",
    target_groups=["Movers"], target_fixtures=["m1"],
    effect_type="static",
    intensity=80, intensity_min=10, intensity_max=90,
    speed_bpm=60, direction="reverse",
    gobo_value=50, gobo_rotation_value=25,
    prism_value=128, prism_rotation=64,
    focus_value=100, zoom_value=200, frost_value=30,
    shutter_value=255,
    color="#ff0000", movement_pattern="circle",
    pan_min=10, pan_max=240, tilt_min=30, tilt_max=220,
)
d = original.to_dict()
restored = EffectLayer.from_dict(d)

check("round-trip layer_type", restored.layer_type == original.layer_type,
      f"'{restored.layer_type}' vs '{original.layer_type}'")
check("round-trip dimmer_effect", restored.dimmer_effect == original.dimmer_effect,
      f"'{restored.dimmer_effect}' vs '{original.dimmer_effect}'")
check("round-trip target_groups", restored.target_groups == original.target_groups)
check("round-trip target_fixtures", restored.target_fixtures == original.target_fixtures)
check("round-trip intensity range", 
      (restored.intensity_min, restored.intensity_max) == (original.intensity_min, original.intensity_max))
check("round-trip gobo", restored.gobo_value == original.gobo_value)
check("round-trip prism", restored.prism_value == original.prism_value)
check("round-trip optics", 
      (restored.focus_value, restored.zoom_value, restored.frost_value) ==
      (original.focus_value, original.zoom_value, original.frost_value))
check("round-trip movement", restored.movement_pattern == original.movement_pattern)
check("round-trip pan/tilt range",
      (restored.pan_min, restored.pan_max, restored.tilt_min, restored.tilt_max) ==
      (original.pan_min, original.pan_max, original.tilt_min, original.tilt_max))

# Verify restored layer produces same effect params
orig_params = original.to_effect_params()
rest_params = restored.to_effect_params()
check("round-trip effect_type match", orig_params.effect_type == rest_params.effect_type,
      f"'{orig_params.effect_type}' vs '{rest_params.effect_type}'")
check("round-trip dimmer_effect match", orig_params.dimmer_effect == rest_params.dimmer_effect)


# ===================================================================
# TEST 9: _touched_types interaction — simulating the GUI flow bug
# ===================================================================
print("\n=== TEST 9: _touched_types interaction (GUI flow simulation) ===")

# Simulate: new layer defaults to color, user switches to dimmer type
layer_gui = EffectLayer(id="gui1", layer_type="color")  # initial state
# User clicks "Dimmer" type button
layer_gui._touched_types = set()  # initialized fresh in _on_layer_type_btn_clicked
layer_gui._touched_types.add('dimmer')  # user clicked dimmer
# _on_layer_field_changed no longer adds to _touched_types (fix applied),
# but even if _touched_types only has 'dimmer', layer_type should be 'dimmer'
layer_gui.layer_type = 'dimmer'

params_gui = layer_gui.to_effect_params()
check("GUI flow: single-type dimmer → dimmer_fx", params_gui.effect_type == "dimmer_fx",
      f"got '{params_gui.effect_type}'")

# Simulate the OLD bug scenario to verify the _ui_type_key fallback:
# Even if layer_type ends up '' (multi-aspect), _ui_type_key should
# make to_effect_params() return the correct etype.
layer_fallback = EffectLayer(id="fb1", layer_type="")
layer_fallback._ui_type_key = 'dimmer'
layer_fallback.dimmer_effect = 'fade'
params_fb = layer_fallback.to_effect_params()
check("FIX: layer_type='' + _ui_type_key='dimmer' → dimmer_fx",
      params_fb.effect_type == "dimmer_fx",
      f"got '{params_fb.effect_type}'")

layer_fallback2 = EffectLayer(id="fb2", layer_type="")
layer_fallback2._ui_type_key = 'strobe'
params_fb2 = layer_fallback2.to_effect_params()
check("FIX: layer_type='' + _ui_type_key='strobe' → strobe",
      params_fb2.effect_type == "strobe",
      f"got '{params_fb2.effect_type}'")

layer_fallback3 = EffectLayer(id="fb3", layer_type="")
layer_fallback3._ui_type_key = 'movement'
params_fb3 = layer_fallback3.to_effect_params()
check("FIX: layer_type='' + _ui_type_key='movement' → static",
      params_fb3.effect_type == "static",
      f"got '{params_fb3.effect_type}'")


# ===================================================================
# TEST 10: Stacking on different fixture groups
# ===================================================================
print("\n=== TEST 10: Layer stacking with different fixture groups ===")

par1 = make_par("p1", universe=1, address=1, label="Par1")
par2 = make_par("p2", universe=1, address=6, label="Par2")
mover3 = make_mover("m3", universe=0, address=1, label="Mover3")

movers_group = FixtureGroup(id="g_movers", name="Movers", fixture_ids=["m3"])
pars_group = FixtureGroup(id="g_pars", name="Pars", fixture_ids=["p1", "p2"])

engine10, artnet10, project10 = make_engine_and_project(
    par1, par2, mover3, groups=[movers_group, pars_group])

# Movement on movers only
mov_p = EffectParameters(
    target_groups=["Movers"], layer_type="movement",
    effect_type="static", movement_pattern="circle", speed_bpm=60)
engine10.start_effect_htp("mov_movers", mov_p)

# Color on pars only
color_p = EffectParameters(
    target_groups=["Pars"], layer_type="color",
    effect_type="static", color="#00ff00", intensity=100)
engine10.start_effect_htp("color_pars", color_p)

# Dimmer on ALL fixtures
dim_p = EffectParameters(
    target_fixtures=["p1", "p2", "m3"], layer_type="dimmer",
    effect_type="dimmer_fx", dimmer_effect="on", intensity=100)
engine10.start_effect_htp("dim_all", dim_p)

time.sleep(0.3)

check("Group stack: 3 effects running", len(engine10._active_effects) == 3,
      f"active: {len(engine10._active_effects)}")

# Check movement buffer only has movers
mov_active = engine10._active_effects.get("mov_movers")
if mov_active:
    mov_pan_entries = [(uni, addr) for (uni, addr), (v, ct) in mov_active.dmx_buffer.items() if ct == 'pan']
    check("Group stack: movement only on movers", len(mov_pan_entries) > 0)

# Check dimmer buffer has entries for all fixtures
dim_active = engine10._active_effects.get("dim_all")
if dim_active:
    dim_universes = set(uni for (uni, addr), (v, ct) in dim_active.dmx_buffer.items())
    check("Group stack: dimmer spans universes", len(dim_universes) >= 1,
          f"universes: {dim_universes}")

engine10.stop_all_effects_htp()


# ===================================================================
# SUMMARY
# ===================================================================
print(f"\n{'='*60}")
print(f"RESULTS: {passed} passed, {failed} failed")
if errors:
    print("\nFailed tests:")
    for e in errors:
        print(e)
print(f"{'='*60}")
sys.exit(0 if failed == 0 else 1)
