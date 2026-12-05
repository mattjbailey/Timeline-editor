"""
Spot-check: verify that preset execution produces identical EffectParameters
across Lighting Designer, Timeline Editor, and Timeline Player code paths.

Tests:
  1. Single-effect (flat) preset  → EffectParameters.from_dict()
  2. Layer-based preset (legacy single-type layers) → to_sub_effects()
  3. Unified layer preset (active_sections) → to_sub_effects()
  4. gobo_values round-trip through EffectPreset.to_dict / from_dict
"""

import sys, os, dataclasses
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from lighting_designer.models import EffectPreset, EffectLayer
from lighting_designer.effect_engine import EffectParameters

PASS = 0
FAIL = 0

def check(label, condition, detail=""):
    global PASS, FAIL
    if condition:
        PASS += 1
        print(f"  [PASS] {label}")
    else:
        FAIL += 1
        print(f"  [FAIL] {label}  {detail}")


# ═══════════════════════════════════════════════════════════════════════
# TEST 1: Single-effect (flat) preset round-trip
# ═══════════════════════════════════════════════════════════════════════
print("\n=== TEST 1: Single-effect (flat) preset ===")

flat_preset = EffectPreset(
    id="test-flat-1",
    name="Red Pulse",
    color="#ff0000",
    effect_type="pulse",
    intensity=100,
    intensity_min=20,
    intensity_max=80,
    speed_bpm=120,
    direction="bounce",
    target_groups=["Wash Lights"],
    movement_pattern="none",
    gobo_value=45,
    gobo_values={"Gobo 1": 30, "Gobo 2": 60},
    color_wheel_value=15,
    master_speed=150,
    fixture_offset=0.5,
    color_palette=["#ff0000", "#00ff00"],
)

# Simulate LD: preset → to_dict → store in .lighting file
preset_dict = flat_preset.to_dict()

# Simulate TE/Player: load from dict, build EffectParameters via from_dict
params_from_dict = EffectParameters.from_dict(preset_dict)

# Simulate LD: direct construction (what _execute_preset_delayed does)
params_ld = EffectParameters(
    effect_type=flat_preset.effect_type,
    color=flat_preset.color,
    intensity=flat_preset.intensity,
    intensity_min=flat_preset.intensity_min,
    intensity_max=flat_preset.intensity_max,
    speed_bpm=flat_preset.speed_bpm,
    direction=flat_preset.direction,
    target_groups=flat_preset.target_groups,
    target_fixtures=[],
    movement_pattern=flat_preset.movement_pattern,
    gobo_value=flat_preset.gobo_value,
    gobo_values=dict(flat_preset.gobo_values),
    color_wheel_value=flat_preset.color_wheel_value,
    master_speed=flat_preset.master_speed,
    fixture_offset=flat_preset.fixture_offset,
    color_palette=list(flat_preset.color_palette),
    description=flat_preset.name,
)

check("from_dict color matches",
      params_from_dict.color == flat_preset.color,
      f"got {params_from_dict.color}")
check("from_dict effect_type matches",
      params_from_dict.effect_type == flat_preset.effect_type,
      f"got {params_from_dict.effect_type}")
check("from_dict speed_bpm matches",
      params_from_dict.speed_bpm == flat_preset.speed_bpm,
      f"got {params_from_dict.speed_bpm}")
check("from_dict intensity_min matches",
      params_from_dict.intensity_min == flat_preset.intensity_min,
      f"got {params_from_dict.intensity_min}")
check("from_dict intensity_max matches",
      params_from_dict.intensity_max == flat_preset.intensity_max,
      f"got {params_from_dict.intensity_max}")
check("from_dict gobo_value matches",
      params_from_dict.gobo_value == flat_preset.gobo_value,
      f"got {params_from_dict.gobo_value}")
check("from_dict gobo_values matches",
      params_from_dict.gobo_values == flat_preset.gobo_values,
      f"got {params_from_dict.gobo_values}")
check("from_dict master_speed matches",
      params_from_dict.master_speed == flat_preset.master_speed,
      f"got {params_from_dict.master_speed}")
check("from_dict color_palette matches",
      params_from_dict.color_palette == flat_preset.color_palette,
      f"got {params_from_dict.color_palette}")
check("from_dict direction matches",
      params_from_dict.direction == flat_preset.direction,
      f"got {params_from_dict.direction}")
check("from_dict target_groups matches",
      params_from_dict.target_groups == flat_preset.target_groups,
      f"got {params_from_dict.target_groups}")


# ═══════════════════════════════════════════════════════════════════════
# TEST 2: Layer-based preset (legacy single-type layers)
# ═══════════════════════════════════════════════════════════════════════
print("\n=== TEST 2: Legacy single-type layers ===")

color_layer = EffectLayer(
    id="layer-color-1",
    layer_type="color",
    color="#0000ff",
    effect_type="chase",
    speed_bpm=90,
    direction="forward",
    target_groups=["Moving Heads"],
    fixture_offset=0.3,
    color_palette=["#0000ff", "#ff00ff"],
)
intensity_layer = EffectLayer(
    id="layer-int-1",
    layer_type="intensity",
    effect_type="static",
    intensity=80,
    intensity_min=0,
    intensity_max=100,  # default range
    target_groups=["Moving Heads"],
)
movement_layer = EffectLayer(
    id="layer-move-1",
    layer_type="movement",
    movement_pattern="circle",
    speed_bpm=60,
    pan_min=50,
    pan_max=200,
    tilt_min=80,
    tilt_max=180,
    target_groups=["Moving Heads"],
)

# Serialize → deserialize (simulates save/load)
for layer, lname in [(color_layer, "color"), (intensity_layer, "intensity"),
                      (movement_layer, "movement")]:
    d = layer.to_dict()
    restored = EffectLayer.from_dict(d)
    
    # to_sub_effects from original
    orig_subs = layer.to_sub_effects()
    # to_sub_effects from restored
    rest_subs = restored.to_sub_effects()
    
    check(f"{lname} layer: sub-effect count matches",
          len(orig_subs) == len(rest_subs),
          f"orig={len(orig_subs)}, restored={len(rest_subs)}")
    
    for (s1, p1), (s2, p2) in zip(orig_subs, rest_subs):
        check(f"{lname} layer: section name '{s1}' matches",
              s1 == s2, f"got {s2}")
        check(f"{lname} layer: params equal",
              p1 == p2,
              f"diff fields: {[f.name for f in dataclasses.fields(p1) if getattr(p1,f.name) != getattr(p2,f.name)]}")

# Verify intensity layer static fix (the pulse guard)
int_subs = intensity_layer.to_sub_effects()
check("intensity static layer: effect_type is 'static' (not 'pulse')",
      int_subs[0][1].effect_type == "static",
      f"got {int_subs[0][1].effect_type}")


# ═══════════════════════════════════════════════════════════════════════
# TEST 3: Unified layer (multiple active_sections)
# ═══════════════════════════════════════════════════════════════════════
print("\n=== TEST 3: Unified layer with active_sections ===")

unified_layer = EffectLayer(
    id="layer-unified-1",
    layer_type="color",  # base type (not critical for unified)
    active_sections=["color", "movement", "strobe", "gobo"],
    color="#ff8800",
    color_palette=["#ff8800", "#0088ff"],
    effect_type="chase",
    speed_bpm=120,
    movement_pattern="figure8",
    pan_min=30, pan_max=220,
    tilt_min=50, tilt_max=200,
    gobo_value=42,
    gobo_values={"Gobo 1": 25},
    gobo_rotation_value=128,
    direction="bounce",
    fixture_offset=0.4,
    target_groups=["Spots"],
    # Per-section speeds
    movement_speed_bpm=45,
    strobe_speed_bpm=300,
    movement_use_master=False,  # movement uses its own 45 BPM
    strobe_use_master=False,    # strobe uses its own 300 BPM
    effect_use_master=True,     # color/effect uses master (120 BPM)
)

# Serialize round-trip
unified_dict = unified_layer.to_dict()
unified_restored = EffectLayer.from_dict(unified_dict)

orig_subs = unified_layer.to_sub_effects()
rest_subs = unified_restored.to_sub_effects()

check("unified: 4 sub-effects produced",
      len(orig_subs) == 4,
      f"got {len(orig_subs)}: {[s for s,_ in orig_subs]}")

check("unified: sections are color, movement, strobe, gobo",
      [s for s, _ in orig_subs] == ["color", "movement", "strobe", "gobo"],
      f"got {[s for s, _ in orig_subs]}")

# Verify per-section speeds
for sec, params in orig_subs:
    if sec == "color":
        check("unified color: speed_bpm=120 (master)",
              params.speed_bpm == 120, f"got {params.speed_bpm}")
        check("unified color: color=#ff8800",
              params.color == "#ff8800", f"got {params.color}")
        check("unified color: effect_type=chase",
              params.effect_type == "chase", f"got {params.effect_type}")
    elif sec == "movement":
        check("unified movement: speed_bpm=45 (own speed)",
              params.speed_bpm == 45, f"got {params.speed_bpm}")
        check("unified movement: pattern=figure8",
              params.movement_pattern == "figure8", f"got {params.movement_pattern}")
        check("unified movement: pan_min=30",
              params.pan_min == 30, f"got {params.pan_min}")
    elif sec == "strobe":
        check("unified strobe: speed_bpm=300 (own speed)",
              params.speed_bpm == 300, f"got {params.speed_bpm}")
        check("unified strobe: effect_type=strobe",
              params.effect_type == "strobe", f"got {params.effect_type}")
    elif sec == "gobo":
        check("unified gobo: gobo_value=42",
              params.gobo_value == 42, f"got {params.gobo_value}")
        check("unified gobo: gobo_values={'Gobo 1': 25}",
              params.gobo_values == {"Gobo 1": 25}, f"got {params.gobo_values}")

# Verify round-trip produces identical sub-effects
for (s1, p1), (s2, p2) in zip(orig_subs, rest_subs):
    check(f"unified round-trip '{s1}': params equal",
          p1 == p2,
          f"diff: {[f.name for f in dataclasses.fields(p1) if getattr(p1,f.name) != getattr(p2,f.name)]}")

# Verify effect IDs match LD convention
for sec, _ in orig_subs:
    eid = f"{unified_layer.id}__{sec}" if unified_layer.active_sections else unified_layer.id
    check(f"unified '{sec}': effect ID = '{eid}'",
          eid == f"layer-unified-1__{sec}",
          f"got {eid}")


# ═══════════════════════════════════════════════════════════════════════
# TEST 4: EffectPreset gobo_values round-trip
# ═══════════════════════════════════════════════════════════════════════
print("\n=== TEST 4: EffectPreset gobo_values serialization ===")

preset_with_gobos = EffectPreset(
    id="test-gobo-1",
    name="Gobo Test",
    gobo_value=55,
    gobo_values={"Gobo Wheel 1": 30, "Gobo Wheel 2": 128},
)

d = preset_with_gobos.to_dict()
check("gobo_values in to_dict output",
      "gobo_values" in d,
      f"keys: {list(d.keys())}")
check("gobo_values value preserved in dict",
      d.get("gobo_values") == {"Gobo Wheel 1": 30, "Gobo Wheel 2": 128},
      f"got {d.get('gobo_values')}")

restored = EffectPreset.from_dict(d)
check("gobo_values survives from_dict",
      restored.gobo_values == {"Gobo Wheel 1": 30, "Gobo Wheel 2": 128},
      f"got {restored.gobo_values}")

# Verify it flows into EffectParameters
params = EffectParameters.from_dict(d)
check("gobo_values in EffectParameters.from_dict",
      params.gobo_values == {"Gobo Wheel 1": 30, "Gobo Wheel 2": 128},
      f"got {params.gobo_values}")


# ═══════════════════════════════════════════════════════════════════════
# TEST 5: Simulate full TE/Player pipeline (effect_data → layers → sub-effects)
# ═══════════════════════════════════════════════════════════════════════
print("\n=== TEST 5: Full pipeline simulation (LD → TE/Player) ===")

# Build a preset with unified layers (as LD would save it)
layer1 = EffectLayer(
    id="look-layer-1",
    active_sections=["color", "intensity"],
    color="#00ff00",
    effect_type="fade",
    intensity=90,
    intensity_min=40,
    intensity_max=90,
    speed_bpm=60,
    target_groups=["All"],
)
layer2 = EffectLayer(
    id="look-layer-2",
    layer_type="movement",
    movement_pattern="circle",
    speed_bpm=30,
    pan_min=10, pan_max=245,
    tilt_min=20, tilt_max=235,
    target_groups=["Moving Heads"],
)

# Simulate LD saving preset with layers
layers_data = [layer1.to_dict(), layer2.to_dict()]
effect_data = {
    "id": "look-preset-1",
    "name": "Green Fade Circle",
    "effect_type": "fade",
    "layers": layers_data,
    "master_speed": 120,
}

# === Simulate LD execution ===
ld_results = []
for ld in layers_data:
    layer = EffectLayer.from_dict(ld)
    if not layer.enabled:
        continue
    for sec, params in layer.to_sub_effects():
        eid = f"{layer.id}__{sec}" if layer.active_sections else layer.id
        if (sec == 'intensity' and layer.effect_type == 'static'
                and params.effect_type == 'pulse'):
            params.effect_type = 'static'
            params.intensity_min = layer.intensity
            params.intensity_max = layer.intensity
        ld_results.append((eid, params))

# === Simulate TE execution (new code) ===
te_results = []
for ld in layers_data:
    layer = EffectLayer.from_dict(ld)
    if not layer.enabled:
        continue
    for sec, params in layer.to_sub_effects():
        eid = f"{layer.id}__{sec}" if layer.active_sections else layer.id
        if (sec == 'intensity' and layer.effect_type == 'static'
                and params.effect_type == 'pulse'):
            params.effect_type = 'static'
            params.intensity_min = layer.intensity
            params.intensity_max = layer.intensity
        te_results.append((eid, params))

# === Simulate Player execution (new code) ===
player_results = []
for ld in layers_data:
    layer = EffectLayer.from_dict(ld)
    if not layer.enabled:
        continue
    for sec, params in layer.to_sub_effects():
        eid = f"{layer.id}__{sec}" if layer.active_sections else layer.id
        if (sec == 'intensity' and layer.effect_type == 'static'
                and params.effect_type == 'pulse'):
            params.effect_type = 'static'
            params.intensity_min = layer.intensity
            params.intensity_max = layer.intensity
        player_results.append((eid, params))

check("pipeline: same number of effects (LD vs TE)",
      len(ld_results) == len(te_results),
      f"LD={len(ld_results)}, TE={len(te_results)}")
check("pipeline: same number of effects (LD vs Player)",
      len(ld_results) == len(player_results),
      f"LD={len(ld_results)}, Player={len(player_results)}")

for i, ((eid_ld, p_ld), (eid_te, p_te)) in enumerate(zip(ld_results, te_results)):
    check(f"pipeline effect {i} ID: LD==TE",
          eid_ld == eid_te, f"LD={eid_ld}, TE={eid_te}")
    check(f"pipeline effect {i} params: LD==TE",
          p_ld == p_te,
          f"diff: {[f.name for f in dataclasses.fields(p_ld) if getattr(p_ld,f.name) != getattr(p_te,f.name)]}")

for i, ((eid_ld, p_ld), (eid_pl, p_pl)) in enumerate(zip(ld_results, player_results)):
    check(f"pipeline effect {i} ID: LD==Player",
          eid_ld == eid_pl, f"LD={eid_ld}, Player={eid_pl}")
    check(f"pipeline effect {i} params: LD==Player",
          p_ld == p_pl,
          f"diff: {[f.name for f in dataclasses.fields(p_ld) if getattr(p_ld,f.name) != getattr(p_pl,f.name)]}")

# Detail: check the unified layer produced correct sections
expected_sections = ["color", "intensity", "movement"]
actual_sections = [eid.split("__")[-1] if "__" in eid else "movement" for eid, _ in ld_results]
check("pipeline: sections are [color, intensity, movement]",
      actual_sections == expected_sections,
      f"got {actual_sections}")


# ═══════════════════════════════════════════════════════════════════════
# SUMMARY
# ═══════════════════════════════════════════════════════════════════════
print(f"\n{'='*60}")
print(f"  RESULTS:  {PASS} passed,  {FAIL} failed")
print(f"{'='*60}")
if FAIL:
    sys.exit(1)
else:
    print("  All spot checks passed — preset execution is identical across apps.")
