"""
Verify that presets with STACKED LAYERS save and reload correctly.

Covers the full persistence path a preset takes to disk and back:

    EffectLayer (GUI model)
       -> EffectLayer.to_dict()                (layer serialization)
       -> EffectPreset.layers = [dicts]        (save into preset)
       -> EffectPreset.to_dict()               (project file write)
       -> json.dumps / json.loads              (actual disk round-trip)
       -> EffectPreset.from_dict()             (project file read)
       -> EffectLayer.from_dict(ld)            (rebuild GUI layers)

Run:  python test_preset_layer_roundtrip.py
"""
import sys, os, json, uuid
sys.path.insert(0, os.path.dirname(__file__))

from lighting_designer.models import EffectLayer, EffectPreset

_passed = 0
_failed = 0
_failures = []


def check(name, cond, detail=""):
    global _passed, _failed
    if cond:
        _passed += 1
        print(f"  [PASS] {name}")
    else:
        _failed += 1
        _failures.append(f"{name}  ({detail})")
        print(f"  [FAIL] {name}  ({detail})")


def make_layers():
    """Build a representative multi-aspect layer stack."""
    layers = []

    # 1) Color layer targeting a group
    color = EffectLayer(id=str(uuid.uuid4()), name="Wash Blue",
                        layer_type="color", target_groups=["Pars"],
                        color="#1133ff", effect_type="static", intensity=90)

    # 2) Movement layer targeting specific fixtures
    move = EffectLayer(id=str(uuid.uuid4()), name="Circle Movers",
                       layer_type="movement", target_groups=[],
                       target_fixtures=["m1", "m2"],
                       movement_pattern="circle", speed_bpm=45,
                       pan_min=20, pan_max=210, tilt_min=40, tilt_max=180)

    # 3) Dimmer layer with an animated mode
    dim = EffectLayer(id=str(uuid.uuid4()), name="Wave Dimmer",
                      layer_type="dimmer", target_groups=["all"],
                      dimmer_effect="wave", speed_bpm=80,
                      intensity_min=10, intensity_max=100)

    # 4) Gobo layer
    gobo = EffectLayer(id=str(uuid.uuid4()), name="Gobo Spin",
                       layer_type="gobo", target_groups=["Movers"],
                       gobo_value=37, gobo_rotation_value=120,
                       gobo2_value=8, gobo2_rotation_value=200)

    # 5) MULTI-ASPECT layer (Color + Strobe) — layer_type='' so the channel
    #    filter passes all touched channels; engine routing comes from
    #    _ui_type_key.  These two attrs are NOT dataclass fields, so this is
    #    the critical case for the round-trip.
    multi = EffectLayer(id=str(uuid.uuid4()), name="Color+Strobe",
                        layer_type="", target_groups=["Pars"],
                        color="#ff0066", effect_type="strobe", speed_bpm=300)
    multi._ui_type_key = "strobe"
    multi._touched_types = {"color", "strobe"}

    # 6) Disabled layer — must still persist
    off = EffectLayer(id=str(uuid.uuid4()), name="Disabled Optics",
                      layer_type="optics", enabled=False,
                      focus_value=128, zoom_value=64, frost_value=30)

    layers.extend([color, move, dim, gobo, multi, off])
    return layers


# ---------------------------------------------------------------------------
print("=== TEST 1: Layer count survives full disk round-trip ===")
src_layers = make_layers()
preset = EffectPreset(id=str(uuid.uuid4()), name="Stacked Look",
                      effect_type="static")
preset.layers = [l.to_dict() for l in src_layers]

# Full project-file round trip through JSON
disk_json = json.dumps(preset.to_dict())
reloaded = EffectPreset.from_dict(json.loads(disk_json))

check("preset has layers after reload", bool(reloaded.layers),
      "layers empty")
check("layer count preserved",
      len(reloaded.layers) == len(src_layers),
      f"{len(reloaded.layers)} != {len(src_layers)}")

rebuilt = [EffectLayer.from_dict(ld) for ld in reloaded.layers]
check("all layers rebuildable", len(rebuilt) == len(src_layers),
      f"{len(rebuilt)} rebuilt")


# ---------------------------------------------------------------------------
print("\n=== TEST 2: Per-layer field fidelity ===")
by_name = {l.name: l for l in rebuilt}

c = by_name.get("Wash Blue")
check("color layer type", c and c.layer_type == "color")
check("color layer color", c and c.color == "#1133ff", c.color if c else "missing")
check("color layer group", c and c.target_groups == ["Pars"])
check("color layer intensity", c and c.intensity == 90)

m = by_name.get("Circle Movers")
check("movement layer type", m and m.layer_type == "movement")
check("movement pattern", m and m.movement_pattern == "circle")
check("movement target fixtures", m and m.target_fixtures == ["m1", "m2"])
check("movement pan range", m and m.pan_min == 20 and m.pan_max == 210)
check("movement tilt range", m and m.tilt_min == 40 and m.tilt_max == 180)
check("movement speed", m and m.speed_bpm == 45)

d = by_name.get("Wave Dimmer")
check("dimmer layer type", d and d.layer_type == "dimmer")
check("dimmer effect mode", d and d.dimmer_effect == "wave", d.dimmer_effect if d else "missing")
check("dimmer intensity range", d and d.intensity_min == 10 and d.intensity_max == 100)

g = by_name.get("Gobo Spin")
check("gobo value", g and g.gobo_value == 37)
check("gobo rotation", g and g.gobo_rotation_value == 120)
check("gobo2 value", g and g.gobo2_value == 8)
check("gobo2 rotation", g and g.gobo2_rotation_value == 200)

o = by_name.get("Disabled Optics")
check("disabled layer enabled=False", o and o.enabled is False,
      str(o.enabled) if o else "missing")
check("optics focus", o and o.focus_value == 128)
check("optics zoom", o and o.zoom_value == 64)
check("optics frost", o and o.frost_value == 30)


# ---------------------------------------------------------------------------
print("\n=== TEST 3: Multi-aspect layer routing survives reload ===")
mx = by_name.get("Color+Strobe")
check("multi layer_type stays ''", mx and mx.layer_type == "",
      repr(mx.layer_type) if mx else "missing")
check("multi _ui_type_key restored",
      mx and getattr(mx, "_ui_type_key", None) == "strobe",
      getattr(mx, "_ui_type_key", None) if mx else "missing")
check("multi _touched_types restored",
      mx and getattr(mx, "_touched_types", set()) == {"color", "strobe"},
      str(getattr(mx, "_touched_types", None)) if mx else "missing")
# The critical behavioural assertion: a reloaded multi-aspect strobe layer
# must still route to the strobe engine path, not a plain static color.
if mx:
    params = mx.to_effect_params()
    check("multi reloads as strobe effect_type",
          params.effect_type == "strobe", params.effect_type)


# ---------------------------------------------------------------------------
print("\n=== TEST 4: IDs are unique and preserved (no overwrite on playback) ===")
src_ids = [l.id for l in src_layers]
rebuilt_ids = [l.id for l in rebuilt]
check("ids preserved exactly", src_ids == rebuilt_ids,
      "id order/value mismatch")
check("ids unique", len(set(rebuilt_ids)) == len(rebuilt_ids),
      f"{len(set(rebuilt_ids))} unique of {len(rebuilt_ids)}")


# ---------------------------------------------------------------------------
print("\n=== TEST 5: Empty / no-layer preset round-trips cleanly ===")
plain = EffectPreset(id=str(uuid.uuid4()), name="Plain", effect_type="pulse")
plain_reloaded = EffectPreset.from_dict(json.loads(json.dumps(plain.to_dict())))
check("plain preset layers == []", plain_reloaded.layers == [],
      str(plain_reloaded.layers))


# ---------------------------------------------------------------------------
print("\n" + "=" * 60)
print(f"RESULTS: {_passed} passed, {_failed} failed")
if _failures:
    print("\nFailed:")
    for f in _failures:
        print("  [FAIL] " + f)
print("=" * 60)
sys.exit(1 if _failed else 0)
