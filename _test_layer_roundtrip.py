"""Round-trip test: layer with color+dimmer effect survives to_dict/from_dict."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from lighting_designer.models import EffectLayer

# Simulate what GUI does for a multi-aspect layer: user clicked Color + Dimmer
layer = EffectLayer(id="L1", name="Color+Dim", layer_type="")
layer.color = "#ffffff"
layer.dimmer_effect = "pulse"  # not the default 'on'
layer.speed_bpm = 120
# GUI sets these transient attrs when the user touches multiple type buttons
layer._ui_type_key = "dimmer"
layer._touched_types = {"color", "dimmer"}

# Verify pre-save routing
p_before = layer.to_effect_params()
print(f"BEFORE save: effect_type={p_before.effect_type!r} (expect 'dimmer_fx')")
assert p_before.effect_type == "dimmer_fx", "Pre-save routing should be dimmer_fx"

# Round-trip
d = layer.to_dict()
print(f"DICT keys include _ui_type_key={'_ui_type_key' in d}, _touched_types={'_touched_types' in d}")
print(f"  _ui_type_key={d.get('_ui_type_key')!r}  _touched_types={d.get('_touched_types')!r}")
assert d.get('_ui_type_key') == 'dimmer'
assert set(d.get('_touched_types') or []) == {'color', 'dimmer'}
assert d.get('dimmer_effect') == 'pulse'

restored = EffectLayer.from_dict(d)
print(f"RESTORED: _ui_type_key={getattr(restored,'_ui_type_key',None)!r} "
      f"_touched_types={getattr(restored,'_touched_types',None)!r} "
      f"dimmer_effect={restored.dimmer_effect!r}")
assert getattr(restored, '_ui_type_key', None) == 'dimmer'
assert getattr(restored, '_touched_types', None) == {'color', 'dimmer'}
assert restored.dimmer_effect == 'pulse'

p_after = restored.to_effect_params()
print(f"AFTER reload: effect_type={p_after.effect_type!r} (expect 'dimmer_fx')")
assert p_after.effect_type == "dimmer_fx", \
    f"REGRESSION: reloaded layer routes to {p_after.effect_type!r} instead of 'dimmer_fx'"

print("\nPASS: layer with color+dimmer round-trips correctly")
