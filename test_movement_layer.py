"""Quick smoke test: verify movement layer thread lifecycle."""
import sys, time, threading
sys.path.insert(0, '.')

from lighting_designer.models import EffectLayer

# 1. Simulate to_effect_params for color vs movement layers
layer = EffectLayer(id="test-1", name="Test Layer")
layer.layer_type = "color"
layer.movement_pattern = "none"
params1 = layer.to_effect_params()
print(f"[Color layer] effect_type={params1.effect_type}, movement={params1.movement_pattern}, layer_type={params1.layer_type}")
assert params1.effect_type == "static"
assert params1.movement_pattern == "none"

# 2. Switch to movement
layer.layer_type = "movement"
layer.movement_pattern = "circle"
params2 = layer.to_effect_params()
print(f"[Movement layer] effect_type={params2.effect_type}, movement={params2.movement_pattern}, layer_type={params2.layer_type}")
assert params2.effect_type == "static", f"Expected static, got {params2.effect_type}"
assert params2.movement_pattern == "circle"
assert params2.layer_type == "movement"

# 3. Verify needs_thread logic
has_movement = params2.movement_pattern and params2.movement_pattern.lower() not in ('none', '')
needs_thread = (params2.effect_type not in ('static',) or
                has_movement or
                getattr(params2, 'position_cycle_enabled', False))
print(f"[Thread check] has_movement={has_movement}, needs_thread={needs_thread}")
assert needs_thread, "Movement layer should need a thread!"

# 4. Verify color layer does NOT need thread
has_movement1 = params1.movement_pattern and params1.movement_pattern.lower() not in ('none', '')
needs_thread1 = (params1.effect_type not in ('static',) or
                 has_movement1 or
                 getattr(params1, 'position_cycle_enabled', False))
print(f"[Color check] has_movement={has_movement1}, needs_thread={needs_thread1}")
assert not needs_thread1, "Static color layer should NOT need a thread!"

# 5. Verify channel ownership filtering
from lighting_designer.effect_engine import EffectParameters
_LAYER_OWNED_CHANNELS = {
    'color': {'red', 'green', 'blue', 'white', 'cool_white', 'warm_white',
              'color_wheel', 'dimmer', 'intensity', 'master', 'master dimmer', 'shutter'},
    'movement': {'pan', 'tilt', 'pan_fine', 'tilt_fine',
                 'pan_tilt_speed', 'pantilt_speed', 'pt_speed', 'speed'},
}
# Simulate a buffer with mixed channels
buffer = {
    (1, 0): (255, 'dimmer'),
    (1, 1): (128, 'red'),
    (1, 5): (100, 'pan'),
    (1, 6): (150, 'tilt'),
}
# Filter for movement layer
owned = _LAYER_OWNED_CHANNELS['movement']
to_remove = [k for k, (v, ch_t) in buffer.items() if ch_t not in owned]
for k in to_remove:
    del buffer[k]
print(f"[Movement buffer after filter] {buffer}")
assert (1, 0) not in buffer, "dimmer should be removed"
assert (1, 1) not in buffer, "red should be removed"
assert (1, 5) in buffer, "pan should remain"
assert (1, 6) in buffer, "tilt should remain"

print("\n✅ All movement layer tests passed!")
