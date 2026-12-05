#!/usr/bin/env python3
"""
Diagnose: Why movement patterns don't apply
"""

print("="*70)
print("MOVEMENT PATTERN APPLICATION DIAGNOSTIC")
print("="*70)

print("\nStep-by-step trace of what should happen:")
print("-"*70)

print("""
1. User clicks "Sweep" button
   → _on_mover_movement_toggled('sweep_sync', True)
   → Sets self._active_mover_movement = 'sweep_sync'
   → Calls _start_mover_movement('sweep_sync')

2. _start_mover_movement() creates effect:
   → effect.effect_type = current_effect.effect_type (e.g., 'static' from quick effect)
   → effect.movement_pattern = 'sweep'
   → effect.pan_min, pan_max, tilt_min, tilt_max set
   → effect_engine.start_effect(effect)

3. Effect engine effect loop (line ~1015):
   → has_movement = (effect.movement_pattern and 
                     effect.movement_pattern.lower() not in ('none', '') and 
                     not position_cycling_active)
   
   SHOULD BE: has_movement = True  (because movement_pattern = 'sweep')

4. Effect type handling (line ~1090-1140):
   → if effect.effect_type == 'movement':
        └─ Call _apply_movement()  ✓ MOVEMENT APPLIED
   
   → else (if effect_type is 'static' or 'pulse', etc.):
        └─ Apply the color/intensity effect first
        └─ Then if has_movement and movers and effect_type != 'movement':
           └─ Call _apply_movement_pan_tilt_only()  ✓ MOVEMENT APPLIED

5. Movement should be sent to fixtures via Art-Net
   → pan/tilt DMX values set
   → Fixtures receive commands and move
""")

print("\n" + "="*70)
print("POTENTIAL ISSUES")
print("="*70)

issues = [
    ("1. movement_pattern not being set", "Check _start_mover_movement() is setting pattern correctly"),
    ("2. has_movement evaluating to False", "Check movement_pattern value and condition at line 1073"),
    ("3. movers list is empty", "Check _fixture_has_pan_tilt() method - fixtures don't have pan/tilt?"),
    ("4. effect_type != 'movement' check failing", "If effect_type is something unexpected"),
    ("5. _apply_movement_pan_tilt_only() not setting DMX", "Check DMX channel calculation"),
    ("6. Art-Net not sending commands", "Check artnet.set_channel() is working"),
    ("7. Fixtures don't support pan/tilt", "Physical fixture limitation"),
]

for i, (issue, check) in enumerate(issues, 1):
    print(f"{i}. {issue}")
    print(f"   → {check}\n")

print("="*70)
print("NEXT STEPS")
print("="*70)

print("""
To diagnose which issue it is, we need to:

1. Add debug logging to _start_mover_movement()
   - Log the effect_type being set
   - Log the movement_pattern being set
   
2. Add debug logging to effect loop
   - Log has_movement value
   - Log number of movers
   - Log which branch is taken (movement vs overlay)
   
3. Add debug logging to _apply_movement_pan_tilt_only()
   - Log each fixture's pan/tilt values being calculated
   - Log each DMX set_channel call
   
4. Check if fixtures are being detected with pan/tilt
   - Call _fixture_has_pan_tilt() on each fixture
   - Check fixture.profile.get_mode() returns correctly

The most likely issue: movers list is empty (fixtures not detected as having pan/tilt)
""")

print("\n" + "="*70)
