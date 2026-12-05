#!/usr/bin/env python3
"""
Test the exact user workflow:
1. Start GUI
2. Enable patterns (position cycling)
3. Click movement pattern button

Trace what happens in the effect engine
"""

import sys
sys.path.insert(0, 'c:\\app')

print("="*70)
print("SIMULATING USER WORKFLOW")
print("="*70)

print("\nStep 1: User enables patterns checkbox")
print("  → GUI sets: position_cycle_enabled = True")
print("  → BUT movement_pattern is still 'none'")
print("  → update_effect() sees: old_cycling=False, new_cycling=True")
print("  → Triggers: self.start_effect() with position_cycle_enabled=True, movement=none")

effect_type = "static"
movement_pattern = None or ""
position_cycling = True
print(f"\nIn effect_engine.start_effect():")
print(f"  effect_type={effect_type}")
print(f"  movement_pattern={movement_pattern}")
print(f"  position_cycling={position_cycling}")

has_movement_pattern = movement_pattern and movement_pattern.lower() not in ('none', '')
print(f"  has_movement_pattern = {has_movement_pattern}")

# Check which branch
if effect_type == 'static' and not position_cycling and not has_movement_pattern:
    print(f"  ✓ Branch: apply once, no thread")
elif effect_type == 'static' and has_movement_pattern and position_cycling:
    print(f"  ✗ Branch: BOTH movement AND cycling")
elif effect_type == 'static' and has_movement_pattern:
    print(f"  ✗ Branch: movement only")
elif effect_type == 'static' and position_cycling:
    print(f"  ✓ Branch: position cycling only (STARTS THREAD)")

print("\nStep 2: User clicks movement pattern button (e.g., 'Circle')")
print("  → GUI sets: movement_pattern = 'circle'")
print("  → Calls: _update_live_effect()")
print("  → Which calls: effect_engine.update_effect()")

movement_pattern = "circle"
position_cycling = True  # Still True from before!
print(f"\nIn effect_engine.update_effect():")
print(f"  effect_type={effect_type}")
print(f"  movement_pattern={movement_pattern}")
print(f"  position_cycling={position_cycling}")

has_movement_pattern = movement_pattern and movement_pattern.lower() not in ('none', '')
print(f"  has_movement_pattern = {has_movement_pattern}")

print(f"\n  Checks if position_cycle was toggled:")
old_position_cycle = True  # Was set to True in step 1
new_position_cycle = True  # Still True
print(f"    old_cycling={old_position_cycle}, new_cycling={new_position_cycle}")
if old_position_cycle != new_position_cycle:
    print(f"    ✓ Triggered restart (CYCLING CHANGED)")
else:
    print(f"    ✗ NO restart (cycling didn't change)")
    print(f"\n    So update_effect() UPDATES PARAMETERS IN PLACE:")
    print(f"    - self._current_effect.movement_pattern = 'circle'")
    print(f"    - The running thread should now apply the movement...")

print("\n  BUT WAIT - Is there a check for movement_pattern changing?")

print("\n" + "="*70)
print("ANALYSIS:")
print("="*70)
print("""
The problem is that update_effect() doesn't check if movement_pattern
changed from 'none' to 'circle'!

It only checks:
- effect_type changed? → restart
- target_groups changed? → restart
- position_cycle enabled changed? → restart

But NOT:
- movement_pattern changed from none → circle? → should just update

So when movement_pattern changes, it tries to update parameters in place,
but the effect loop might not be running because:
- Step 1: position_cycling started a thread (for position cycling)
- Step 2: Movement pattern is updated, but thread is ALREADY RUNNING for position cycling
- In the effect loop, if position_cycling_active=True AND has_movement=True:
  - The effect loop APPLIES MOVEMENT OVERLAY
  - BUT THEN SKIPS position cycling (movement takes precedence)
  - So movement SHOULD work...

Wait, let me check the loop logic again...
""")
