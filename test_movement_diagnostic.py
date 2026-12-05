#!/usr/bin/env python3
"""
Diagnostic: Why aren't movement patterns actually moving fixtures?
"""

import sys

print("="*70)
print("MOVEMENT PATTERN DIAGNOSTIC")
print("="*70)

# Issue 1: When movement subtab is enabled, what happens?
print("\nISSUE 1: Movement Subtab Enable Flow")
print("-"*70)
print("""
When user enables Movement subtab:
1. _on_subtab_toggle('movement', checked=True)
2. movement_subtab_enabled = True
3. _on_refine_param_changed()
   └─ _update_live_effect()
      └─ if movement_subtab_enabled:
         └─ effect.movement_pattern = _get_active_movement_pattern()
         └─ effect_engine.update_effect(effect)

PROBLEM: _get_active_movement_pattern() returns 'none' if no button clicked!

The user hasn't clicked any movement buttons, so _active_mover_movement is None.
This means movement_pattern is set to 'none', so NO movement applied.
""")

# Issue 2: How does movement actually work?
print("\nISSUE 2: How Movement Actually Works")
print("-"*70)
print("""
There are TWO ways to activate movement:

A. MOVER MOVEMENT BUTTONS (pan/tilt sliders):
   - User clicks "sweep" button
   - _on_mover_movement_toggled() → _start_mover_movement()
   - Creates NEW effect with movement_pattern='sweep'
   - Calls effect_engine.start_effect(effect)
   - Effect loop starts applying movement

B. MOVEMENT SUBTAB (with no buttons clicked):
   - User enables Movement subtab
   - Sets pan_min, pan_max, tilt_min, tilt_max sliders
   - But movement_pattern = 'none' (no button clicked!)
   - Effect engine tries to apply movement with pattern='none'
   - NOTHING HAPPENS - pattern is 'none'!

RESULT: Lights don't move because movement_pattern is 'none', not because
        the code is broken. The user needs to click a MOVEMENT BUTTON.
""")

# Issue 3: How should it work?
print("\nISSUE 3: Expected User Workflow")
print("-"*70)
print("""
To make lights move:

WRONG (doesn't work):
1. Select quick effect
2. Enable Movement subtab
3. Adjust pan_min/pan_max sliders
4. ✗ Nothing happens

CORRECT (should work):
1. Select quick effect
2. Click MOVEMENT BUTTON (sweep, circle, nod, etc.)
3. Lights immediately start moving
4. Can adjust movement speed/offset with mover sliders

The Movement subtab is for adjusting PAN/TILT RANGES only.
The MOVEMENT BUTTONS activate the actual movement patterns.
""")

# Issue 4: Is there an issue with the subtab system?
print("\nISSUE 4: Actual Problem Analysis")
print("-"*70)
print("""
POTENTIAL ISSUE: Movement subtab might need to set a default pattern.

Current behavior:
- When Movement subtab is enabled but no button clicked
- movement_pattern = 'none'
- No movement applied

POSSIBLE SOLUTIONS:

A. Set default pattern when Movement subtab enabled:
   if movement_subtab_enabled:
       effect.movement_pattern = _get_active_movement_pattern()
       if effect.movement_pattern == 'none':
           # Could default to 'sweep' or require button click
           effect.movement_pattern = 'sweep'  # Or keep as 'none'

B. Require movement button to be clicked (current behavior):
   - More explicit - user knows what they're selecting
   - Less confusing UI

C. Add separate "Enable Movement" checkbox:
   - If checked, enable movement with sliders
   - Movement buttons are quick shortcuts
   - This gives more control
""")

# Issue 5: UI Communication
print("\nISSUE 5: UI Communication Issue")
print("-"*70)
print("""
USER CONFUSION: "I enabled Movement subtab but lights don't move"

ROOT CAUSE: User doesn't understand that:
- Movement subtab = adjust PAN/TILT RANGES only
- Movement buttons = actually activate movement patterns

SOLUTION: Either:
1. Change UI labels to clarify
2. Auto-enable a movement pattern when subtab enabled
3. Add help text explaining the workflow
""")

print("\n" + "="*70)
print("RECOMMENDATION")
print("="*70)
print("""
The movement patterns ARE working correctly - they just need a trigger:

1. When user enables Movement subtab:
   - Instead of leaving pattern as 'none'
   - Set a DEFAULT pattern like 'sweep'
   - Or require user to click a movement button

2. Current code flow is:
   - Movement subtab enabled → movement_pattern stays 'none'
   - Effect engine ignores 'none' pattern
   - No movement visible

3. Fix: Make movement_pattern default to a pattern when subtab enabled,
        OR require button click to activate (which works).

USER SHOULD:
- Click a MOVEMENT BUTTON (sweep, circle, nod, etc.) to see movement
- Use Movement subtab sliders to adjust PAN/TILT RANGES
- Use Mover sliders to adjust speed and offset
""")

print("\n" + "="*70)
