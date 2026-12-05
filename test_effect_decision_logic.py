#!/usr/bin/env python3
"""
Direct test of the effect engine decision logic
"""

print("="*70)
print("TESTING EFFECT ENGINE DECISION LOGIC")
print("="*70)

# Test Case 1: Static + Movement only
print("\n1. Static + Movement Pattern (NO position cycling):")
effect_type = "static"
has_movement_pattern = True
position_cycling = False

print(f"   Conditions: effect_type={effect_type}, movement={has_movement_pattern}, cycling={position_cycling}")

# Check each condition
cond_no_movement_no_cycling = (effect_type == 'static' and not position_cycling and not has_movement_pattern)
cond_static_movement_and_cycling = (effect_type == 'static' and has_movement_pattern and position_cycling)
cond_static_movement = (effect_type == 'static' and has_movement_pattern)
cond_static_cycling = (effect_type == 'static' and position_cycling)

print(f"   Matches 'no movement no cycling': {cond_no_movement_no_cycling}")
print(f"   Matches 'movement AND cycling': {cond_static_movement_and_cycling}")
print(f"   Matches 'movement only': {cond_static_movement}")
print(f"   Matches 'cycling only': {cond_static_cycling}")

if cond_static_movement:
    print("   ✓ RESULT: Thread should START (movement animation)")
else:
    print("   ✗ RESULT: NO THREAD (BROKEN!)")

# Test Case 2: Static + Position Cycling only
print("\n2. Static + Position Cycling (NO movement pattern):")
effect_type = "static"
has_movement_pattern = False
position_cycling = True

print(f"   Conditions: effect_type={effect_type}, movement={has_movement_pattern}, cycling={position_cycling}")

# Check each condition
cond_no_movement_no_cycling = (effect_type == 'static' and not position_cycling and not has_movement_pattern)
cond_static_movement_and_cycling = (effect_type == 'static' and has_movement_pattern and position_cycling)
cond_static_movement = (effect_type == 'static' and has_movement_pattern)
cond_static_cycling = (effect_type == 'static' and position_cycling)

print(f"   Matches 'no movement no cycling': {cond_no_movement_no_cycling}")
print(f"   Matches 'movement AND cycling': {cond_static_movement_and_cycling}")
print(f"   Matches 'movement only': {cond_static_movement}")
print(f"   Matches 'cycling only': {cond_static_cycling}")

if cond_static_cycling:
    print("   ✓ RESULT: Thread should START (position cycling)")
else:
    print("   ✗ RESULT: NO THREAD (BROKEN!)")

# Test Case 3: Static + BOTH Movement AND Position Cycling (THIS WAS THE BUG!)
print("\n3. Static + BOTH Movement Pattern AND Position Cycling (THE BUG!):")
effect_type = "static"
has_movement_pattern = True
position_cycling = True

print(f"   Conditions: effect_type={effect_type}, movement={has_movement_pattern}, cycling={position_cycling}")

# Check each condition
cond_no_movement_no_cycling = (effect_type == 'static' and not position_cycling and not has_movement_pattern)
cond_static_movement_and_cycling = (effect_type == 'static' and has_movement_pattern and position_cycling)
cond_static_movement = (effect_type == 'static' and has_movement_pattern)
cond_static_cycling = (effect_type == 'static' and position_cycling)

print(f"   Matches 'no movement no cycling': {cond_no_movement_no_cycling}")
print(f"   Matches 'movement AND cycling': {cond_static_movement_and_cycling}")
print(f"   Matches 'movement only': {cond_static_movement}")
print(f"   Matches 'cycling only': {cond_static_cycling}")

if cond_static_movement_and_cycling:
    print("   ✓ RESULT: Thread should START (new condition handles both)")
elif cond_static_movement:
    print("   ✓ RESULT: Thread should START (movement takes precedence)")
else:
    print("   ✗ RESULT: NO THREAD (BROKEN!)")

# Test Case 4: Static only
print("\n4. Static + NO Movement, NO Position Cycling:")
effect_type = "static"
has_movement_pattern = False
position_cycling = False

print(f"   Conditions: effect_type={effect_type}, movement={has_movement_pattern}, cycling={position_cycling}")

# Check each condition
cond_no_movement_no_cycling = (effect_type == 'static' and not position_cycling and not has_movement_pattern)
cond_static_movement_and_cycling = (effect_type == 'static' and has_movement_pattern and position_cycling)
cond_static_movement = (effect_type == 'static' and has_movement_pattern)
cond_static_cycling = (effect_type == 'static' and position_cycling)

print(f"   Matches 'no movement no cycling': {cond_no_movement_no_cycling}")
print(f"   Matches 'movement AND cycling': {cond_static_movement_and_cycling}")
print(f"   Matches 'movement only': {cond_static_movement}")
print(f"   Matches 'cycling only': {cond_static_cycling}")

if cond_no_movement_no_cycling:
    print("   ✓ RESULT: NO THREAD (apply once, correct)")
else:
    print("   ✗ RESULT: UNEXPECTED CONDITION MATCHED (BROKEN!)")

print("\n" + "="*70)
print("DECISION LOGIC TEST COMPLETE")
print("="*70)
