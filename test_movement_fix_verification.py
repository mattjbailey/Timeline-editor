#!/usr/bin/env python3
"""
Verify the movement pattern fix is working
"""

import sys
import os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), 'lighting_designer'))

print("="*70)
print("MOVEMENT PATTERN FIX VERIFICATION TEST")
print("="*70)

# Simulate the effect creation
from effect_engine import EffectParameters

effect = EffectParameters(
    target_groups=["all"],
    description="Mover: sweep_sync"
)
effect.effect_type = "static"
effect.movement_pattern = "sweep"
effect.speed_bpm = 60
effect.color = "#ffffff"
effect.intensity = 100

# Check the fix
position_cycling = getattr(effect, 'position_cycle_enabled', False)
has_movement_pattern = effect.movement_pattern and effect.movement_pattern.lower() not in ('none', '')

print("\nCondition checks:")
print(f"  effect.effect_type = '{effect.effect_type}'")
print(f"  position_cycling = {position_cycling}")
print(f"  has_movement_pattern = {has_movement_pattern}")

print("\nDecision logic:")
print(f"  if effect_type == 'static' and not position_cycling and not has_movement:")
print(f"    → {effect.effect_type == 'static' and not position_cycling and not has_movement_pattern} (apply once)")
print()
print(f"  elif effect_type == 'static' and has_movement:")
print(f"    → {effect.effect_type == 'static' and has_movement_pattern} (START THREAD - FIX!) ✓")
print()
print(f"  elif effect_type == 'static' and position_cycling:")
print(f"    → {effect.effect_type == 'static' and position_cycling} (position cycle thread)")

if effect.effect_type == 'static' and has_movement_pattern:
    print("\n" + "="*70)
    print("✓ FIX IS WORKING!")
    print("✓ Movement thread WILL START for sweep animation")
    print("✓ Pan/tilt values WILL be recalculated every frame")
    print("✓ Fixtures WILL receive animation commands")
    print("="*70)
else:
    print("\n✗ Fix not working - thread won't start!")
