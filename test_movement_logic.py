#!/usr/bin/env python3
"""
Test movement pattern logic without GUI
"""

import sys
import os

# Setup path
sys.path.insert(0, os.path.join(os.path.dirname(__file__), 'lighting_designer'))

print("="*70)
print("MOVEMENT PATTERN LOGIC TEST")
print("="*70)

try:
    from effect_engine import EffectParameters
    
    # Test 1: Create effect like _start_mover_movement does
    print("\n1. Creating effect as _start_mover_movement() would...")
    effect = EffectParameters(
        target_groups=["all"],
        description="Mover: sweep_sync"
    )
    effect.effect_type = "static"  # Preserving existing type
    effect.movement_pattern = "sweep"
    effect.speed_bpm = 60
    effect.color = "#ffffff"
    effect.intensity = 100
    
    print(f"   effect.movement_pattern = '{effect.movement_pattern}'")
    print(f"   effect.effect_type = '{effect.effect_type}'")
    
    # Test 2: Check has_movement logic
    print("\n2. Testing has_movement condition...")
    position_cycling_active = getattr(effect, 'position_cycle_enabled', False)
    has_movement = effect.movement_pattern and effect.movement_pattern.lower() not in ('none', '') and not position_cycling_active
    
    print(f"   has_movement calculation:")
    print(f"     effect.movement_pattern = '{effect.movement_pattern}' = {bool(effect.movement_pattern)}")
    print(f"     .lower() not in ('none', '') = {effect.movement_pattern.lower() not in ('none', '')}")
    print(f"     position_cycling_active = {position_cycling_active}")
    print(f"     Result: has_movement = {has_movement}")
    
    # Test 3: Check effect type condition
    print("\n3. Testing effect type condition...")
    print(f"   effect.effect_type = '{effect.effect_type}'")
    print(f"   effect.effect_type != 'movement' = {effect.effect_type != 'movement'}")
    
    # Test 4: Check movement overlay condition
    print("\n4. CRITICAL CONDITION FOR MOVEMENT OVERLAY:")
    print(f"   if has_movement and movers and effect.effect_type != 'movement':")
    print(f"     has_movement = {has_movement}")
    print(f"     movers = <TBD - depends on fixtures>")
    print(f"     effect.effect_type != 'movement' = {effect.effect_type != 'movement'}")
    
    if has_movement and effect.effect_type != 'movement':
        print(f"\n   ✓ SHOULD apply movement overlay IF movers are detected")
        print(f"   → Will call _apply_movement_pan_tilt_only()")
    else:
        print(f"\n   ✗ WILL NOT apply movement overlay")
        
except ImportError as e:
    print(f"Error: {e}")
    print("Run this test from the app directory")

print("\n" + "="*70)
print("NEXT: Run with fixtures to see what movers are detected")
print("="*70)
