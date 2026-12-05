#!/usr/bin/env python3
"""
Simulate movement pattern effect startup to test the logic
"""

import sys
import os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), 'lighting_designer'))

print("="*70)
print("MOVEMENT PATTERN EFFECT SIMULATION TEST")
print("="*70)

try:
    # Import required classes
    from effect_engine import EffectParameters
    from models import LightingProject
    import json
    
    # Load the actual project
    print("\n1. Loading ClubMateo.lighting project...")
    with open('ClubMateo.lighting', 'r') as f:
        project_data = json.load(f)
    
    project = LightingProject.from_dict(project_data)
    print(f"   ✓ Loaded {len(project.fixtures)} fixtures")
    
    # Show fixtures
    print("\n2. Fixtures in project:")
    for i, f in enumerate(project.fixtures, 1):
        label = getattr(f, 'label', 'Unknown') or f.profile.name if f.profile else 'Unknown'
        profile_name = f.profile.name if f.profile else 'NO_PROFILE'
        print(f"   {i:2}. {label:30} (Profile: {profile_name})")
        if i >= 16:
            break
    
    # Check which have pan/tilt
    print("\n3. Analyzing pan/tilt capability:")
    movers = []
    for f in project.fixtures:
        if f.profile:
            mode = f.profile.get_mode(f.mode_name)
            if mode:
                has_pan = any(ch.type.lower() == 'pan' for ch in mode.channels)
                has_tilt = any(ch.type.lower() == 'tilt' for ch in mode.channels)
                if has_pan and has_tilt:
                    movers.append(f)
                    label = getattr(f, 'label', 'Unknown') or f.profile.name
                    print(f"   ✓ {label} - HAS PAN/TILT")
    
    print(f"\n   Total movers: {len(movers)}")
    
    # Simulate effect creation
    print("\n4. Creating effect like _start_mover_movement would:")
    effect = EffectParameters(
        target_groups=["all"],
        description="Mover: sweep_sync"
    )
    effect.effect_type = "static"
    effect.movement_pattern = "sweep"
    effect.speed_bpm = 60
    effect.color = "#ffffff"
    effect.intensity = 100
    
    print(f"   effect.effect_type = '{effect.effect_type}'")
    print(f"   effect.movement_pattern = '{effect.movement_pattern}'")
    print(f"   effect.target_groups = {effect.target_groups}")
    
    # Test has_movement condition
    print("\n5. Testing has_movement condition:")
    position_cycling_active = getattr(effect, 'position_cycle_enabled', False)
    has_movement = effect.movement_pattern and effect.movement_pattern.lower() not in ('none', '') and not position_cycling_active
    
    print(f"   position_cycling_active = {position_cycling_active}")
    print(f"   has_movement = {has_movement}")
    
    # Test movement overlay condition
    print("\n6. Testing movement overlay condition:")
    print(f"   if has_movement ({has_movement}) and movers ({len(movers)}) and effect_type != 'movement' ({effect.effect_type != 'movement'}):")
    
    if has_movement and movers and effect.effect_type != 'movement':
        print(f"   ✓ WOULD APPLY MOVEMENT OVERLAY")
        print(f"   ✓ Would call _apply_movement_pan_tilt_only() with {len(movers)} moving heads")
    else:
        print(f"   ✗ WOULD SKIP MOVEMENT OVERLAY")
        if not has_movement:
            print(f"     Reason: has_movement is False")
        if not movers:
            print(f"     Reason: No movers detected (len(movers)={len(movers)})")
        if effect.effect_type == 'movement':
            print(f"     Reason: effect_type is 'movement' (would use _apply_movement instead)")
    
    print("\n" + "="*70)
    print("TEST COMPLETE - If test shows ✓ WOULD APPLY, then code is correct")
    print("               Run GUI and check console for debug output")
    print("="*70)
    
except Exception as e:
    print(f"\n✗ Error: {e}")
    import traceback
    traceback.print_exc()

