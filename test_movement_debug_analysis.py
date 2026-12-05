#!/usr/bin/env python3
"""
Test movement patterns and capture debug output
"""

import sys
import os
import io
from contextlib import redirect_stdout, redirect_stderr

# Setup path
sys.path.insert(0, os.path.dirname(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(__file__), 'lighting_designer'))

print("="*70)
print("MOVEMENT PATTERN DEBUG TEST")
print("="*70)

# We need to see what print statements appear
# Add a test that specifically looks for the debug output

try:
    from effect_engine import EffectParameters, EffectEngine
    from project_manager import ProjectManager
    from dmx_manager import DMXManager
    
    print("\n✓ Successfully imported: EffectParameters, EffectEngine, ProjectManager, DMXManager")
    
    # Create a mock project with some fixtures
    print("\nTesting if print statements appear when effect loop runs...")
    print("-"*70)
    
    # Create effect with movement pattern
    effect = EffectParameters(
        target_groups=["all"],
        description="Test Sweep"
    )
    effect.effect_type = "static"  # NOT 'movement'
    effect.movement_pattern = "sweep"  # This SHOULD activate movement overlay
    effect.pan_min = 20
    effect.pan_max = 235
    effect.tilt_min = 40
    effect.tilt_max = 200
    effect.speed_bpm = 60
    effect.intensity = 100
    effect.color = "#ffffff"
    
    print(f"Created effect with:")
    print(f"  - effect_type = '{effect.effect_type}'")
    print(f"  - movement_pattern = '{effect.movement_pattern}'")
    print(f"  - speed_bpm = {effect.speed_bpm}")
    
    print("\nNow the key check from line 1141:")
    print("-"*70)
    
    position_cycling_active = getattr(effect, 'position_cycle_enabled', False)
    has_movement = effect.movement_pattern and effect.movement_pattern.lower() not in ('none', '') and not position_cycling_active
    
    print(f"has_movement = {has_movement}")
    print(f"  (movement_pattern='{effect.movement_pattern}', not in ('none', '')={effect.movement_pattern.lower() not in ('none', '')}, position_cycling={position_cycling_active})")
    print(f"\neffect.effect_type = '{effect.effect_type}'")
    print(f"effect.effect_type != 'movement' = {effect.effect_type != 'movement'}")
    
    print("\n" + "="*70)
    print("EXPECTED BEHAVIOR")
    print("="*70)
    
    if has_movement and effect.effect_type != 'movement':
        print("✓ SHOULD APPLY MOVEMENT OVERLAY (_apply_movement_pan_tilt_only)")
        print("  BUT ONLY IF: movers list has entries")
        print("  → _fixture_has_pan_tilt() must return True for some fixtures")
        print("  → movers must NOT be empty")
    else:
        print("✗ WILL NOT APPLY MOVEMENT OVERLAY")
        if not has_movement:
            print("  → Reason: has_movement = False")
            print("  → Check: Is movement_pattern being set correctly?")
        if effect.effect_type == 'movement':
            print("  → Reason: effect_type = 'movement' (will use _apply_movement instead)")
    
    print("\n" + "="*70)
    print("KEY FINDINGS")
    print("="*70)
    
    print("""
The debug output from the effect loop should tell us:
    
1. "[Effect Loop] Applying movement overlay: type=static, movers=X, pattern='sweep'"
   → Movement IS being applied, but we see X movers
   → If X=0, then no movers detected (fixtures don't have pan/tilt)
   
2. "[Effect Loop] Skipping movement overlay: has_movement=True, movers=0, effect_type=static"
   → Movement SHOULD apply but movers list is empty
   → ROOT CAUSE: _fixture_has_pan_tilt() not detecting pan/tilt channels
   
3. "[Effect Loop] Skipping movement overlay: has_movement=False, movers=0, effect_type=static"
   → movement_pattern not being set or normalized to 'none'
   → ROOT CAUSE: _start_mover_movement() not setting pattern correctly

TO FIND OUT WHICH ONE, WE NEED TO:
- Add print to _start_mover_movement() showing what movement_pattern is set to
- Add print to effect loop showing has_movement value
- Add print to _fixture_has_pan_tilt() showing which fixtures have pan/tilt
- RUN a movement button click and capture output
""")
    
except ImportError as e:
    print(f"✗ Import error: {e}")
    print("\nCannot test without the module files.")
    print("The diagnostic code should be added to effect_engine.py instead.")

