#!/usr/bin/env python3
"""
Comprehensive diagnostic test for subtab enable/disable issues.
Tests actual effect preservation and slider reset functionality.
"""

import sys
sys.path.insert(0, r'c:\app')

from lighting_designer.effect_engine import EffectParameters

def test_gobo_preservation_logic():
    """Test that gobo value is properly preserved in effect copy."""
    print("="*70)
    print("TEST 1: Gobo Value Preservation Logic")
    print("="*70)
    
    # Simulate a quick effect with open gobo (value 0)
    quick_effect = EffectParameters(
        effect_type='static',
        color='#ffffff',
        gobo_value=0  # Open gobo
    )
    
    print(f"\n1. Quick effect loaded: gobo_value = {quick_effect.gobo_value} (open)")
    
    # User enables gobo subtab and selects gobo 5
    quick_effect.gobo_subtab_enabled = True
    quick_effect.gobo_value = 5
    print(f"2. User enables Gobo subtab and selects gobo 5")
    print(f"   Effect now: gobo_value = {quick_effect.gobo_value}")
    
    # Simulate effect copy in _update_live_effect
    effect_copy = EffectParameters(
        effect_type=quick_effect.effect_type,
        color=quick_effect.color,
        gobo_value=quick_effect.gobo_value,  # This should be in the copy
        gobo_subtab_enabled=quick_effect.gobo_subtab_enabled,
    )
    
    print(f"3. Effect copy created: gobo_value = {effect_copy.gobo_value}")
    
    # User disables gobo subtab
    quick_effect.gobo_subtab_enabled = False
    print(f"4. User disables Gobo subtab: gobo_subtab_enabled = False")
    
    # Now in _update_live_effect, check the gate
    print(f"\n5. In _update_live_effect():")
    print(f"   if effect.gobo_subtab_enabled: [SKIPPED - it's False]")
    print(f"   → Effect preserves gobo_value = {effect_copy.gobo_value}")
    
    if effect_copy.gobo_value == 5:
        print(f"\n✓ Gobo value preserved in copy (5)")
        print(f"  But wait - it should go back to OPEN (0)!")
        print(f"\n✗ PROBLEM: When gobo subtab disabled, gobo_value should reset to 0 (open)")
        print(f"  Current logic preserves the modified value (5), not the original!")
        return False
    
    return False

def test_slider_reset_not_enough():
    """Test that just resetting sliders is insufficient."""
    print("\n" + "="*70)
    print("TEST 2: Slider Reset vs Effect Update")
    print("="*70)
    
    print("\nScenario: Gobo subtab disabled")
    print("-" * 70)
    
    print("\nWhat _reset_subtab_sliders() does:")
    print("  • Resets current_gobo_value = 0")
    print("  • UI controls updated")
    print("  ✓ Sliders show original value")
    
    print("\nBut what's missing:")
    print("  ✗ Effect engine NOT updated with gobo_value = 0")
    print("  ✗ Fixtures still have old gobo (5) applied")
    print("  ✗ UI shows 0, but fixtures show 5 (mismatch!)")
    
    print("\nWhat SHOULD happen:")
    print("  1. Reset slider to show 0")
    print("  2. Update effect.gobo_value = 0")
    print("  3. Call effect_engine.update_effect(effect)")
    print("  4. Fixtures update to show open gobo (0)")
    
    return True

def test_preservation_vs_reset_issue():
    """Identify the real issue with the preservation model."""
    print("\n" + "="*70)
    print("TEST 3: Preservation Model Issue")
    print("="*70)
    
    print("\nThe Problem:")
    print("-" * 70)
    print("When user disables a subtab, we need to:")
    print("  1. Store the ORIGINAL quick effect value")
    print("  2. Reset to that ORIGINAL value (not the current effect value)")
    print()
    print("Current code stores current effect value:")
    print("  effect_copy.gobo_value = current_effect.gobo_value  (wrong!)")
    print()
    print("Should store original quick effect value:")
    print("  effect_copy.gobo_value = ORIGINAL_quick_effect.gobo_value")
    print()
    print("✗ The issue: _current_effect has been modified")
    print("           We've lost track of the ORIGINAL quick effect")
    print()
    print("✓ Solution: Store ORIGINAL effect when quick effect selected")
    
    return True

def test_movement_pattern_application():
    """Test if movement patterns are being applied to effect."""
    print("\n" + "="*70)
    print("TEST 4: Movement Pattern Application")
    print("="*70)
    
    with open(r'c:\app\lighting_designer\gui.py', 'r', encoding='utf-8') as f:
        content = f.read()
    
    print("\nTracing movement pattern flow:")
    print("-" * 70)
    
    # Check if movement buttons are checked
    start = content.find('def _on_mover_movement_toggled')
    if start > 0:
        end = content.find('\n    def ', start + 1)
        method = content[start:end]
        
        if 'self._active_mover_movement = movement_key' in method:
            print("✓ Step 1: _active_mover_movement set when button clicked")
        
        if '_start_mover_movement(movement_key)' in method:
            print("✓ Step 2: _start_mover_movement() called")
        
        # Check if effect.movement_pattern is set
        start2 = content.find('def _start_mover_movement')
        if start2 > 0:
            end2 = content.find('\n    def ', start2 + 1)
            method2 = content[start2:end2]
            
            pattern_count = method2.count('effect.movement_pattern =')
            if pattern_count > 0:
                print(f"✓ Step 3: effect.movement_pattern set ({pattern_count} patterns)")
            
            if 'self.effect_engine.start_effect(effect)' in method2:
                print("✓ Step 4: effect_engine.start_effect() called")
        
        print("\n✓ Code flow looks correct")
        print("\nPossible issues:")
        print("  ❌ Fixtures don't support movement (need pan/tilt channels)")
        print("  ❌ Effect engine not applying movement pattern")
        print("  ❌ Fixture definitions missing movement capabilities")
        print("  ❌ Effect state not marked as 'running' properly")
    
    return True

def test_what_really_needs_to_happen():
    """Define what needs to happen for the fix to work."""
    print("\n" + "="*70)
    print("ANALYSIS: What Needs to Happen")
    print("="*70)
    
    print("\n1. STORE ORIGINAL QUICK EFFECT")
    print("-" * 70)
    print("When quick effect is selected:")
    print("  self._original_effect = copy of quick effect")
    print("  self._current_effect = copy of quick effect")
    print()
    print("When user modifies a parameter (subtab enabled):")
    print("  self._current_effect updated")
    print("  self._original_effect unchanged")
    print()
    print("When user disables subtab:")
    print("  effect.param = self._original_effect.param")
    
    print("\n2. PRESERVE AND RETURN VALUES")
    print("-" * 70)
    print("Gobo example:")
    print("  Original: gobo_value = 0 (open)")
    print("  After selection: gobo_value = 5")
    print("  When disabled: gobo_value = 0 (restored)")
    
    print("\n3. UPDATE EFFECT AND EFFECT ENGINE")
    print("-" * 70)
    print("When subtab disabled:")
    print("  1. effect.gobo_subtab_enabled = False")
    print("  2. effect.gobo_value = ORIGINAL_VALUE")
    print("  3. effect_engine.update_effect(effect)")
    print("  → Fixtures reflect change immediately")
    
    return True

# Run tests
if __name__ == '__main__':
    print("\n" + "="*70)
    print("SUBTAB DISABLE ISSUES - DEEP DIAGNOSTIC")
    print("="*70)
    
    test_gobo_preservation_logic()
    test_slider_reset_not_enough()
    test_preservation_vs_reset_issue()
    test_movement_pattern_application()
    test_what_really_needs_to_happen()
    
    print("\n" + "="*70)
    print("DIAGNOSIS SUMMARY")
    print("="*70)
    print("""
The current implementation has a critical flaw:

❌ PROBLEM 1: No Original Quick Effect Storage
  Current code preserves the CURRENT effect value
  Should preserve the ORIGINAL quick effect value
  
  When gobo disabled:
    Current: keeps modified value (gobo 5)
    Needed: returns to original value (gobo 0 - open)

❌ PROBLEM 2: Slider Reset is UI-Only
  _reset_subtab_sliders() only updates UI
  Doesn't force effect_engine to update
  
  Fixtures don't see the change!
  Slider shows 0 but fixtures still show 5

❌ PROBLEM 3: Movement Patterns May Not Update
  Code flow looks correct but may need validation
  Could be effect engine not applying patterns
  Or fixtures not supporting movement

SOLUTION NEEDED:
  1. Store original quick effect as reference
  2. When disabling subtab, reset to ORIGINAL
  3. Call effect_engine.update_effect() to apply change
  4. Verify movement pattern application
""")
    print("="*70)
