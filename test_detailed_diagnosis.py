#!/usr/bin/env python3
"""
Test to diagnose movement pattern and strobe issues.
"""

import sys
sys.path.insert(0, r'c:\app')

def test_strobe_fix():
    """Verify the strobe slider fix is in place."""
    print("="*60)
    print("TEST: Strobe Slider Fix")
    print("="*60)
    
    with open(r'c:\app\lighting_designer\gui.py', 'r', encoding='utf-8') as f:
        content = f.read()
    
    # Find _on_strobe_changed
    start = content.find('def _on_strobe_changed')
    end = content.find('\n    def ', start + 1)
    method = content[start:end]
    
    print("\nChecking _on_strobe_changed method:")
    
    # OLD CODE (BAD)
    if 'if is_enabled and hasattr(self, \'_strobe_active\') and self._strobe_active' in method:
        print("✗ OLD CODE FOUND: Slider only works if _strobe_active already True")
        return False
    
    # NEW CODE (GOOD)
    if 'if is_enabled:' in method and '_start_strobe_effect' in method:
        # Count lines between
        lines = method.split('\n')
        for i, line in enumerate(lines):
            if 'if is_enabled:' in line:
                # Next line should call _start_strobe_effect
                if i+1 < len(lines):
                    next_line = lines[i+1]
                    if '_start_strobe_effect' in next_line:
                        print("✓ FIXED: Slider now updates strobe whenever enabled")
                        print(f"  Code: {next_line.strip()}")
                        return True
    
    print("⚠ Cannot verify fix")
    return False

def test_movement_pattern_activation():
    """Verify movement pattern buttons properly activate patterns."""
    print("\n" + "="*60)
    print("TEST: Movement Pattern Activation Flow")
    print("="*60)
    
    with open(r'c:\app\lighting_designer\gui.py', 'r', encoding='utf-8') as f:
        content = f.read()
    
    print("\nTracing movement pattern flow:")
    print("1. Button click → _on_mover_movement_toggled(key, True)")
    
    # Check _on_mover_movement_toggled
    start = content.find('def _on_mover_movement_toggled')
    end = content.find('\n    def ', start + 1)
    method = content[start:end]
    
    if '_start_mover_movement(movement_key)' in method:
        print("   ✓ Calls _start_mover_movement()")
    else:
        print("   ✗ Doesn't call _start_mover_movement()")
        return False
    
    print("2. _start_mover_movement() → Create EffectParameters with movement_pattern")
    
    # Check _start_mover_movement
    start = content.find('def _start_mover_movement')
    end = content.find('\n    def ', start + 1)
    method = content[start:end]
    
    # Count movement_pattern assignments
    pattern_count = method.count('effect.movement_pattern =')
    if pattern_count > 0:
        print(f"   ✓ Sets effect.movement_pattern ({pattern_count} different patterns)")
    else:
        print("   ✗ Doesn't set effect.movement_pattern")
        return False
    
    if 'self.effect_engine.start_effect(effect)' in method:
        print("   ✓ Calls effect_engine.start_effect(effect)")
    else:
        print("   ✗ Doesn't call effect_engine.start_effect()")
        return False
    
    print("3. Effect engine should apply movement pattern to fixtures")
    print("   ✓ Flow looks correct")
    
    return True

def test_subtab_preservation():
    """Verify disabled subtabs preserve quick effect values."""
    print("\n" + "="*60)
    print("TEST: Subtab Preservation Logic")
    print("="*60)
    
    with open(r'c:\app\lighting_designer\gui.py', 'r', encoding='utf-8') as f:
        content = f.read()
    
    # Find _update_live_effect
    start = content.find('def _update_live_effect')
    end = content.find('\n    def ', start + 1)
    method = content[start:end]
    
    print("\n_update_live_effect preservation logic:")
    
    # Check for effect copy
    if 'effect = EffectParameters(' in method and 'effect_type=self._current_effect.effect_type' in method:
        print("✓ Creates copy of current effect (preserves values)")
    else:
        print("✗ Doesn't copy current effect")
        return False
    
    # Check for gobo_value copy
    if 'gobo_value=self._current_effect.gobo_value' in method:
        print("✓ Copies gobo_value for preservation")
    else:
        print("✗ Doesn't copy gobo_value")
        return False
    
    # Check for subtab gates
    gate_count = method.count('if self._current_effect')
    if gate_count >= 8:  # At least 8 subtabs
        print(f"✓ Has {gate_count} subtab gates")
    else:
        print(f"⚠ Only {gate_count} subtab gates (expected 8+)")
    
    # Check for movement_pattern outside gate
    if 'effect.movement_pattern = self._get_active_movement_pattern()' in method:
        # Find if it's before the movement_subtab_enabled gate
        pattern_line = method.find('effect.movement_pattern = self._get_active_movement_pattern()')
        movement_gate = method.find('if self._current_effect.movement_subtab_enabled:')
        if pattern_line < movement_gate:
            print("✓ movement_pattern read OUTSIDE movement_subtab_enabled gate")
            print("  (Movement buttons work even when subtab disabled)")
        else:
            print("✗ movement_pattern gated by movement_subtab_enabled")
            return False
    else:
        print("✗ Doesn't read movement_pattern")
        return False
    
    return True

def test_quick_effect_reset():
    """Verify quick effects reset all subtabs to OFF."""
    print("\n" + "="*60)
    print("TEST: Quick Effect Subtab Reset")
    print("="*60)
    
    with open(r'c:\app\lighting_designer\gui.py', 'r', encoding='utf-8') as f:
        content = f.read()
    
    # Find _reset_subtab_toggles
    start = content.find('def _reset_subtab_toggles')
    if start < 0:
        print("✗ _reset_subtab_toggles not found")
        return False
    
    end = content.find('\n    def ', start + 1)
    method = content[start:end]
    
    print("\n_reset_subtab_toggles checks:")
    
    subtabs = ['color', 'effect', 'speed', 'strobe', 'movement', 'patterns', 'position', 'gobo', 'intensity', 'target']
    
    all_found = True
    for subtab in subtabs:
        if f'"{subtab}"' in method or f"'{subtab}'" in method:
            print(f"✓ Resets {subtab} subtab")
        else:
            print(f"✗ Doesn't reset {subtab} subtab")
            all_found = False
    
    if all_found:
        print("\n✓ All subtabs are reset when quick effect selected")
    
    return all_found

# Run all tests
if __name__ == '__main__':
    print("\n" + "="*60)
    print("DETAILED ISSUE DIAGNOSIS")
    print("="*60)
    
    results = []
    results.append(("Strobe Fix", test_strobe_fix()))
    results.append(("Movement Flow", test_movement_pattern_activation()))
    results.append(("Preservation", test_subtab_preservation()))
    results.append(("Quick Effect Reset", test_quick_effect_reset()))
    
    print("\n" + "="*60)
    print("SUMMARY")
    print("="*60)
    
    for name, result in results:
        status = "✅ PASS" if result else "❌ FAIL"
        print(f"{status}: {name}")
    
    if all(r[1] for r in results):
        print("\n✅ Code looks good!")
        print("\nIf movement and strobe still don't work, possible causes:")
        print("1. Buttons not connected to signal handlers")
        print("2. Effect engine not applying patterns correctly")
        print("3. Fixture definitions missing movement support")
        print("4. Effect not being marked as 'running'")
    else:
        print("\n❌ Issues found - review above")
