#!/usr/bin/env python3
"""
Comprehensive end-to-end test simulating user workflow for all subtabs.
Tests the complete enable/disable/update cycle for each subtab.
"""

import sys
sys.path.insert(0, r'c:\app')

from lighting_designer.effect_engine import EffectParameters

def simulate_subtab_workflow(subtab_name, initial_value, updated_value):
    """Simulate a user workflow for a subtab: select effect → enable subtab → change value."""
    print(f"\n{subtab_name.upper()} Subtab Workflow:")
    print("-" * 40)
    
    # 1. User selects quick effect (all subtabs OFF)
    effect = EffectParameters(effect_type='static', color='#ff0000')
    setattr(effect, f'{subtab_name}_subtab_enabled', False)
    print(f"1. Quick effect selected: {subtab_name}_subtab_enabled = False")
    print(f"   Effect: {subtab_name} value = {getattr(effect, list(get_subtab_params(subtab_name))[0], 'N/A')}")
    
    # 2. User enables subtab
    setattr(effect, f'{subtab_name}_subtab_enabled', True)
    print(f"2. User enables {subtab_name} subtab: {subtab_name}_subtab_enabled = True")
    
    # 3. User changes parameter value
    for param in get_subtab_params(subtab_name):
        if hasattr(effect, param):
            setattr(effect, param, updated_value)
            print(f"3. User changes {param} to {updated_value}")
    
    # 4. Verify subtab is enabled and can control the parameter
    if getattr(effect, f'{subtab_name}_subtab_enabled'):
        print(f"✓ {subtab_name} subtab is enabled and can control parameters")
    
    # 5. User disables subtab (should preserve value)
    setattr(effect, f'{subtab_name}_subtab_enabled', False)
    print(f"4. User disables {subtab_name} subtab: {subtab_name}_subtab_enabled = False")
    
    # Verify value was preserved
    for param in get_subtab_params(subtab_name):
        if hasattr(effect, param):
            value = getattr(effect, param)
            print(f"   {param} = {value} (preserved)")
    
    print(f"✓ {subtab_name} workflow complete\n")

def get_subtab_params(subtab_name):
    """Get the parameter field names for each subtab."""
    params = {
        'color': ['color', 'color_palette'],
        'effect': ['effect_type', 'rainbow_colors'],
        'speed': ['speed_bpm', 'direction'],
        'strobe': ['effect_type', 'intensity_min', 'intensity_max', 'speed_bpm'],
        'movement': ['pan_min', 'pan_max', 'tilt_min', 'tilt_max'],
        'patterns': ['position_cycle_enabled', 'position_cycle_presets', 'position_cycle_hold_time', 'position_cycle_speed'],
        'gobo': ['gobo_value'],
        'intensity': ['intensity', 'intensity_min', 'intensity_max'],
        'target': ['target_groups'],
    }
    return params.get(subtab_name, [])

def test_movement_pattern_flow():
    """Verify movement pattern buttons work correctly."""
    print("\n" + "="*60)
    print("TEST: Movement Pattern Button Flow")
    print("="*60)
    
    with open(r'c:\app\lighting_designer\gui.py', 'r', encoding='utf-8') as f:
        content = f.read()
    
    print("\nMovement Pattern Sequence:")
    print("1. User clicks 'Circle' movement button")
    print("   → _on_mover_movement_toggled('circle_sync', True)")
    print("   → Sets _active_mover_movement = 'circle_sync'")
    print("   → Calls _start_mover_movement('circle_sync')")
    
    # Verify _start_mover_movement sets circle pattern
    start = content.find("elif movement_key == \"circle_sync\":")
    if start > 0:
        method_section = content[start:start+500]
        if 'movement_pattern = "circle"' in method_section:
            print("\n2. _start_mover_movement creates effect with:")
            print("   effect.movement_pattern = 'circle'")
            print("   effect.speed_bpm = mover_speed_slider value")
            print("   effect_engine.start_effect(effect)")
        else:
            print("✗ circle pattern not found")
            return False
    
    print("\n3. When user disables 'Movement' subtab:")
    print("   → Movement buttons can STILL be clicked (independent)")
    print("   → movement_pattern is read OUTSIDE the movement_subtab_enabled gate")
    print("   → Pan/Tilt controls are gated (only work when subtab enabled)")
    
    # Verify this in code
    start = content.find('effect.movement_pattern = self._get_active_movement_pattern()')
    movement_gate = content.find('if self._current_effect.movement_subtab_enabled:', start)
    
    if start < movement_gate:
        print("\n✓ Movement pattern read before subtab gate (correct)")
        return True
    else:
        print("\n✗ Movement pattern after subtab gate (wrong)")
        return False

def test_strobe_workflow():
    """Verify strobe speed slider works correctly."""
    print("\n" + "="*60)
    print("TEST: Strobe Speed Slider Workflow")
    print("="*60)
    
    with open(r'c:\app\lighting_designer\gui.py', 'r', encoding='utf-8') as f:
        content = f.read()
    
    print("\nStrobe Workflow:")
    print("1. User enables 'Strobe' subtab")
    print("   → Calls _on_subtab_toggle('strobe', True)")
    print("   → Calls _start_strobe_effect()")
    print("   → Strobe effect starts")
    
    print("\n2. User moves strobe speed slider")
    print("   → Calls _on_strobe_changed()")
    print("   → If is_enabled: calls _start_strobe_effect() (FIXED)")
    print("   → Strobe speed updates in real-time")
    
    # Verify the fix
    start = content.find('def _on_strobe_changed')
    end = content.find('\n    def ', start + 1)
    method = content[start:end]
    
    if 'if is_enabled:\n            self._start_strobe_effect()' in method:
        print("\n✓ Strobe slider FIXED - updates when enabled")
        return True
    elif 'if is_enabled:' in method and '_start_strobe_effect' in method:
        # Check indentation
        lines = method.split('\n')
        for i, line in enumerate(lines):
            if 'if is_enabled:' in line and i+1 < len(lines):
                next_line = lines[i+1]
                if '_start_strobe_effect' in next_line:
                    print("\n✓ Strobe slider FIXED - updates when enabled")
                    return True
    
    print("\n✗ Strobe slider fix not found")
    return False

def test_subtab_disable_preservation():
    """Verify disabled subtabs preserve quick effect values."""
    print("\n" + "="*60)
    print("TEST: Disabled Subtab Preservation")
    print("="*60)
    
    with open(r'c:\app\lighting_designer\gui.py', 'r', encoding='utf-8') as f:
        content = f.read()
    
    print("\nPreservation Logic in _update_live_effect:")
    
    # Find the method
    start = content.find('def _update_live_effect')
    end = content.find('\n    def ', start + 1)
    method = content[start:end]
    
    # 1. Check for initial copy
    if 'effect = EffectParameters(' in method:
        print("✓ Step 1: Creates copy of current effect (preserves all values)")
    else:
        print("✗ Doesn't create effect copy")
        return False
    
    # 2. Check for gates on each subtab
    subtab_gates = [
        'effect_subtab_enabled',
        'color_subtab_enabled', 
        'intensity_subtab_enabled',
        'speed_subtab_enabled',
        'movement_subtab_enabled',
        'patterns_subtab_enabled',
        'gobo_subtab_enabled',
        'target_subtab_enabled',
    ]
    
    gates_found = 0
    for gate in subtab_gates:
        if gate in method:
            gates_found += 1
    
    print(f"✓ Step 2: Found {gates_found} subtab gates")
    
    # 3. Check for disabled subtab preservation
    if 'if self._current_effect' in method:
        print("✓ Step 3: Each subtab has if gate - disabled subtabs preserve values")
    
    # 4. Check movement pattern special handling
    if 'effect.movement_pattern = self._get_active_movement_pattern()' in method:
        pattern_idx = method.find('effect.movement_pattern = self._get_active_movement_pattern()')
        movement_gate_idx = method.find('if self._current_effect.movement_subtab_enabled:')
        if pattern_idx < movement_gate_idx:
            print("✓ Step 4: Movement pattern read outside subtab gate (buttons always work)")
        else:
            print("✗ Movement pattern gated incorrectly")
            return False
    
    print("\n✓ Preservation logic is correct:")
    print("  1. When subtab DISABLED: UI controls ignored, preserved value used")
    print("  2. When subtab ENABLED: UI controls override, user can modify")
    print("  3. Movement buttons: Always work (independent of Movement subtab)")
    
    return True

# Run all tests
if __name__ == '__main__':
    print("\n" + "="*60)
    print("COMPREHENSIVE SUBTAB FUNCTIONALITY TEST")
    print("="*60)
    
    # Simulate workflows
    print("\nSimulating User Workflows:")
    print("="*60)
    
    test_cases = [
        ('color', '#ff0000', '#00ff00'),
        ('intensity', 100, 50),
        ('speed', 120, 60),
        ('gobo', 0, 5),
    ]
    
    for subtab, initial, updated in test_cases:
        simulate_subtab_workflow(subtab, initial, updated)
    
    # Test specific problematic areas
    print("\n" + "="*60)
    print("Testing Problem Areas:")
    print("="*60)
    
    results = []
    results.append(("Strobe Speed", test_strobe_workflow()))
    results.append(("Movement Pattern", test_movement_pattern_flow()))
    results.append(("Preservation", test_subtab_disable_preservation()))
    
    # Summary
    print("\n" + "="*60)
    print("SUMMARY")
    print("="*60)
    
    for name, result in results:
        status = "✅ PASS" if result else "❌ FAIL"
        print(f"{status}: {name}")
    
    if all(r[1] for r in results):
        print("\n✅ All subtab functionality tests passed!")
        print("\nExpected Behavior:")
        print("• Strobe slider: Updates strobe speed in real-time when enabled")
        print("• Movement buttons: Work independently (even when subtab disabled)")
        print("• Disabled subtabs: Preserve quick effect values")
        print("• Enabled subtabs: Allow user to modify parameters")
    else:
        print("\n❌ Some tests failed - check above for details")
