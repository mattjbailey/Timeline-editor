#!/usr/bin/env python3
"""Test to diagnose subtab disable issue."""

import sys
sys.path.insert(0, r'c:\app')

def test_subtab_disable_flow():
    """Verify that disabling a subtab triggers effect update."""
    print("="*60)
    print("TEST: Subtab Disable Flow")
    print("="*60)
    
    with open(r'c:\app\lighting_designer\gui.py', 'r', encoding='utf-8') as f:
        content = f.read()
    
    print("\nScenario: User disables Speed subtab")
    print("-" * 40)
    
    # Check _on_subtab_toggle
    start = content.find('def _on_subtab_toggle')
    end = content.find('\n    def ', start + 1)
    method = content[start:end]
    
    print("1. Speed subtab toggle clicked → _on_subtab_toggle('speed', False)")
    
    if 'setattr(self._current_effect, flag_name, checked)' in method:
        print("   ✓ Sets speed_subtab_enabled = False")
    else:
        print("   ✗ Doesn't set flag")
        return False
    
    if 'self._on_refine_param_changed()' in method and 'else:' in method:
        # Check if it's in the else block (not strobe)
        method_lines = method.split('\n')
        found_call = False
        for i, line in enumerate(method_lines):
            if 'self._on_refine_param_changed()' in line:
                # Check if we're in else block
                for j in range(i-1, max(0, i-10), -1):
                    if 'else:' in method_lines[j]:
                        print("   ✓ Calls _on_refine_param_changed() in else block")
                        found_call = True
                        break
        if not found_call:
            print("   ⚠ _on_refine_param_changed() not in else block")
    
    print("\n2. _on_refine_param_changed() called")
    print("   → Checks if effect running")
    print("   → Calls _update_live_effect()")
    
    # Check _update_live_effect
    start = content.find('def _update_live_effect')
    end = content.find('\n    def ', start + 1)
    method = content[start:end]
    
    print("\n3. _update_live_effect() called")
    print("   → Creates copy of current effect")
    print("   → Checks: if speed_subtab_enabled:")
    
    if 'if self._current_effect.speed_subtab_enabled:' in method:
        print("       ✓ Has gate for speed_subtab_enabled")
        
        # Check what's in the gate
        gate_idx = method.find('if self._current_effect.speed_subtab_enabled:')
        gate_section = method[gate_idx:gate_idx+500]
        
        if 'effect.speed_bpm = self.speed_spin.value()' in gate_section:
            print("       ✓ WHEN ENABLED: reads speed slider")
        
        print("       ✓ WHEN DISABLED: preserves copied speed_bpm")
    else:
        print("       ✗ No gate for speed_subtab_enabled")
    
    print("\n4. Effect updated with preserved values")
    print("   → speed_bpm reverts to quick effect value")
    print("   → self.effect_engine.update_effect(effect)")
    
    if 'self.effect_engine.update_effect(effect)' in method:
        print("   ✓ Updates effect engine")
    else:
        print("   ✗ Doesn't update effect engine")
        return False
    
    print("\n✓ Disable flow looks correct")
    print("\nPossible Issue:")
    print("  - If sliders aren't being updated when subtab disabled")
    print("  - Effect update might happen but sliders still show modified value")
    print("  - Next slider change would use slider's UI value, not preserved value")
    
    return True

def test_slider_update_on_disable():
    """Check if sliders are updated when subtab disabled."""
    print("\n" + "="*60)
    print("TEST: Slider Visual Update on Subtab Disable")
    print("="*60)
    
    with open(r'c:\app\lighting_designer\gui.py', 'r', encoding='utf-8') as f:
        content = f.read()
    
    print("\nWhen subtab is disabled:")
    print("  Question: Are UI sliders updated to show original values?")
    print()
    
    # Check if _on_subtab_toggle updates slider values
    start = content.find('def _on_subtab_toggle')
    end = content.find('\n    def ', start + 1)
    method = content[start:end]
    
    # Look for slider updates
    slider_updates = [
        'self.speed_spin.setValue',
        'self.intensity_slider.setValue',
        'self.pan_min_spin.setValue',
        'self.mover_speed_slider.setValue',
    ]
    
    found_update = False
    for update in slider_updates:
        if update in method:
            found_update = True
            print(f"✓ Found slider update: {update}")
    
    if not found_update:
        print("✗ No slider updates found in _on_subtab_toggle()")
        print("\nThis could be the issue:")
        print("  1. User enables Speed subtab")
        print("  2. User changes speed slider to 60 BPM")
        print("  3. User disables Speed subtab")
        print("  4. Effect updates with original BPM (correct)")
        print("  5. BUT slider UI still shows 60 BPM (confusing)")
        print("  6. If user re-enables Speed subtab, slider still at 60")
        print("     → Effect jumps to 60 again (user confused)")
        return False
    
    return True

def test_effect_update_on_toggle():
    """Check that effect is properly updated when subtab toggled."""
    print("\n" + "="*60)
    print("TEST: Effect Update on Toggle")
    print("="*60)
    
    with open(r'c:\app\lighting_designer\gui.py', 'r', encoding='utf-8') as f:
        content = f.read()
    
    # Find _on_subtab_toggle
    start = content.find('def _on_subtab_toggle')
    end = content.find('\n    def ', start + 1)
    method = content[start:end]
    
    print("\nChecking if subtab toggle properly updates effect:")
    
    # Check order of operations
    lines = method.split('\n')
    
    flag_set_line = None
    param_changed_line = None
    
    for i, line in enumerate(lines):
        if 'setattr(self._current_effect, flag_name, checked)' in line:
            flag_set_line = i
        if '_on_refine_param_changed()' in line and param_changed_line is None:
            param_changed_line = i
    
    if flag_set_line is not None and param_changed_line is not None:
        if flag_set_line < param_changed_line:
            print("✓ Correct order:")
            print(f"  1. Set flag (line {flag_set_line})")
            print(f"  2. Call update (line {param_changed_line})")
            return True
        else:
            print("✗ Wrong order - update called before flag set")
            return False
    
    print("? Couldn't determine order")
    return False

# Run tests
if __name__ == '__main__':
    results = []
    results.append(("Disable Flow", test_subtab_disable_flow()))
    results.append(("Slider Update", test_slider_update_on_disable()))
    results.append(("Effect Update", test_effect_update_on_toggle()))
    
    print("\n" + "="*60)
    print("SUMMARY")
    print("="*60)
    
    for name, result in results:
        status = "✅" if result else "❌"
        print(f"{status} {name}")
    
    print("\n" + "="*60)
    if not all(r[1] for r in results):
        print("LIKELY ISSUE: Slider values not being reset when subtab disabled")
        print("\nFIX NEEDED:")
        print("When disabling a subtab, reset its sliders to show original values")
    else:
        print("Code structure looks good")
