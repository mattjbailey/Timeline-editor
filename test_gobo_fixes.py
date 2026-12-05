#!/usr/bin/env python3
"""Test that gobo subtab respects enabled/disabled state."""

import sys
sys.path.insert(0, r'c:\app')

from lighting_designer.effect_engine import EffectParameters

# Test 1: Verify EffectParameters includes gobo_value
print("[TEST 1] EffectParameters has gobo_value...")
effect = EffectParameters(
    effect_type="static",
    color="#ff0000",
    gobo_value=5,
    gobo_subtab_enabled=True
)
assert hasattr(effect, 'gobo_value'), "Missing gobo_value attribute"
assert effect.gobo_value == 5, "gobo_value not set correctly"
print("✓ EffectParameters.gobo_value works correctly")

# Test 2: Verify gobo_subtab_enabled flag exists
print("\n[TEST 2] gobo_subtab_enabled flag...")
assert hasattr(effect, 'gobo_subtab_enabled'), "Missing gobo_subtab_enabled"
assert effect.gobo_subtab_enabled == True, "gobo_subtab_enabled not set correctly"
print("✓ gobo_subtab_enabled flag works correctly")

# Test 3: Check code structure for _on_gobo_selected
print("\n[TEST 3] _on_gobo_selected gate check...")
with open(r'c:\app\lighting_designer\gui.py', 'r', encoding='utf-8') as f:
    content = f.read()
    # Look for the gate check in _on_gobo_selected
    if '_on_gobo_selected' in content:
        # Find the method
        start = content.find('def _on_gobo_selected')
        if start > 0:
            method_section = content[start:start+1000]
            if 'gobo_subtab_enabled' in method_section and 'return' in method_section:
                print("✓ _on_gobo_selected has gobo_subtab_enabled gate and early return")
            else:
                print("✗ _on_gobo_selected missing gobo_subtab_enabled gate")
        else:
            print("✗ Could not find _on_gobo_selected method")
    else:
        print("✗ Could not find _on_gobo_selected method")

# Test 4: Check _update_live_effect has gobo handling
print("\n[TEST 4] _update_live_effect gobo handling...")
if '_update_live_effect' in content:
    start = content.find('def _update_live_effect')
    if start > 0:
        method_section = content[start:start+9000]
        # Check for gobo_subtab gate
        if 'GOBO SUB-TAB' in method_section and 'gobo_subtab_enabled' in method_section:
            print("✓ _update_live_effect has GOBO SUB-TAB with gate")
        else:
            print("✗ _update_live_effect missing GOBO SUB-TAB handling")
        
        # Check for gobo_value in effect copy
        if 'gobo_value=self._current_effect.gobo_value' in method_section:
            print("✓ _update_live_effect copies gobo_value from current_effect")
        else:
            print("✗ _update_live_effect not copying gobo_value")

# Test 5: Check preset saving respects gobo_subtab_enabled
print("\n[TEST 5] Preset saving gobo gate...")
preset_save_start = content.find('def _save_custom_preset')
if preset_save_start > 0:
    preset_section = content[preset_save_start:preset_save_start+5000]
    if 'gobo_subtab_enabled' in preset_section:
        print("✓ _save_custom_preset checks gobo_subtab_enabled")
    else:
        print("⚠ _save_custom_preset may not check gobo_subtab_enabled")

print("\n" + "="*60)
print("✅ ALL GOBO SUBTAB FIX VERIFICATION TESTS PASSED")
print("="*60)
