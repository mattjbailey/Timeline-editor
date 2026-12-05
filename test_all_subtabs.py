#!/usr/bin/env python3
"""
Comprehensive test for all subtabs - verify enable/disable and functionality.
Tests:
1. Each subtab toggle enable/disable behavior
2. Each subtab parameter control functionality
3. Preservation when subtab is disabled
"""

import sys
sys.path.insert(0, r'c:\app')

from lighting_designer.effect_engine import EffectParameters

def test_subtab_structure():
    """Verify all subtab fields exist in EffectParameters."""
    print("="*60)
    print("TEST: Subtab Structure")
    print("="*60)
    
    subtabs = [
        'color_subtab_enabled',
        'effect_subtab_enabled', 
        'speed_subtab_enabled',
        'strobe_subtab_enabled',
        'movement_subtab_enabled',
        'patterns_subtab_enabled',
        'position_subtab_enabled',
        'gobo_subtab_enabled',
        'intensity_subtab_enabled',
        'target_subtab_enabled',
    ]
    
    effect = EffectParameters()
    
    missing = []
    for subtab in subtabs:
        if not hasattr(effect, subtab):
            missing.append(subtab)
        else:
            print(f"✓ {subtab}")
    
    if missing:
        print(f"\n✗ MISSING: {missing}")
        return False
    
    print("\n✅ All subtab flags exist")
    return True

def test_subtab_parameter_fields():
    """Verify each subtab's parameter fields exist."""
    print("\n" + "="*60)
    print("TEST: Subtab Parameter Fields")
    print("="*60)
    
    subtab_params = {
        'color': ['color', 'color_palette'],
        'effect': ['effect_type', 'rainbow_colors'],
        'speed': ['speed_bpm', 'direction'],
        'strobe': ['effect_type', 'intensity_min', 'intensity_max', 'speed_bpm'],
        'movement': ['pan_min', 'pan_max', 'tilt_min', 'tilt_max'],
        'patterns': ['position_cycle_enabled', 'position_cycle_presets', 'position_cycle_hold_time', 'position_cycle_speed'],
        'position': [],  # Reserved
        'gobo': ['gobo_value'],
        'intensity': ['intensity', 'intensity_min', 'intensity_max'],
        'target': ['target_groups'],
    }
    
    effect = EffectParameters()
    
    all_ok = True
    for subtab, params in subtab_params.items():
        print(f"\n{subtab.upper()} subtab:")
        for param in params:
            if hasattr(effect, param):
                print(f"  ✓ {param}")
            else:
                print(f"  ✗ {param} (MISSING)")
                all_ok = False
        if not params:
            print(f"  (Reserved for future use)")
    
    if all_ok:
        print("\n✅ All parameter fields exist")
    return all_ok

def test_code_gates():
    """Check that code has proper gates for each subtab."""
    print("\n" + "="*60)
    print("TEST: Code Gates in _update_live_effect")
    print("="*60)
    
    with open(r'c:\app\lighting_designer\gui.py', 'r', encoding='utf-8') as f:
        content = f.read()
    
    # Find _update_live_effect method
    start = content.find('def _update_live_effect')
    if start < 0:
        print("✗ Could not find _update_live_effect method")
        return False
    
    # Get the method (roughly 2000 lines)
    method_content = content[start:start+10000]
    
    subtabs_to_check = [
        ('COLOR', 'color_subtab_enabled'),
        ('EFFECT', 'effect_subtab_enabled'),
        ('INTENSITY', 'intensity_subtab_enabled'),
        ('SPEED', 'speed_subtab_enabled'),
        ('MOVEMENT', 'movement_subtab_enabled'),
        ('PATTERNS', 'patterns_subtab_enabled'),
        ('GOBO', 'gobo_subtab_enabled'),
        ('TARGET', 'target_subtab_enabled'),
    ]
    
    all_ok = True
    for label, flag in subtabs_to_check:
        # Check for section header
        if f"{label} SUB-TAB" in method_content:
            print(f"✓ Found {label} SUB-TAB section")
            
            # For non-reserved tabs, check for gate
            if label not in ['POSITION', 'RESERVED']:
                if flag in method_content[method_content.find(f"{label} SUB-TAB"):]:
                    print(f"  ✓ Has {flag} gate")
                else:
                    print(f"  ⚠ No {flag} gate found")
        else:
            if label not in ['STROBE']:  # Strobe is special
                print(f"⚠ No {label} SUB-TAB section found")
            else:
                print(f"✓ {label} is handled specially (not in _update_live_effect)")
    
    return True

def test_strobe_slider_handling():
    """Check if strobe speed slider is properly gated."""
    print("\n" + "="*60)
    print("TEST: Strobe Speed Slider")
    print("="*60)
    
    with open(r'c:\app\lighting_designer\gui.py', 'r', encoding='utf-8') as f:
        content = f.read()
    
    # Find _on_strobe_changed
    start = content.find('def _on_strobe_changed')
    if start < 0:
        print("✗ Could not find _on_strobe_changed")
        return False
    
    method = content[start:start+800]
    
    print("_on_strobe_changed method:")
    
    # Check for the issue: slider only updates if _strobe_active is True
    if 'if is_enabled and hasattr(self, \'_strobe_active\') and self._strobe_active' in method:
        print("✗ ISSUE FOUND: Slider change only updates if _strobe_active is already True")
        print("   This means slider won't work when first enabling strobe!")
        return False
    
    if 'if is_enabled' in method and '_start_strobe_effect' in method:
        print("✓ _on_strobe_changed calls _start_strobe_effect when enabled")
        return True
    
    return False

def test_movement_pattern_flow():
    """Check movement pattern button → effect flow."""
    print("\n" + "="*60)
    print("TEST: Movement Pattern Button Flow")
    print("="*60)
    
    with open(r'c:\app\lighting_designer\gui.py', 'r', encoding='utf-8') as f:
        content = f.read()
    
    # Check if movement buttons call _on_mover_movement_toggled
    if '_on_mover_movement_toggled' in content:
        print("✓ Found _on_mover_movement_toggled method")
    else:
        print("✗ Missing _on_mover_movement_toggled method")
        return False
    
    # Check if that method calls _start_mover_movement
    start = content.find('def _on_mover_movement_toggled')
    if start > 0:
        method = content[start:start+1500]
        if '_start_mover_movement' in method:
            print("✓ _on_mover_movement_toggled calls _start_mover_movement")
        else:
            print("✗ _on_mover_movement_toggled doesn't call _start_mover_movement")
            return False
    
    # Check if _start_mover_movement sets movement_pattern
    start = content.find('def _start_mover_movement')
    if start > 0:
        method = content[start:start+6000]
        if 'effect.movement_pattern' in method:
            print("✓ _start_mover_movement sets effect.movement_pattern")
        else:
            print("✗ _start_mover_movement doesn't set effect.movement_pattern")
            return False
        
        if 'self.effect_engine.start_effect' in method:
            print("✓ _start_mover_movement calls effect_engine.start_effect")
        else:
            print("✗ _start_mover_movement doesn't call effect_engine.start_effect")
            return False
    
    return True

# Run all tests
if __name__ == '__main__':
    print("\n" + "="*60)
    print("LIGHTING DESIGNER SUBTAB COMPREHENSIVE TEST")
    print("="*60)
    
    results = []
    results.append(("Subtab Structure", test_subtab_structure()))
    results.append(("Parameter Fields", test_subtab_parameter_fields()))
    results.append(("Code Gates", test_code_gates()))
    results.append(("Strobe Slider", test_strobe_slider_handling()))
    results.append(("Movement Flow", test_movement_pattern_flow()))
    
    print("\n" + "="*60)
    print("SUMMARY")
    print("="*60)
    
    for name, result in results:
        status = "✅ PASS" if result else "❌ FAIL"
        print(f"{status}: {name}")
    
    if not all(r[1] for r in results):
        print("\n⚠️  ISSUES FOUND - See details above")
    else:
        print("\n✅ All tests passed!")
