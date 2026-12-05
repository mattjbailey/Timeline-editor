#!/usr/bin/env python3
"""
End-to-End Workflow Test - Simulates actual user interactions with the fixes.

Workflows tested:
1. Select quick effect with gobo 0 (open) → Enable gobo subtab → Select gobo 5 → Disable gobo → Verify gobo returns to 0
2. Select quick effect with speed 60 → Enable speed subtab → Change to 120 → Disable → Verify returns to 60
3. Select quick effect with movement pattern → Verify pattern applies → Change pattern → Verify change applies
4. Select quick effect → Modify multiple subtabs → Disable all → Verify all return to original values
5. Test that enabled subtabs continue to work while others are disabled
"""

import sys
import copy
from dataclasses import dataclass, field
from typing import List, Dict, Callable

@dataclass
class EffectParameters:
    """Mock effect parameters."""
    effect_type: str = "static"
    color: str = "#ffffff"
    intensity: int = 100
    intensity_min: int = 0
    intensity_max: int = 100
    speed_bpm: int = 60
    direction: str = "forward"
    movement_pattern: str = ""
    gobo_value: int = 0
    pan_min: int = 0
    pan_max: int = 255
    tilt_min: int = 0
    tilt_max: int = 255
    color_subtab_enabled: bool = False
    effect_subtab_enabled: bool = False
    speed_subtab_enabled: bool = False
    movement_subtab_enabled: bool = False
    gobo_subtab_enabled: bool = False
    intensity_subtab_enabled: bool = False

class MockEffectEngine:
    """Mock effect engine for testing."""
    def __init__(self):
        self.current_effect = None
        self.running = False
        self.updates = []
    
    def start_effect(self, effect: EffectParameters):
        """Start an effect."""
        self.current_effect = copy.deepcopy(effect)
        self.running = True
        self.updates.append(('start', self.current_effect))
        print(f"  [EffectEngine] Started: {effect.effect_type}, gobo={effect.gobo_value}, speed={effect.speed_bpm}, pattern={effect.movement_pattern}")
    
    def update_effect(self, effect: EffectParameters):
        """Update current effect."""
        if self.running:
            self.current_effect = copy.deepcopy(effect)
            self.updates.append(('update', self.current_effect))
            print(f"  [EffectEngine] Updated: gobo={effect.gobo_value}, speed={effect.speed_bpm}, pattern={effect.movement_pattern}")
    
    def is_running(self) -> bool:
        """Check if effect is running."""
        return self.running

class SimulatedLightingDesigner:
    """Simplified simulation of the lighting designer."""
    
    def __init__(self):
        self.effect_engine = MockEffectEngine()
        self._current_effect = None
        self._original_effect = None
        self.ui_values = {
            'gobo': 0,
            'speed_bpm': 60,
            'direction': 'forward',
            'pan_min': 0,
            'pan_max': 255,
            'tilt_min': 0,
            'tilt_max': 255,
            'intensity': 100,
            'intensity_min': 0,
            'intensity_max': 100,
        }
    
    def _quick_effect(self, effect: EffectParameters):
        """Simulate quick effect selection with fix."""
        print(f"\n[SELECT QUICK EFFECT] {effect.effect_type.upper()}")
        print(f"  Original values: gobo={effect.gobo_value}, speed={effect.speed_bpm}, pattern={effect.movement_pattern}")
        
        # Fix: Store original effect
        self._original_effect = copy.deepcopy(effect)
        self._current_effect = effect
        
        # Reset subtabs
        self._current_effect.color_subtab_enabled = False
        self._current_effect.effect_subtab_enabled = False
        self._current_effect.speed_subtab_enabled = False
        self._current_effect.movement_subtab_enabled = False
        self._current_effect.gobo_subtab_enabled = False
        self._current_effect.intensity_subtab_enabled = False
        
        # Start effect
        self.effect_engine.start_effect(effect)
        
        # Sync UI to effect
        self.ui_values = {
            'gobo': effect.gobo_value,
            'speed_bpm': effect.speed_bpm,
            'direction': effect.direction,
            'pan_min': effect.pan_min,
            'pan_max': effect.pan_max,
            'tilt_min': effect.tilt_min,
            'tilt_max': effect.tilt_max,
            'intensity': effect.intensity,
            'intensity_min': effect.intensity_min,
            'intensity_max': effect.intensity_max,
        }
    
    def enable_subtab(self, subtab_name: str):
        """Enable a subtab."""
        print(f"\n[ENABLE SUBTAB] {subtab_name}")
        setattr(self._current_effect, f"{subtab_name}_subtab_enabled", True)
    
    def disable_subtab(self, subtab_name: str):
        """Disable a subtab with fix."""
        print(f"\n[DISABLE SUBTAB] {subtab_name}")
        setattr(self._current_effect, f"{subtab_name}_subtab_enabled", False)
        
        # Fix: Reset sliders to original values
        if subtab_name == 'gobo':
            self.ui_values['gobo'] = self._original_effect.gobo_value
        elif subtab_name == 'speed':
            self.ui_values['speed_bpm'] = self._original_effect.speed_bpm
            self.ui_values['direction'] = self._original_effect.direction
        elif subtab_name == 'movement':
            self.ui_values['pan_min'] = self._original_effect.pan_min
            self.ui_values['pan_max'] = self._original_effect.pan_max
            self.ui_values['tilt_min'] = self._original_effect.tilt_min
            self.ui_values['tilt_max'] = self._original_effect.tilt_max
        elif subtab_name == 'intensity':
            self.ui_values['intensity'] = self._original_effect.intensity
            self.ui_values['intensity_min'] = self._original_effect.intensity_min
            self.ui_values['intensity_max'] = self._original_effect.intensity_max
        
        # Update effect with original values
        self._update_live_effect()
    
    def set_ui_value(self, control_name: str, value):
        """Set a UI control value."""
        print(f"  [UI] Set {control_name} = {value}")
        self.ui_values[control_name] = value
    
    def _update_live_effect(self):
        """Update live effect with fix for preserving original values."""
        # Start with copy of current effect
        effect = copy.deepcopy(self._current_effect)
        
        # Apply fix: When subtab disabled, restore from original
        if not self._current_effect.gobo_subtab_enabled and self._original_effect:
            effect.gobo_value = self._original_effect.gobo_value
        elif self._current_effect.gobo_subtab_enabled:
            effect.gobo_value = self.ui_values['gobo']
        
        if not self._current_effect.speed_subtab_enabled and self._original_effect:
            effect.speed_bpm = self._original_effect.speed_bpm
            effect.direction = self._original_effect.direction
        elif self._current_effect.speed_subtab_enabled:
            effect.speed_bpm = self.ui_values['speed_bpm']
            effect.direction = self.ui_values['direction']
        
        if not self._current_effect.movement_subtab_enabled and self._original_effect:
            effect.pan_min = self._original_effect.pan_min
            effect.pan_max = self._original_effect.pan_max
            effect.tilt_min = self._original_effect.tilt_min
            effect.tilt_max = self._original_effect.tilt_max
        elif self._current_effect.movement_subtab_enabled:
            effect.pan_min = self.ui_values['pan_min']
            effect.pan_max = self.ui_values['pan_max']
            effect.tilt_min = self.ui_values['tilt_min']
            effect.tilt_max = self.ui_values['tilt_max']
        
        if not self._current_effect.intensity_subtab_enabled and self._original_effect:
            effect.intensity = self._original_effect.intensity
            effect.intensity_min = self._original_effect.intensity_min
            effect.intensity_max = self._original_effect.intensity_max
        elif self._current_effect.intensity_subtab_enabled:
            effect.intensity = self.ui_values['intensity']
            effect.intensity_min = self.ui_values['intensity_min']
            effect.intensity_max = self.ui_values['intensity_max']
        
        self._current_effect = effect
        self.effect_engine.update_effect(effect)

def workflow_1_gobo():
    """Workflow 1: Gobo enable/disable cycle."""
    print("\n" + "="*70)
    print("WORKFLOW 1: Gobo Enable/Disable with Return to Open")
    print("="*70)
    
    gui = SimulatedLightingDesigner()
    
    # Select quick effect with gobo 0 (open)
    quick_effect = EffectParameters(
        effect_type="static",
        gobo_value=0,  # Open
        color="#ff0000"
    )
    gui._quick_effect(quick_effect)
    
    # Enable gobo subtab
    gui.enable_subtab('gobo')
    print(f"  UI gobo slider: {gui.ui_values['gobo']}")
    
    # User selects gobo 5
    gui.set_ui_value('gobo', 5)
    gui._update_live_effect()
    assert gui.effect_engine.current_effect.gobo_value == 5, "Gobo should be 5"
    print(f"  ✓ Gobo set to 5")
    
    # Disable gobo subtab
    gui.disable_subtab('gobo')
    print(f"  UI gobo slider: {gui.ui_values['gobo']}")
    assert gui.ui_values['gobo'] == 0, "UI slider should reset to 0"
    assert gui.effect_engine.current_effect.gobo_value == 0, "Effect should have gobo_value=0"
    print(f"  ✓ Gobo returned to 0 (open)")
    
    return True

def workflow_2_speed():
    """Workflow 2: Speed enable/disable cycle."""
    print("\n" + "="*70)
    print("WORKFLOW 2: Speed Enable/Disable with Return to Original")
    print("="*70)
    
    gui = SimulatedLightingDesigner()
    
    # Select quick effect with speed 60
    quick_effect = EffectParameters(
        effect_type="pulse",
        speed_bpm=60,
        direction="forward"
    )
    gui._quick_effect(quick_effect)
    
    # Enable speed subtab
    gui.enable_subtab('speed')
    print(f"  UI speed: {gui.ui_values['speed_bpm']} BPM, direction: {gui.ui_values['direction']}")
    
    # User changes speed to 120
    gui.set_ui_value('speed_bpm', 120)
    gui.set_ui_value('direction', 'reverse')
    gui._update_live_effect()
    assert gui.effect_engine.current_effect.speed_bpm == 120, "Speed should be 120"
    assert gui.effect_engine.current_effect.direction == 'reverse', "Direction should be reverse"
    print(f"  ✓ Speed changed to 120 BPM, direction: reverse")
    
    # Disable speed subtab
    gui.disable_subtab('speed')
    print(f"  UI speed: {gui.ui_values['speed_bpm']} BPM, direction: {gui.ui_values['direction']}")
    assert gui.ui_values['speed_bpm'] == 60, "UI speed should reset to 60"
    assert gui.effect_engine.current_effect.speed_bpm == 60, "Effect speed should return to 60"
    assert gui.effect_engine.current_effect.direction == 'forward', "Direction should return to forward"
    print(f"  ✓ Speed returned to 60 BPM, direction: forward")
    
    return True

def workflow_3_movement():
    """Workflow 3: Movement pattern changes."""
    print("\n" + "="*70)
    print("WORKFLOW 3: Movement Pattern Changes")
    print("="*70)
    
    gui = SimulatedLightingDesigner()
    
    # Select quick effect with movement sweep
    quick_effect = EffectParameters(
        effect_type="movement",
        movement_pattern="sweep",
        pan_min=40,
        pan_max=215
    )
    gui._quick_effect(quick_effect)
    
    # Enable movement subtab
    gui.enable_subtab('movement')
    print(f"  Movement pattern: {gui._current_effect.movement_pattern}")
    print(f"  Pan range: {gui.ui_values['pan_min']}-{gui.ui_values['pan_max']}")
    
    # Change pan ranges
    gui.set_ui_value('pan_min', 60)
    gui.set_ui_value('pan_max', 195)
    gui._update_live_effect()
    assert gui.effect_engine.current_effect.pan_min == 60, "Pan min should be 60"
    assert gui.effect_engine.current_effect.pan_max == 195, "Pan max should be 195"
    print(f"  ✓ Pan ranges changed to 60-195")
    
    # Disable movement subtab
    gui.disable_subtab('movement')
    print(f"  Pan range: {gui.ui_values['pan_min']}-{gui.ui_values['pan_max']}")
    assert gui.ui_values['pan_min'] == 40, "UI pan_min should reset to 40"
    assert gui.effect_engine.current_effect.pan_min == 40, "Effect pan_min should return to 40"
    assert gui.effect_engine.current_effect.pan_max == 215, "Effect pan_max should return to 215"
    print(f"  ✓ Pan ranges returned to 40-215")
    
    return True

def workflow_4_multi_subtab():
    """Workflow 4: Multiple subtabs enabled then all disabled."""
    print("\n" + "="*70)
    print("WORKFLOW 4: Multiple Subtabs Enabled/Disabled")
    print("="*70)
    
    gui = SimulatedLightingDesigner()
    
    # Select quick effect
    quick_effect = EffectParameters(
        effect_type="pulse",
        gobo_value=0,
        speed_bpm=60,
        intensity=100
    )
    gui._quick_effect(quick_effect)
    
    # Enable multiple subtabs
    gui.enable_subtab('gobo')
    gui.enable_subtab('speed')
    gui.enable_subtab('intensity')
    print(f"  Enabled: gobo, speed, intensity")
    
    # Modify each
    gui.set_ui_value('gobo', 5)
    gui.set_ui_value('speed_bpm', 120)
    gui.set_ui_value('intensity', 50)
    gui._update_live_effect()
    assert gui.effect_engine.current_effect.gobo_value == 5, "Gobo should be 5"
    assert gui.effect_engine.current_effect.speed_bpm == 120, "Speed should be 120"
    assert gui.effect_engine.current_effect.intensity == 50, "Intensity should be 50"
    print(f"  ✓ All values changed")
    
    # Disable all
    gui.disable_subtab('gobo')
    gui.disable_subtab('speed')
    gui.disable_subtab('intensity')
    print(f"  Disabled all subtabs")
    
    # Verify all return to original
    assert gui.effect_engine.current_effect.gobo_value == 0, "Gobo should return to 0"
    assert gui.effect_engine.current_effect.speed_bpm == 60, "Speed should return to 60"
    assert gui.effect_engine.current_effect.intensity == 100, "Intensity should return to 100"
    print(f"  ✓ All values returned to original")
    
    return True

def workflow_5_mixed():
    """Workflow 5: One subtab enabled while others are disabled."""
    print("\n" + "="*70)
    print("WORKFLOW 5: Mixed Subtab States (Some Enabled, Some Disabled)")
    print("="*70)
    
    gui = SimulatedLightingDesigner()
    
    # Select quick effect
    quick_effect = EffectParameters(
        effect_type="pulse",
        gobo_value=0,
        speed_bpm=60,
        intensity=100
    )
    gui._quick_effect(quick_effect)
    
    # Enable only gobo
    gui.enable_subtab('gobo')
    print(f"  Enabled: gobo | Disabled: speed, intensity")
    
    # Change gobo (should affect effect)
    gui.set_ui_value('gobo', 5)
    gui._update_live_effect()
    assert gui.effect_engine.current_effect.gobo_value == 5, "Gobo should be 5"
    print(f"  ✓ Gobo changed to 5 (enabled subtab)")
    
    # Try to change speed (disabled, should not affect)
    print(f"  Attempting to change speed to 120 (disabled subtab)")
    old_speed = gui.effect_engine.current_effect.speed_bpm
    gui.set_ui_value('speed_bpm', 120)
    gui._update_live_effect()
    assert gui.effect_engine.current_effect.speed_bpm == 60, "Speed should remain 60 (disabled)"
    print(f"  ✓ Speed remained 60 (disabled subtab ignored)")
    
    # Enable speed, now it should change
    gui.enable_subtab('speed')
    gui.set_ui_value('speed_bpm', 120)
    gui._update_live_effect()
    assert gui.effect_engine.current_effect.speed_bpm == 120, "Speed should now be 120"
    print(f"  ✓ Speed changed to 120 (now enabled)")
    
    # Disable speed again, it returns to original
    gui.disable_subtab('speed')
    assert gui.effect_engine.current_effect.speed_bpm == 60, "Speed should return to 60"
    print(f"  ✓ Speed returned to 60 when disabled")
    
    return True

def main():
    """Run all workflows."""
    print("\n" + "="*70)
    print("END-TO-END WORKFLOW TESTS")
    print("="*70)
    
    workflows = [
        ("Gobo Enable/Disable", workflow_1_gobo),
        ("Speed Enable/Disable", workflow_2_speed),
        ("Movement Pattern", workflow_3_movement),
        ("Multiple Subtabs", workflow_4_multi_subtab),
        ("Mixed Subtab States", workflow_5_mixed),
    ]
    
    results = []
    for name, workflow_func in workflows:
        try:
            result = workflow_func()
            results.append((name, result))
            print(f"\n✓ {name}: PASS")
        except AssertionError as e:
            print(f"\n✗ {name}: FAIL - {e}")
            results.append((name, False))
        except Exception as e:
            print(f"\n✗ {name}: ERROR - {e}")
            results.append((name, False))
    
    # Summary
    print("\n" + "="*70)
    print("WORKFLOW TEST SUMMARY")
    print("="*70)
    
    passed = sum(1 for _, result in results if result)
    total = len(results)
    
    for name, result in results:
        status = "✓ PASS" if result else "✗ FAIL"
        print(f"{status}: {name}")
    
    print(f"\nTOTAL: {passed}/{total} workflows passed")
    print("="*70)
    
    return passed == total

if __name__ == "__main__":
    success = main()
    sys.exit(0 if success else 1)
