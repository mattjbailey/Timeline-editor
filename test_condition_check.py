#!/usr/bin/env python3
"""
Test the exact condition check in update_effect
"""

print("Scenario: Effect is running with position cycling ALREADY enabled")
print("(e.g., from a previous effect), then user clicks movement pattern button")
print()

# Simulate the state
class MockEffect:
    def __init__(self, pattern="none", cycling=False):
        self.movement_pattern = pattern
        self.position_cycle_enabled = cycling
        self.effect_type = "static"
        self.target_groups = ["all"]

# Initial effect running: position cycling enabled, no movement
current_effect = MockEffect(pattern="none", cycling=True)
print(f"1. Current effect: movement='{current_effect.movement_pattern}', cycling={current_effect.position_cycle_enabled}")

# User clicks Circle button
# Button handler calls _update_live_effect()
# _update_live_effect() preserves position_cycle_enabled from current effect
new_effect = MockEffect(pattern="none", cycling=current_effect.position_cycle_enabled)
# Then reads UI controls for patterns subtab (if enabled)
# But in _update_live_effect, it reads from checkbox...
# Wait, does it PRESERVE the old value or read from checkbox?

# Let me re-check the code
print()
print("In _update_live_effect:")
print("  - Starts with copy of current_effect (preserves ALL values)")
print("  - Then in PATTERNS section:")
print("  - if patterns_subtab_enabled:")
print("  -     effect.position_cycle_enabled = checkbox.isChecked()")
print("  - But checkbox might NOT be checked when subtab is disabled!")
print()
print("AH! If patterns subtab is DISABLED:")
print("  - effect.position_cycle_enabled is NOT updated from checkbox")
print("  - So it stays as True (preserved from current effect)")
print()

# Simulate the update_effect check
old_position_cycle = current_effect.position_cycle_enabled  # True
new_position_cycle = new_effect.position_cycle_enabled  # Should be True (preserved)

print(f"2. In update_effect:")
print(f"   old_position_cycle={old_position_cycle}, new_position_cycle={new_position_cycle}")

if old_position_cycle != new_position_cycle:
    print(f"   → RESTART triggered")
else:
    print(f"   → NO RESTART (values are same)")
    print(f"   → Just update parameters in place")
    print(f"   → movement_pattern gets set to 'circle'")
    print()
    print("3. The running thread should pick up the new movement_pattern")
    print("   On next frame: has_movement becomes True")
    print("   On next frame: movers are detected")
    print("   On next frame: movement overlay is applied")
    print()
    print("   THIS SHOULD WORK!")

