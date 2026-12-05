═════════════════════════════════════════════════════════════════════════════════
FIXED: JERKING & STOP BUTTON ISSUES
═════════════════════════════════════════════════════════════════════════════════

ISSUES REPORTED:
────────────────

1. "lights start jerking around" when toggling Movement subtab OFF
2. "Stop movement" button stops ALL effects, not just movement


ROOT CAUSE:
───────────

**Issue #1 - Jerking when disabling subtab:**
- Movement subtab toggle called `_update_live_effect()`
- `_update_live_effect()` unconditionally cleared `movement_pattern` when buttons unchecked
- Effect loop saw movement_pattern = None, disabled movement overlay
- Pan/tilt values snapped to defaults or stopped updating
- This caused jerking/twitching as the animation stopped abruptly

**Issue #2 - Stop button stopped all effects:**
- Stop Movement button called `effect_engine.stop_effect()`
- This killed the entire effect thread (including color/intensity)
- User lost color effects when just trying to stop movement


THE FIX:
────────

**Fix #1 - Preserve movement when subtab disabled (gui.py line 14701):**
```python
# OLD: Always read button state
effect.movement_pattern = self._get_active_movement_pattern()

# NEW: Only update pattern if subtab is ENABLED
if self._current_effect.movement_subtab_enabled:
    effect.movement_pattern = self._get_active_movement_pattern()
    # Also read pan/tilt ranges
else:
    # Subtab disabled - preserve everything, don't change movement_pattern
    pass  # Keep current movement running smoothly
```

This prevents movement_pattern from being cleared when the subtab is disabled.

**Fix #2 - Stop button now disables movement only (gui.py line 14104):**
```python
# OLD: Called stop_effect() which stopped everything
self.effect_engine.stop_effect(blackout=False, send_home=True)

# NEW: Just clear the movement_pattern, let effect keep running
self._current_effect.movement_pattern = None
self._update_live_effect()
```

This disables the movement overlay while keeping color/intensity running.

**Fix #3 - Movement button updates existing effect (gui.py line 14081):**
```python
# OLD: Always called _start_mover_movement() which recreated effect

# NEW: Check if effect already running
if self.effect_engine.is_running() and self._current_effect:
    # Update current effect with new pattern
    self._current_effect.movement_pattern = pattern
    self._update_live_effect()
else:
    # No effect running - start new one
    self._start_mover_movement(movement_key)
```

This lets you switch between movement patterns smoothly without restarting.


WHAT THIS FIXES:
─────────────────

✓ NO MORE JERKING when disabling Movement subtab
✓ Movement continues smoothly while toggling subtab on/off
✓ Stop Movement button disables animation but keeps effect running
✓ Switching movement patterns no longer stops color effects
✓ Pan/tilt positions preserved during subtab toggle


BEHAVIOR AFTER FIX:
───────────────────

Scenario 1: Disable Movement subtab
- Before: Lights jerk as animation stops abruptly
- After: Movement smoothly continues, pan/tilt values preserved

Scenario 2: Click Stop Movement button
- Before: All effects stop (color, strobe, etc.)
- After: Only movement stops, color/intensity continue

Scenario 3: Switch between patterns (e.g., Sweep → Circle)
- Before: Could lose color effect if started new movement
- After: Color continues, just pattern changes


FILES MODIFIED:
────────────────

✓ lighting_designer/gui.py:
   - Line 14081-14130: Enhanced button handler to update effect
   - Line 14104-14122: Stop button now disables movement, not entire effect
   - Line 14701-14715: Movement subtab logic preserves pattern when disabled


═════════════════════════════════════════════════════════════════════════════════
