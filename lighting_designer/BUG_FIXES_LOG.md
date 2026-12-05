# Lighting Designer Bug Fixes Log

## Session: January 13, 2026

### Issues Fixed Today

---

#### 1. Strobe Effect Not Working
**Problem:** Strobe button wasn't triggering actual strobe effect
**Root Cause:** Was using manual QTimer instead of effect engine's built-in strobe effect type
**Fix:** Changed `_start_strobe_effect()` to create EffectParameters with `effect_type='strobe'` and pass to effect engine
**File:** `gui.py` - `_start_strobe_effect()`, `_stop_strobe_effect()`

---

#### 2. Intensity Slider Breaking Strobe
**Problem:** Moving intensity slider would stop/break strobe effect
**Root Cause:** `_on_refine_param_changed()` was being called and recreating the effect
**Fix:** Added guard in `_on_intensity_changed()` to check if strobe is active and only update intensity without restarting
**File:** `gui.py` - `_on_intensity_changed()`

---

#### 3. Movement Patterns Causing Dimmer Chase on Static Fixtures
**Problem:** Strobe/static fixtures were doing intensity chase when movement was active on movers
**Root Cause:** Effect engine was applying intensity chase to ALL fixtures, not just movers
**Fix:** Separated movers from static fixtures in `_apply_movement()` - static fixtures get solid color, only movers animate
**File:** `effect_engine.py` - `_apply_movement()`

---

#### 4. Movement Patterns Causing Dimmer Chase on Moving Heads
**Problem:** Moving heads were flickering/chasing intensity when movement was active
**Root Cause:** `intensity_min` and `intensity_max` were different values, triggering intensity chase logic
**Fix:** In `_start_mover_movement()`, set `intensity_min = intensity_max = current_intensity` for constant brightness
**File:** `gui.py` - `_start_mover_movement()`

---

#### 5. Movement Pattern Buttons Not Showing Selected State
**Problem:** No visual feedback when a movement pattern was selected
**Fix:** Added green highlight styling to movement pattern buttons when checked
**File:** `gui.py` - movement button stylesheet

---

#### 6. Preset Not Saving Movement Pattern
**Problem:** Saving a preset with movement didn't save the movement_pattern field
**Root Cause:** `effect_type` was being read from combo box instead of checking active movement
**Fix:** Check if movement pattern is active and set `effect_type='movement'` when saving
**Files:** `gui.py` - `_save_refine_as_new_preset()`, `_update_refined_preset()`

---

#### 7. Preset Not Saving All Effect Fields
**Problem:** Missing fields like color_wheel_value, gobo_value, effect_channel_value, position_preset
**Fix:** Added these fields to preset save functions, reading from `_current_effect`
**Files:** `gui.py` - `_save_refine_as_new_preset()`, `_update_refined_preset()`

---

#### 8. Preset Saving Wrong Intensity Values for Movement
**Problem:** Saving preset with movement saved spinbox values (0-100 chase) instead of constant values
**Root Cause:** Was reading from UI spinboxes instead of the effect's actual intensity_min/max
**Fix:** When movement is active, read intensity_min/max from `_current_effect` instead of spinboxes
**Files:** `gui.py` - `_save_refine_as_new_preset()`, `_update_refined_preset()`

---

#### 9. Gobo Tab Error - fixture_groups Attribute
**Problem:** App crashed with `AttributeError: 'LightingDesignerWindow' object has no attribute 'fixture_groups'`
**Root Cause:** Used wrong attribute name - should be `self.project.groups`
**Fix:** Changed `self.fixture_groups` to `self.project.groups`
**File:** `gui.py` - `_populate_gobo_groups()`

---

#### 10. Sliders "Sticking" - Can't Drag Sliders
**Problem:** Fixture Offset and Move Speed sliders wouldn't respond to dragging
**Root Cause:** `TouchScrollArea` was intercepting all slider events for scroll gesture detection
**Fix:** Let sliders handle ALL their own events - added early return in `eventFilter()` for sliders
**File:** `gui.py` - `TouchScrollArea.eventFilter()`

---

#### 11. Quick Effect Color Lost When Starting Movement
**Problem:** Clicking Blue effect then Circle rotation made movers go white
**Root Cause:** `_start_mover_movement()` read from `palette_colors` which was empty, defaulting to white
**Fix:** Fall back to `_current_effect.color` when `palette_colors` is empty
**File:** `gui.py` - `_start_mover_movement()`

---

#### 12. Intensity Slider Stopping Effects (FIXED AGAIN)
**Problem:** Changing intensity slider stopped the running light effects / movement
**Root Cause #1:** `_update_live_effect()` was reading intensity_min/max from spinboxes, causing chase logic
**Root Cause #2:** `_update_live_effect()` was reading `effect_type` from combo box instead of checking if movement is active
**Fix:** 
1. When movement is active, set `intensity_min = intensity_max = current_intensity`
2. When movement is active, FORCE `effect_type = "movement"` instead of reading from combo box
**File:** `gui.py` - `_update_live_effect()`

---

### Enhancements Made Today

1. **Added Gobo Tab** - New tab in Refine area for selecting gobos on fixtures with gobo channels
2. **Alphabetized Refine Sub-tabs** - Tabs now in order: Color, Effect, Gobo, Intensity, Movers, Patterns, Position, Speed, Strobe, Target
3. **Added main() Entry Point** - Added `if __name__ == "__main__"` block to gui.py for easier launching

---

### Known Issues / TODO

1. **QFont warnings** - `QFont::setPointSize: Point size <= 0 (-1)` warnings appear on startup (cosmetic, doesn't affect functionality)
2. **Enable/Disable toggles per tab** - User requested toggle buttons on each Refine tab to easily enable/disable that aspect

---

#### 13. Gobo Tab Not Detecting Fixtures with Gobos
**Problem:** Gobo tab showed "No groups with gobos" even when fixtures have gobo channels
**Root Cause:** Code was checking `fixture.profile.channels` which doesn't exist - channels are in modes
**Fix:** Changed to use `fixture.mode.channels` (the `mode` property returns the correct mode)
**Files:** `gui.py` - `_populate_gobo_groups()`, `_on_gobo_group_changed()`, `_on_gobo_selected()`, `_apply_gobo_to_fixtures()`

---

### Key Code Patterns to Remember

- **Movement effects need constant brightness:** Always set `intensity_min = intensity_max` when movement is active
- **Preserve running effect color:** When starting new effect, check `_current_effect` for color if `palette_colors` is empty  
- **Don't interfere with strobe:** Always check `self._strobe_active` before modifying effects
- **Use project.groups:** Fixture groups are in `self.project.groups`, not `self.fixture_groups`
- **Let sliders handle events:** Don't filter slider events in TouchScrollArea
