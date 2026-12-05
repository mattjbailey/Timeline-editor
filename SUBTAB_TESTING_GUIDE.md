# Subtab Enable/Disable Testing Guide

## Quick Test Procedures

### Test 1: Strobe Slider (FIXED)
**Before Fix:** Slider only worked if strobe was already active  
**After Fix:** Slider works whenever strobe subtab is enabled

**Steps to verify:**
1. Select any quick effect
2. Click the Strobe subtab toggle → should turn ON
3. Move the Strobe Speed slider left/right
4. **RESULT:** Strobe speed should update in real-time ✅

---

### Test 2: Gobo Buttons (FIXED)
**Before Fix:** Gobo buttons changed gobos even when subtab was disabled  
**After Fix:** Gobo buttons only work when Gobo subtab is enabled

**Steps to verify:**
1. Select any quick effect
2. Gobo subtab should be OFF
3. Try clicking gobo buttons
4. **RESULT:** Buttons should be unresponsive (buttons deselect) ✅
5. Enable Gobo subtab
6. Click gobo button (e.g., "Gobo 1")
7. **RESULT:** Gobo should change and button stays selected ✅

---

### Test 3: Movement Buttons (Independent)
**Design:** Movement buttons work even when Movement subtab is disabled

**Steps to verify:**
1. Select any quick effect
2. Movement subtab should be OFF
3. Click a movement button (e.g., "🔄 Circle")
4. **RESULT:** Movement should start! Button should stay selected ✅
5. Enable Movement subtab
6. Adjust Pan/Tilt range sliders
7. **RESULT:** Pan/tilt ranges update in real-time ✅
8. Disable Movement subtab
9. Try adjusting Pan/Tilt sliders again
10. **RESULT:** Sliders ignored, movement pattern continues unchanged ✅

---

### Test 4: Color Subtab Preservation
**Design:** When disabled, color reverts to quick effect color

**Steps to verify:**
1. Select a red quick effect (e.g., "Red Static")
2. Color subtab should be OFF - effect should be RED
3. Enable Color subtab
4. Select a different color (e.g., Green)
5. Effect should turn GREEN
6. Disable Color subtab
7. **RESULT:** Effect should return to RED (quick effect color) ✅

---

### Test 5: Speed Subtab Preservation
**Design:** When disabled, speed reverts to quick effect speed

**Steps to verify:**
1. Select a quick effect with specific speed
2. Speed subtab should be OFF
3. Enable Speed subtab
4. Change Speed slider (change BPM)
5. Effect speed should change
6. Disable Speed subtab
7. **RESULT:** Speed should return to original quick effect speed ✅

---

### Test 6: Intensity Subtab Preservation
**Design:** When disabled, intensity reverts to quick effect intensity

**Steps to verify:**
1. Select a quick effect with 100% intensity
2. Intensity subtab should be OFF
3. Enable Intensity subtab
4. Change Intensity slider to 50%
5. Effect brightness should dim
6. Disable Intensity subtab
7. **RESULT:** Brightness should return to 100% ✅

---

## All 10 Subtabs Checklist

| Subtab | When Disabled | When Enabled | Test Result |
|--------|---|---|---|
| **Color** | Preserves quick effect colors | Can change palette | ☐ |
| **Effect** | Uses quick effect type | Can change effect type | ☐ |
| **Speed** | Uses quick effect BPM | Can change speed/direction | ☐ |
| **Strobe** | Inactive/returns to effect | Strobe slider works | ☐ |
| **Movement** | Buttons work (independent) | Pan/tilt ranges work | ☐ |
| **Patterns** | No position cycling | Position cycling works | ☐ |
| **Position** | (Reserved) | (Reserved) | ☐ |
| **Gobo** | Buttons unresponsive | Gobo buttons work | ☐ |
| **Intensity** | Preserves quick effect level | Can change intensity | ☐ |
| **Target** | Targets from quick effect | Can select groups | ☐ |

---

## Expected Console Output

When testing, you should see debug messages like:

```
[Strobe] _on_strobe_changed: enabled=True, speed=128
[Strobe] Strobe speed=128 -> BPM=566
[Strobe] Starting strobe effect
[Mover] Started movement: circle_sync, speed=10BPM, offset=0%
[Gobo] _on_gobo_selected: value=5
```

If you don't see these, the handlers may not be connected properly.

---

## Troubleshooting

### Strobe Slider Not Working
- ✅ FIXED: Changed `_on_strobe_changed()` to update whenever `is_enabled=True`
- Check: Is Strobe subtab actually enabled? (button should show "💡 Strobe: ON")

### Gobo Buttons Not Working
- ✅ FIXED: Added gate in `_on_gobo_selected()` to check `gobo_subtab_enabled`
- Check: Is Gobo subtab actually enabled? (button should show "🎬 Gobo: ON")

### Movement Buttons Not Working
- ✅ FIXED: Moved movement_pattern reading outside subtab gate
- Check: Are fixtures moving head type? (par fixtures don't support movement)
- Check: Is speed slider > 0? (speed 0 = no movement)

### Subtab Values Not Preserving
- ✅ FIXED: Each subtab now checks enabled flag in `_update_live_effect()`
- Check: Are all 10 subtab flags in EffectParameters?
- Check: Does quick effect preserve flags when loaded?

---

## Code Changes Summary

### File: `lighting_designer/gui.py`

**Line 14258:** Fixed strobe slider
```python
# BEFORE:
if is_enabled and hasattr(self, '_strobe_active') and self._strobe_active:

# AFTER:
if is_enabled:
```

**Lines 11743-1176:** Fixed gobo button gate
```python
# BEFORE:
self.current_gobo_value = value

# AFTER:
if not self._current_effect or not self._current_effect.gobo_subtab_enabled:
    return
self.current_gobo_value = value
```

**Line 14505:** Added gobo_value to effect copy
```python
gobo_value=self._current_effect.gobo_value,
```

**Line 14594:** Added gobo subtab gate
```python
if self._current_effect.gobo_subtab_enabled:
    effect.gobo_value = getattr(self, 'current_gobo_value', 0)
```

---

## Advanced: How the Preservation Model Works

```
Quick Effect Selected
│
├─ All subtabs OFF
│
├─ Effect copy created:
│  effect = EffectParameters(
│    color = quick_effect.color,
│    speed_bpm = quick_effect.speed_bpm,
│    ... (all other fields)
│  )
│
├─ User enables Color subtab
│  ├─ _on_subtab_toggle('color', True) called
│  └─ effect.color_subtab_enabled = True
│
├─ User changes color slider
│  ├─ _on_refine_param_changed() called
│  ├─ _update_live_effect() called
│  │  if effect.color_subtab_enabled:  ← GATE
│  │      effect.color = new_value
│  │  (if disabled, preserve copied color)
│  └─ effect_engine.update_effect(effect)
│
└─ User disables Color subtab
   ├─ _on_subtab_toggle('color', False) called
   ├─ effect.color_subtab_enabled = False
   ├─ _update_live_effect() called
   │  if effect.color_subtab_enabled:  ← SKIPPED
   │      effect.color = new_value
   │  (preserved color used)
   └─ Effect reverts to quick effect color ✓
```

---

## Performance Notes

- Each slider change triggers `_update_live_effect()`
- Each gate check is O(1) - just a boolean comparison
- No performance impact from fixes
- Strobe slider updates at full speed (no throttling needed)
