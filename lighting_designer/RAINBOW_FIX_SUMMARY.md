# Rainbow Effect White Color Fix

## Problem
When a rainbow preset is loaded and then the intensity slider is adjusted on the REFINE tab, all color mixing lights (RGB fixtures without color wheels) turn white instead of maintaining the rainbow colors.

## Root Cause Analysis
The issue occurs in the flow:
1. User loads "Rainbow" preset from REFINE dropdown
2. `_on_refine_preset_selected()` loads the preset and calls `_apply_manual_effect()`
3. Rainbow effect starts and displays correct rainbow colors
4. **User adjusts intensity slider**
5. `_on_intensity_changed()` → `_on_refine_param_changed()` → `_update_live_effect()`
6. `_update_live_effect()` creates a new EffectParameters with updated intensity
7. **The critical fix**: The color_palette must be preserved during this update

The root cause was that if the `palette_colors` array was somehow empty or not properly synced during the intensity update, the rainbow effect would fall back to default behavior (using white for RGB fixtures).

## Solution Implemented

### 1. GUI Enhancement (gui.py)
Added defensive code in `_update_live_effect()` method (around line 14217-14223):

```python
# CRITICAL FIX: When updating a rainbow effect, ALWAYS preserve the color_palette
# This prevents the effect from switching to a default single color when intensity changes
color_palette = self.palette_colors.copy() if self.palette_colors else []
if effect_type == "rainbow" and not color_palette:
    # Rainbow effect with no palette - preserve the running effect's palette
    color_palette = getattr(self._current_effect, 'color_palette', [])
    print(f"[_update_live_effect] Rainbow with empty palette, using running effect palette...")
```

This ensures:
- If `self.palette_colors` has colors, use them
- If `self.palette_colors` is empty BUT the running effect has a palette, preserve the running palette
- This handles edge cases where UI palette might not be synced properly

### 2. Enhanced Debug Logging
Added comprehensive debug output to trace the flow:

In `_on_refine_preset_selected()`:
```python
print(f"[_on_refine_preset_selected] self.palette_colors={self.palette_colors[:3] if self.palette_colors else 'EMPTY'}...")
```

In `_update_live_effect()`:
```python
print(f"[_update_live_effect] combo_effect_type='{combo_effect_type}', running_effect_type='{self._current_effect.effect_type}'")
print(f"[_update_live_effect] current palette_colors={self.palette_colors[:2] if self.palette_colors else 'EMPTY'}...")
print(f"[_update_live_effect] current effect palette={getattr(self._current_effect, 'color_palette', [])[:2] if getattr(self._current_effect, 'color_palette', []) else 'EMPTY'}...")
print(f"[_update_live_effect] Creating effect: effect_type={effect_type}, color_palette_len={len(effect.color_palette)}")
```

### 3. Effect Engine Verification
Verified that `effect_engine.py` `update_effect()` method correctly propagates `color_palette`:
- Line 711: `self._current_effect.color_palette = getattr(effect, 'color_palette', [])`
- This ensures the running effect's palette is always updated

## Testing
Created `test_rainbow_fix.py` to verify:
1. Color palette is preserved when intensity changes
2. Fallback to running effect's palette works when UI palette is empty

Both tests pass, confirming the fix is sound.

## Files Modified
- `lighting_designer/gui.py`:
  - `_on_refine_preset_selected()`: Added debug output (lines 12589-12591)
  - `_update_live_effect()`: Added color_palette preservation logic (lines 14197-14226)

## How It Works

### Before Adjustment
```
Preset Loaded
├─ effect_type: "rainbow"
├─ palette_colors: ["#ff0000", "#ffff00", "#00ff00", ...]
└─ Rainbow effect runs, all fixtures cycle through palette colors ✓
```

### When Intensity Slider Changes
```
Intensity Changed (50% → 75%)
├─ Old flow: Creates new EffectParameters, potentially loses palette_colors
├─ New flow: 
│  ├─ Checks if palette_colors exists → use it
│  ├─ If empty, use running_effect.color_palette → preserve it
│  └─ Creates updated EffectParameters with color_palette preserved
└─ Effect engine updates running effect with new palette ✓
```

## Debug Output Expected
When testing, you should see:
```
[_on_refine_preset_selected] Starting effect: type=rainbow
[_on_refine_preset_selected] self.palette_colors=['#ff0000', '#ffff00', '#00ff00']...
[_update_live_effect] combo_effect_type='rainbow', running_effect_type='rainbow'
[_update_live_effect] current palette_colors=['#ff0000', '#ffff00']...
[_update_live_effect] Creating effect: effect_type=rainbow, color_palette_len=6
[update_effect] Current running effect_type='rainbow'
[Effect] Updated parameters: color=<color>, intensity=75%, speed=120BPM...
```

If you see "palette_colors=EMPTY" in the debug output, the fallback logic will preserve the running effect's palette.

## Verification Steps
1. Open Lighting Designer app
2. Load a saved Rainbow preset from REFINE tab dropdown
3. Verify rainbow colors are displayed on fixtures
4. Adjust intensity slider to different values
5. Confirm color mixing lights MAINTAIN rainbow colors (not turn white)
6. Check console output for debug messages confirming palette preservation
