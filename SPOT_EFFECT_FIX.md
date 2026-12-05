# Spot Fixture Effect Channel Preservation Fix

## Problem
Spot fixtures (moving heads) were turning white and not running effects or using gobos when quick effect presets were applied. All effect channels, gobo channels, color wheel channels, and other special channels were being reset to 0 (off/open).

## Root Cause
Two issues in [effect_engine.py](lighting_designer/effect_engine.py):

1. **`apply_static()` function** (lines 582-666): When effect parameters like `effect_channel_value`, `gobo_value`, and `color_wheel_value` were not explicitly set (-1 or 0), the function was writing 0 to these channels instead of skipping them.

2. **`blackout()` function** (lines 1648-1661): When starting a new effect, `stop_effect()` calls `blackout()` which was zeroing ALL channels except pan/tilt. This included effect, gobo, color_wheel, prism, and macro channels that users had manually configured.

## Solution
Modified two functions in [effect_engine.py](lighting_designer/effect_engine.py):

### 1. Enhanced `apply_static()` to skip unspecified channels
Changed from writing 0 to skipping (using `continue`) for these channel types:
- **color_wheel**: Skip if `color_wheel_value < 0`
- **effect**: Skip if `effect_channel_value < 0`
- **gobo**: Skip if `gobo_value` is None or 0
- **macro/type/auto/program**: Skip if `macro` is None
- **prism**: Always skip to preserve manual settings
- **strobe**: Always skip (unless in strobe effect mode)
- **mode**: Always skip to preserve fixture mode

### 2. Enhanced `blackout()` to preserve special channels
Extended the skip list from just pan/tilt to include:
- pan, tilt, pan_fine, tilt_fine, pan_tilt_speed, pantilt_speed, pt_speed, speed
- **effect, gobo, color_wheel, prism** ← NEW
- **macro, type, auto, program, mode** ← NEW

## Behavior Changes

### Before Fix
When applying a quick effect (e.g., "White Static"):
1. `blackout()` set ALL channels to 0 except pan/tilt
2. Effect channel → 0 (no effects)
3. Gobo channel → 0 (open/no pattern)
4. Color wheel → 0 (white or first color)
5. Result: Boring white spot with no effects

### After Fix
When applying a quick effect:
1. `blackout()` preserves effect/gobo/color_wheel/prism/macro channels
2. `apply_static()` skips writing to channels not explicitly configured
3. Manual effect, gobo, and color wheel settings persist
4. Result: Spot maintains its effects/gobos while changing color/intensity

### Explicit Configuration Still Works
When a preset explicitly sets these values:
```python
effect = EffectParameters(
    effect_type="static",
    color="#ff0000",
    gobo_value=20,  # Explicitly set
    effect_channel_value=128  # Explicitly set
)
```
Those values WILL be applied as requested.

## Benefits
1. **Spot fixtures maintain their effect patterns** when adjusting colors
2. **Gobos persist** through color changes
3. **Color wheel positions preserved** when not explicitly changed
4. **Manual DMX control mixing** with presets now works seamlessly
5. **User workflow improved**: Set effects once, adjust colors freely

## Testing
Created [test_spot_effects.py](test_spot_effects.py) which verifies:
- Manual effect/gobo settings are preserved through static effect application
- Explicit gobo values are applied when specified
- Effect channels remain untouched when not configured

All tests pass successfully.

## Files Modified
- [lighting_designer/effect_engine.py](lighting_designer/effect_engine.py)
  - `apply_static()` method (lines ~582-666)
  - `blackout()` method (lines ~1648-1661)

## Backward Compatibility
This change is backward compatible:
- Existing presets with explicit gobo/effect values continue to work
- New behavior only affects presets that don't specify these channels
- No changes to public API or function signatures
