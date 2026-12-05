# MIDI Fader Color Wheel Fix

## Problem
When triggering saved presets via MIDI faders, spot fixtures with color wheels were turning white instead of showing the preset's color.

## Root Cause
The HTP (Highest Takes Precedence) blending system used for fader-controlled effects was missing color wheel support. When a preset was triggered via MIDI fader:

1. The fader execution code calls `start_effect_htp()` for proper multi-effect blending
2. This eventually calls `_buffer_static()` to render the effect to a DMX buffer
3. `_buffer_static()` only wrote RGB channels, with NO logic for color wheel fixtures
4. Spot fixtures with color wheels don't use RGB - they use a single color wheel channel
5. Result: RGB channels stayed at 0,0,0 (black) or were ignored, color wheel stayed at position 0 (white)

## Solution
Enhanced `_buffer_static()` in [effect_engine.py](lighting_designer/effect_engine.py) to match the color wheel logic from `apply_static()`:

### Changes Made
1. **Detect color wheel fixtures**: Check if fixture has a `color_wheel` channel type
2. **Look up color wheel value**: If preset has a color but no explicit `color_wheel_value`, automatically find the closest matching color on the fixture's color wheel
3. **Skip RGB when using color wheel**: Don't write red/green/blue channels for fixtures with color wheels
4. **Write color wheel channel**: Set the color wheel to the appropriate DMX value

### Code Changes
Modified `_buffer_static()` method (lines ~1395-1469) in [effect_engine.py](lighting_designer/effect_engine.py):

```python
# Added color wheel detection and lookup logic
has_color_wheel = False
color_wheel_channel = None
for ch in mode.channels:
    if ch.type.lower() == 'color_wheel':
        has_color_wheel = True
        color_wheel_channel = ch
        break

# Determine color wheel value for this fixture
fixture_color_wheel_value = -1
if color_wheel_value >= 0:
    fixture_color_wheel_value = color_wheel_value
elif has_color_wheel and color_wheel_channel and color_wheel_channel.color_wheel_colors:
    fixture_color_wheel_value, matched_color_name = find_closest_color_wheel_value(
        effect.color, color_wheel_channel.color_wheel_colors
    )

# Skip RGB channels if using color wheel
elif ch_type == 'red':
    if has_color_wheel and fixture_color_wheel_value >= 0:
        continue
    value = int(r * intensity_scale)

# Write color wheel channel with looked-up value
elif ch_type == 'color_wheel':
    if fixture_color_wheel_value >= 0:
        value = fixture_color_wheel_value
    else:
        continue
```

## Behavior Changes

### Before Fix
When moving up a MIDI fader assigned to a red preset:
1. Fader triggers HTP effect with red color
2. `_buffer_static()` tries to write RGB (0, 0, 0) or RGB is ignored
3. Color wheel channel not written at all
4. Result: Spot shows white (default color wheel position 0)

### After Fix
When moving up a MIDI fader assigned to a red preset:
1. Fader triggers HTP effect with red color
2. `_buffer_static()` detects fixture has color wheel
3. Looks up closest color: Red → DMX value 32
4. Writes color wheel channel = 32
5. Result: Spot shows red as intended

## Testing
Created two tests:
- [test_preset_color_wheel.py](test_preset_color_wheel.py) - Tests regular preset execution
- [test_htp_color_wheel.py](test_htp_color_wheel.py) - Tests HTP/fader execution (the bug fix)

Both tests verify that presets with colors are correctly mapped to color wheel values.

## Files Modified
- [lighting_designer/effect_engine.py](lighting_designer/effect_engine.py)
  - `_buffer_static()` method (~lines 1395-1469)

## Related Fix
This fix complements the earlier fix for effect/gobo channel preservation ([SPOT_EFFECT_FIX.md](SPOT_EFFECT_FIX.md)). Together, these ensure:
1. Manual effect/gobo settings persist through color changes (first fix)
2. Preset colors are correctly applied to color wheel fixtures in both normal and HTP modes (this fix)

## Backward Compatibility
- Fully backward compatible
- Only affects HTP rendering path
- Regular `start_effect()` path already had correct color wheel logic
- No changes to public API or preset format
