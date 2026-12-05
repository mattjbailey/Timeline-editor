# Fader Intensity Separation Fix - Complete

## Problem
When MIDI faders controlled presets, the spots' colors appeared wrong at low fader levels and only looked correct at maximum brightness. The fader was unintentionally affecting color saturation/intensity, when it should only control the dimmer channel (brightness).

### Specific Issues:
1. **RGB fixtures**: RGB values were being scaled by fader position (e.g., Red=127 at 50% instead of Red=255)
2. **Color wheel fixtures**: Though less visible, same underlying issue affected merging
3. **Root cause**: Double-scaling - both `_buffer_static()` and `_merge_loop()` were applying intensity scaling

## Technical Root Cause

The HTP (fader execution) path had TWO places applying intensity scaling:

1. **`_buffer_static()`** - Generated DMX buffer with intensity-scaled values:
   - RGB channels: `int(r * intensity_scale)` where `intensity_scale = effect.intensity / 100.0`
   - Dimmer: `int(255 * intensity_scale)`

2. **`_merge_loop()`** - Applied fader scaling to ALL buffered values:
   ```python
   scaled_value = int(value * active.fader_level)
   ```

This caused **double-scaling** for all channels. For example, at 25% fader:
- RGB Red in buffer: `255 * 0.25 = 63`
- Merge loop: `63 * 0.25 = 15` (double-scaled!)
- Dimmer in buffer: `255 * 0.25 = 63`
- Merge loop: `63 * 0.25 = 15` (double-scaled!)

## Solution

### Fix 1: Separate Color from Brightness (in `_buffer_static()`)

For RGB fixtures with dimmer channels, use FULL color values and let dimmer control brightness:

```python
# Check if fixture has a dimmer channel
has_dimmer = any(ch.type.lower() in ('dimmer', 'intensity', 'master', 'master dimmer') 
               for ch in mode.channels)

# RGB scaling strategy:
# - HAS dimmer → use full RGB values (rgb_scale = 1.0)
# - NO dimmer → scale RGB by intensity for brightness control
rgb_scale = 1.0 if has_dimmer else intensity_scale

# RGB channels
value = int(r * rgb_scale)  # Full 255 if has dimmer
```

### Fix 2: Dimmer at Full Value in Buffer

Output full dimmer value (255) from `_buffer_static()`, let merge loop apply fader scaling:

```python
if ch_type in ('dimmer', 'intensity', 'master', 'master dimmer'):
    value = 255  # Full value - merge loop will scale
```

### Fix 3: Selective Scaling in Merge Loop

Only apply fader scaling to dimmer channels in merge loop:

```python
for active in self._active_effects.values():
    for (uni, ch), (value, ch_type) in active.dmx_buffer.items():
        # Only scale dimmer channels by fader - RGB/color already correct
        if ch_type in ('dimmer', 'intensity', 'master', 'master dimmer'):
            scaled_value = int(value * active.fader_level)
        else:
            scaled_value = value  # Use as-is for RGB, color_wheel, etc.
```

## Result

Now the data flow works correctly:

**For RGB fixtures with dimmer:**
- Buffer: Dimmer=255, Red=255, Green=0, Blue=0
- At 25% fader: Dimmer=63, Red=255, Green=0, Blue=0
- At 50% fader: Dimmer=127, Red=255, Green=0, Blue=0
- At 100% fader: Dimmer=255, Red=255, Green=0, Blue=0

**Color stays constant (pure red), only brightness changes!**

**For color wheel fixtures:**
- Buffer: Dimmer=255, Color_Wheel=32 (RED position)
- At 25% fader: Dimmer=63, Color_Wheel=32
- At 50% fader: Dimmer=127, Color_Wheel=32
- At 100% fader: Dimmer=255, Color_Wheel=32

**Color wheel position stays constant, only brightness changes!**

**For RGB fixtures WITHOUT dimmer:**
- Buffer: Red=255, Green=0, Blue=0 (rgb_scale uses intensity)
- RGB acts as both color and brightness (legacy behavior preserved)

## Files Modified

- **lighting_designer/effect_engine.py**:
  - `_buffer_static()` (lines ~1417-1442): Added `has_dimmer` check and `rgb_scale` logic; dimmer outputs 255
  - `_merge_and_output()` (lines ~1294-1306): Added selective scaling (dimmer only)

## Tests

### test_fader_rgb_constancy.py
Tests RGB fixture with dimmer at 25%, 50%, 75%, 100% fader levels.
- ✓ Verifies RGB stays at 255 (full red)
- ✓ Verifies dimmer scales correctly (63, 127, 191, 255)

### test_fader_color_wheel_constancy.py
Tests color wheel fixture at 25%, 50%, 75%, 100% fader levels.
- ✓ Verifies color wheel stays at DMX 32 (RED position)
- ✓ Verifies dimmer scales correctly (63, 127, 191, 255)
- ✓ Verifies pan/tilt untouched (0, 0)

Both tests: **ALL PASSED** ✓

## User Impact

**Before fix:**
- Spots showed washed-out/wrong colors at low fader levels
- Color only looked correct at maximum brightness
- Frustrating experience: "why is my red spot pink?"

**After fix:**
- Spots show correct color at ALL fader levels
- Fader acts as pure brightness control (like a traditional lighting board)
- Color wheel position stays constant
- Pan/tilt unaffected by fader
- Professional, predictable behavior

## Implementation Notes

### Design Decision: Buffer vs Merge Scaling

We chose to have `_buffer_static()` output "target" values and let `_merge_loop()` apply final fader scaling. This design:
- Keeps buffer values semantic (what the effect wants)
- Centralizes fader scaling in one place (merge loop)
- Makes debugging easier (buffer shows intended state)
- Allows HTP merging to work correctly (highest value wins)

### RGB Fixtures Without Dimmers

For LED strips and RGB pars without dedicated dimmer channels, we preserve legacy behavior:
- `rgb_scale = intensity_scale` (not 1.0)
- RGB values scale by intensity for brightness control
- This is correct because RGB IS the brightness control

### Channel Type Preservation

The buffer now stores channel types: `{(uni, addr): (value, ch_type)}`
This allows the merge loop to make intelligent decisions about scaling based on channel function.

## Related Fixes

This completes a series of three fixes for spot fixtures:

1. **Effect Channel Preservation**: Skip writing 0 to effect/gobo/color_wheel when not set ([earlier session])
2. **HTP Color Wheel Support**: Map colors to color wheels in fader execution path ([earlier session])
3. **Fader Intensity Separation**: This fix - separate color from brightness control

All three were needed to achieve correct spot behavior with MIDI fader control.
