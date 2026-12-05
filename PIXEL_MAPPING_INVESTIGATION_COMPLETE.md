# PIXEL MAPPING INVESTIGATION & FIX

## Critical Finding: The Data WAS There All Along!

You were absolutely right to suspect the pixel mapping data! Here's what I discovered:

### ✅ What IS Being Saved & Loaded Correctly:

1. **Pixel Layout Data (Zigzag Pattern)**
   - Saved in meta file under `profiles` section  
   - Each profile has:
     - `is_pixel_fixture: true`
     - `pixel_rows: 2, pixel_columns: 8` (LED Bar)
     - `pixel_channel_table: [array of 16 pixels with row/col/red/green/blue]`
   - The zigzag pattern IS preserved: col goes 8,7,6,5,4,3,2,1 then 8,7,6,5,4,3,2,1

2. **Fixture Visual Size**
   - LED Bar visual_width: 0.242 (24.2% of stage width!)
   - LED Bar visual_height: 0.024 (2.4% of stage height)
   - These define the pixel spread across the physical fixture

3. **Fixture Location**
   - location_x: 0.28, location_y: 0.38
   - location_x: 0.51, location_y: 0.38
   - (etc for each LED Bar)
   - These place fixtures spatially on stage

4. **Pixel Position Calculation**
   - `get_pixel_canvas_positions()` correctly calculates:
     - 16 pixels per LED Bar
     - First pixel at canvas_x=0.508
     - Last pixel at canvas_x=0.296  
     - X spread: 0.212 (21.2% of stage!)
     - This creates proper spatial distribution

### ✅ What IS Working in Timeline:

1. **Data Loading** ✓
   - `LightingProject.from_dict()` loads all profiles with pixel data
   - Fixtures are linked to profiles correctly  
   - 400 total pixels detected across all fixtures

2. **Effect Type Conversion** ✓
   - `chase` → `pixel_chase` conversion working
   - Debug log confirms: "[PREVIEW DEBUG] Converted chase -> pixel_chase"

3. **Effect Engine** ✓
   - Creates effect with pixel_chase type
   - Finds all 400 pixels correctly
   - Begins calculating per-pixel intensities

### ❌ Issue Found: Random Direction Not Implemented

**Root Cause:** The "Africa" preset has `"direction": "random"` but `_buffer_pixel_chase()` didn't handle this!

Looking at the code in effect_engine.py, the method only checked for `direction == 'backward'`. When direction was "random", it would fall through and treat it as a normal wave, which might result in unexpected behavior.

**The Fix Applied:**

Added random direction support to `_buffer_pixel_chase()`:

```python
if effect.direction == 'random':
    import random
    random.seed(int(phase * 1000) // 100 + idx + pixel.get('pixel_num', 0))
    # Random: on/off at max/min intensity
    pixel_intensity = intensity_max if random.random() > 0.5 else intensity_min
else:
    # Normal wave chase (left to right)
    ... calculate wave position ...
```

Now random direction will make individual pixels randomly turn on/off rather than a smooth wave.

---

## Summary

**The pixel mapping system IS working correctly!** The data flows like this:

```
Lighting Designer (Fixture Setup)
    ↓ (defines pixel pattern, rows/cols, visual size)
    ↓
Meta File Storage
    ↓ (saves pixel_channel_table, pixel_rows, pixel_columns, visual_width/height)
    ↓
Timeline Load
    ↓ (LightingProject.from_dict() loads everything)
    ↓
Effect Engine
    ↓ (get_pixel_canvas_positions() spreads pixels spatially)
    ↓
DMX Buffer
    ↓ (each pixel gets individual RGB values)
    ↓
Art-Net Output
    ↓ (sends 400+ individual pixel DMX commands)
    ↓
LIGHTS ✓
```

The pixel mapping IS being transferred perfectly to Timeline!

**What you should see now:**
- "Africa" with random direction = random on/off pattern across pixels
- If you change direction to "forward" or "backward" = smooth chase wave

---

## Files Modified

- `lighting_designer/effect_engine.py`:
  - Line 223-262: Added debug logging to `get_pixel_canvas_positions()`
  - Lines 2871-2930: Added random direction support to `_buffer_pixel_chase()`

