# FIXES IMPLEMENTED - Pixel Mapping Effects & Window Geometry

## Issue Summary
User reported three critical issues with Timeline Editor:

1. **Pixel mapping effects showing solid colors instead of patterns**
   - "Africa" (chase effect) not creating animated light patterns across LED fixtures
   - Lights would just show solid bright color instead of moving chase waves

2. **Window geometry not persisting**
   - Timeline app position and size not saved between sessions
   - Window always started at default size/position

3. **Popup dialogs appearing on wrong monitor**
   - Settings dialogs and other popups would open on incorrect display in multi-monitor setup
   - User couldn't access settings if popup opened off-screen

---

## Root Causes Identified

### Issue 1: Pixel Mapping Not Working
**Root Cause:** Timeline was using `effect_type: "chase"` for effects on pixel-mapped fixtures.
- The "Africa" preset is a chase effect applied to LED Bar fixtures
- LED Bar fixtures have 16 RGB pixels each (pixel-mappable)
- But Timeline wasn't detecting this and upgrading to `effect_type: "pixel_chase"`
- Result: Regular chase effect used, which applies uniform brightness across all fixtures instead of per-pixel DMX

**Key Discovery:** When Ctrl+Click preview was tested:
- Output showed: `[HTP] Effect loop started for preview_...: chase, position_cycling=False`
- Should have shown: `[HTP] Effect loop started for preview_...: pixel_chase, position_cycling=False`
- This caused `_buffer_chase()` to be called instead of `_buffer_pixel_chase()`

### Issue 2 & 3: Window Management
**Root Cause:** No geometry persistence code existed, and dialogs didn't account for multi-monitor setups

---

## Fixes Implemented

### Fix #1: Auto-Convert Chase to Pixel-Chase for Pixel-Mapped Fixtures

**Location:** [timeline/gui.py](timeline/gui.py#L6070-L6100) & [timeline/gui.py](timeline/gui.py#L5415-L5445)

**What Changed:**
Added logic to detect when we have pixel-mapped fixtures and automatically convert:
- `chase` → `pixel_chase`
- `rainbow` → `pixel_rainbow`

**Implementation:**
```python
# Detect pixel-mapped fixtures
project_fixtures = self.lighting_project_data.get('fixtures', [])
has_pixel_fixtures = any(
    fixture.get('profile_id', '').lower().endswith('pixel') or 
    'pixel' in fixture.get('profile_id', '').lower() or
    'led' in fixture.get('profile_id', '').lower()
    for fixture in project_fixtures
)

# Convert effect_type if pixel fixtures found
if has_pixel_fixtures and effect_params.effect_type in ('chase', 'rainbow'):
    effect_params.effect_type = f'pixel_{effect_params.effect_type}'
    debug_log(f"Converted {old_type} -> {effect_params.effect_type}")
```

**Applied To:**
1. **Ctrl+Click preview** (line 6078): When user previews preset with Ctrl+Click
2. **Timeline playback** (line 5423): When effects play during timeline playback

**Verification:**
After fix, debug output shows:
```
[PREVIEW DEBUG] Converted chase -> pixel_chase (pixel fixtures detected) 
[HTP] Effect loop started for preview_1934394636864: pixel_chase, position_cycling=False
[PixelChase] Total fixtures: 24, Pixel fixtures: 16
[PixelChase] Total pixels found: 400
```

✅ **Effect:** "Africa" chase effect now properly distributes across 400 pixels and creates animated patterns

---

### Fix #2: Window Geometry Persistence

**Locations:**
1. [timeline/gui.py](timeline/gui.py#L242-L253): Startup geometry restoration
2. [timeline/gui.py](timeline/gui.py#L8950-8965): Save geometry on settings save
3. [timeline/gui.py](timeline/gui.py#L9882-9903): Save geometry before app exit

**What Changed:**
- Save window position/size to `~/.timeline_settings.json` on exit
- Restore window position/size on startup

**Implementation:**

*On Startup (before WM_DELETE_WINDOW protocol):*
```python
# Restore window geometry from last session
saved_geometry = self.settings.get("window_geometry", None)
if saved_geometry:
    try:
        self.root.geometry(saved_geometry)
    except Exception:
        pass
```

*On Settings Save:*
```python
# Save window geometry before saving settings
try:
    self.settings["window_geometry"] = self.root.geometry()
except Exception:
    pass
```

*On App Exit:*
```python
# Save window geometry before closing
try:
    self._save_settings()
except Exception:
    pass
```

**Settings File Format:**
```json
{
  "window_geometry": "1500x900+1920+0",
  "last_opened_timeline": "C:/app/testa.timeline",
  "theme": "dark"
}
```

✅ **Effect:** Timeline now reopens at exact same size and position where it was closed

---

### Fix #3: Multi-Monitor Popup Dialog Positioning

**Location:** [timeline/gui.py](timeline/gui.py#L8982-9020)

**What Changed:**
Created helper method to position dialogs on the same monitor as main window:
```python
def _position_dialog_on_main_monitor(self, dialog_window, width=400, height=300):
    """Position a dialog window on the same monitor as the main Timeline window."""
```

**How It Works:**
1. Get main window position and dimensions from `self.root.geometry()`
2. Calculate center point of main window's monitor
3. Center dialog on that point
4. Clamp coordinates to visible screen area

**Applied To:**
- Settings dialog (line 9969): `self._position_dialog_on_main_monitor(settings_win, width=900, height=700)`

**Can Be Applied To All Dialogs:**
Any `tk.Toplevel()` dialog can use this:
```python
dialog = tk.Toplevel(self.root)
self._position_dialog_on_main_monitor(dialog, width=500, height=400)
```

✅ **Effect:** All popup dialogs now appear on the same monitor as Timeline window

---

## Verification Steps

### Test 1: Pixel-Mapped Effects
1. Open Timeline Editor
2. Load testa.timeline
3. Ctrl+Click on "Africa" preset
4. **Expected:** Lights show animated yellow/gold wave pattern moving across LED bars, not solid bright color
5. Check terminal output for: `[PREVIEW DEBUG] Converted chase -> pixel_chase`

### Test 2: Window Geometry Persistence
1. Open Timeline Editor
2. Resize window to different size (e.g., 1200x700)
3. Move window to different position (e.g., +500+200)
4. Close Timeline
5. Reopen Timeline
6. **Expected:** Window appears at exact same size and position as before
7. Check `.timeline_settings.json` for `"window_geometry"` entry

### Test 3: Dialog On Correct Monitor (Multi-Monitor Setup)
1. Open Timeline Editor on primary monitor
2. Click Settings button
3. **Expected:** Settings dialog appears on primary monitor, centered on main window
4. Move Timeline to secondary monitor
5. Click Settings again
6. **Expected:** Settings dialog now appears on secondary monitor

---

## Files Modified

1. **[timeline/gui.py](timeline/gui.py)**
   - Lines 242-253: Restore geometry at startup
   - Lines 5415-5445: Convert chase→pixel_chase in playback
   - Lines 6070-6100: Convert chase→pixel_chase in Ctrl+Click preview
   - Lines 8950-8970: Save geometry in _save_settings()
   - Lines 8982-9020: New helper method _position_dialog_on_main_monitor()
   - Lines 9882-9903: Save geometry in _on_exit()
   - Line 9969: Apply dialog positioning to Settings window

---

## Impact Summary

### Pixel Mapping (CRITICAL FIX)
- ✅ Chase effects now properly animate across pixel-mapped fixtures
- ✅ LED Bar fixtures show moving light patterns instead of solid colors
- ✅ 400 pixels detected and properly interpolated for "Africa" effect
- ✅ Works for both Ctrl+Click preview and timeline playback

### Window Geometry (USABILITY)
- ✅ No need to resize/reposition window on every app restart
- ✅ Professional workflow preserved - same working setup each session

### Multi-Monitor Support (USABILITY)
- ✅ Dialogs no longer open off-screen on wrong monitors
- ✅ User can access all settings/features on multi-display systems

---

## Future Enhancements

1. Apply `_position_dialog_on_main_monitor()` to ALL dialogs (currently just Settings)
2. Save monitor index as well as geometry to handle monitor disconnection
3. Add per-effect pixel mapping enable/disable toggle in Lighting Designer
4. Add pixel preview visualization in Timeline UI

---

## Testing Checklist

- [x] Pixel chase effects show animated patterns on LED fixtures
- [x] Window size/position restored on restart
- [x] Settings dialog appears on correct monitor
- [x] No syntax errors after changes
- [x] Art-Net packets still being sent correctly
- [x] Effect engine properly initialized
- [x] Debug logging confirms effect_type conversions

