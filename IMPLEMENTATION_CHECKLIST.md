# TimelineEditor - Implementation Checklist & Known Issues

## App Log Location
Always-on app log: `%LOCALAPPDATA%\TimelineEditor\app.log`
Verbose debug log (when enabled): `%LOCALAPPDATA%\TimelineEditor\debug.txt` or `./debug.txt`

---

## 🎯 CANVAS ARCHITECTURE - READ FIRST! 🎯

**Tkinter Canvas items are PERSISTENT OBJECTS.** Once drawn, they stay there!

**How it works (WORKING AS OF 2026-01-10 - DO NOT CHANGE!):**
- Waveform: Draw ONCE when audio loads → never touch again
- Markers: Draw when created → only redraw if user EDITS them  
- Session lanes: Draw when timeline loads → only redraw if data changes
- Playhead: The ONLY thing that moves during playback (delete line, create at new x)
- Scrolling: `canvas.xview_moveto()` just moves the VIEWPORT over existing content
- **Zoom: Uses `canvas.scale()` to transform existing items - NO REDRAW!**

**When to call `_update_canvas_view()`:**
- ✅ File load (audio, timeline)
- ✅ Marker add/delete/edit
- ✅ Session visibility toggle
- ❌ NEVER during playback
- ❌ NEVER on stop/pause  
- ❌ NEVER on play start
- ❌ NEVER on zoom (use canvas.scale() instead!)

**For playhead-only updates, use `_update_playhead_only()`**

---

## 🔒 LOCKED IMPLEMENTATIONS - TESTED & WORKING 🔒

These implementations are CORRECT. Do not modify without reading the full history below!

| Function | Correct Implementation | Why |
|----------|----------------------|-----|
| `_zoom()` | Uses `canvas.scale("all", 0, 0, scale_factor, 1.0)` | Transforms existing items, no redraw, works during playback |
| `_stop()` | Calls `_update_playhead_only()` | Content doesn't change, just move playhead to 0 |
| `_update_playhead_only()` | Only deletes/creates playhead line + scrolls | No canvas redraw, ever |
| Heartbeat `_tick()` | Only moves playhead + scrolls viewport | NO `_update_canvas_view()` calls! |

---

## ⛔ DO NOT DO THESE - THEY BREAK THINGS ⛔

**READ THIS BEFORE MAKING CHANGES TO PLAYBACK/CANVAS CODE:**

| ❌ DO NOT | Why It Breaks | When It Was Broken |
|-----------|---------------|-------------------|
| Add periodic `_update_canvas_view()` calls during playback | Causes timeline to go BLACK during playback | 2026-01-09, 2026-01-10 (twice!) |
| Add periodic full canvas redraws in heartbeat | Same as above - blacks out the timeline | 2026-01-10 |
| Call `_update_canvas_view()` every N ticks | Waveform disappears, canvas goes black | 2026-01-10 |
| Set `waveform_cached = False` during playback loop | Forces redraw which blacks out canvas | 2026-01-10 |
| Call `_update_canvas_view_impl()` directly during playback | Full redraw (`canvas.delete("all")`) blacks out timeline | 2026-01-10 |
| Call `_update_canvas_view()` in `_stop()` | Unnecessary redraw, content hasn't changed | 2026-01-10 - Fixed to use `_update_playhead_only()` |

**✅ Zoom now uses `canvas.scale()` - scales existing items without redraw, works during playback!**

---

## CRITICAL: Recurring Issues (Keep Checking These!)

These issues have been fixed multiple times but keep breaking. Always verify after changes:

### 1. Playhead Visibility During Playback
- [ ] **Playhead stays visible when zoomed in near end of timeline**
- [ ] **Canvas/waveform redraws as playhead scrolls during playback**
- [ ] **Playhead does NOT go off screen when manually scrolling left/right**
- [ ] **Auto-scroll follows playhead during playback**

**History & Root Causes:**
| Date | Issue | Root Cause | Fix Applied |
|------|-------|------------|-------------|
| 2026-01-09 | Playhead goes off screen at end of timeline | Scroll region was fixed, didn't extend when playhead exceeded visible area | Extended scroll region dynamically in `_ensure_playhead_visible()` when playhead_x > scroll_region_end |
| 2026-01-09 | Canvas stops redrawing during scroll | No redraw trigger when scroll position changed | Added `self.canvas.update_idletasks()` after scroll operations |
| 2026-01-10 | Playhead goes off screen when scrolling manually | Manual scroll (Shift+MouseWheel) didn't trigger any canvas update | Added `_on_manual_scroll()` method bound to Shift+MouseWheel, calls `_update_canvas_view_impl()` |
| 2026-01-10 | Arrow keys don't keep playhead visible | `_update_playhead_only()` didn't call `_ensure_playhead_visible()` | Added `_ensure_playhead_visible()` call at end of `_update_playhead_only()` |
| 2026-01-10 | Arrow key queue buildup - keeps moving after release | Tkinter queues KeyPress events when key held, all execute even after release | Added `_arrow_key_held` state dict + `<KeyRelease-Left/Right>` bindings to clear state, handler checks state before processing |
| 2026-01-10 | ❌ BROKEN FIX: Tried periodic redraw for waveform | Adding periodic `_update_canvas_view()` in heartbeat caused timeline to go BLACK | REVERTED - Do not add periodic redraws! |

### 2. Timecode Sync (TOP PRIORITY)
- [ ] **Playhead updates smoothly at ~30fps during playback**
- [ ] **Timecode display always shows current position**
- [ ] **No stuttering or freezing of playhead movement**

**History & Root Causes:**
| Date | Issue | Root Cause | Fix Applied |
|------|-------|------------|-------------|
| 2026-01-09 | Playhead stutters every ~1 second | Periodic full canvas redraw (`_update_canvas_view_impl()`) was blocking | Changed to use `_update_playhead_only()` for light updates, full redraw only when needed |

### 3. Cue Points (0-9 Keys)
- [ ] **Ctrl+Click does NOT interfere with cue points** (was firing <Control-1> as mouse event)
- [ ] **Cue points persist in .meta file**
- [ ] **Backtick cycles through cue points only when stopped**

**History & Root Causes:**
| Date | Issue | Root Cause | Fix Applied |
|------|-------|------------|-------------|
| 2026-01-10 | Ctrl+Click on TTS removes cue point 1 | `<Control-1>` binding catches BOTH keyboard Ctrl+1 AND mouse Ctrl+Click | Changed to `<Control-Key-1>` which only catches keyboard events |
| 2026-01-10 | Backtick key changes cue point during playback | No guard for playback state | Added `if self.is_playing: return` at start of `_cycle_to_next_cue_point()` |

### 4. Recording Toggle
- [ ] **W key and Record button toggle recording on/off**
- [ ] **Q key and Record (Quiet) button toggle quiet recording on/off**

**History & Root Causes:**
| Date | Issue | Root Cause | Fix Applied |
|------|-------|------------|-------------|
| 2026-01-10 | W/Q keys only start recording, don't stop | Handlers only called start methods, not stop | Changed `_start_record_kbd` to `_toggle_record_kbd` which checks `self.is_recording` and calls start/stop accordingly |

---

## Key Files and Methods Reference

| File/Method | Purpose | Line Range (approx) |
|-------------|---------|---------------------|
| `timeline/gui.py` | Main GUI (~21,700 lines) | - |
| `__init__()` | GUI initialization, settings load | ~185-900 |
| `_ensure_playhead_visible()` | Keeps playhead in viewport, extends scroll region | ~1795-1855 |
| `_update_playhead_only()` | Fast playhead-only redraw (not full canvas) | ~19000-19060 |
| `_update_canvas_view_impl()` | Full canvas redraw (waveform, lanes, etc) | ~17500-18200 |
| `_ensure_playhead_heartbeat()` | 33ms tick for playhead updates during playback | ~16830 |
| `_on_manual_scroll()` | Handles manual scroll redraw | ~1855-1870 |
| `_arrow_key_held` dict | Tracks left/right arrow key state | ~8788 |
| `_toggle_cue_point()` | Ctrl+0-9 to set/remove cue points | ~2630 |
| `_cycle_to_next_cue_point()` | Backtick key cycles through cue points | ~2670 |
| `_toggle_record_kbd()` | W/Q key toggle recording | ~9290-9310 |
| `_on_exit()` | App shutdown, cleanup | ~6820 |

---

## Common Patterns & Fixes

### Keyboard Bindings
- Use `<Control-Key-X>` NOT `<Control-X>` for keyboard-only shortcuts (Ctrl-X catches mouse clicks too)
- Use `<KeyRelease-X>` to detect key up events
- Return `"break"` from handlers to prevent event propagation

### Canvas/Scroll Issues
- After any scroll change, call `self.canvas.update_idletasks()` or trigger a redraw
- `_ensure_playhead_visible()` must be called after any playhead position change
- If canvas stops updating, check that `_update_playhead_only()` is being called in the heartbeat

### State Tracking
- Use state dictionaries (like `_arrow_key_held`) to prevent queued events from executing after state changes
- Always check `self.is_playing` before allowing position changes

---

## Testing Checklist Before Release

1. Load a timeline with audio
2. Zoom in so only ~10 seconds visible
3. Play from start - verify playhead stays visible and canvas scrolls
4. Play from near end - verify same behavior
5. Stop playback, manually scroll left/right - verify playhead position is maintained
6. Set cue points with Ctrl+1, Ctrl+2, etc - verify they work
7. Press backtick to cycle through cue points
8. Record with W key, stop with W key again
9. Hold arrow key, release - verify playhead stops immediately
10. Check app.log after each run to verify logging is working

