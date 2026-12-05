# DEBUGGING GUIDE - Movement + Position Cycling Issue

## To Test Properly and Get Debug Output

1. **Start Lighting Designer**
   - Open a terminal
   - Run: `python lighting_designer/main.py`

2. **Follow these steps and watch console output:**
   - a) Click "Red Static" quick effect
   - b) Open "Patterns" subtab (if not already open)
   - c) Check "Position Cycling" checkbox
   - d) Select "Circle" movement button
   - e) Watch the console for messages

3. **Look for these messages:**

   When step (c) happens (enable Position Cycling):
   ```
   [Effect] Position cycling changed from False to True, restarting
   [Effect] Starting static effect with position cycling
   [Effect] Started effect loop thread for animation
   ```

   When step (d) happens (click Circle):
   ```
   [Effect Loop] State change: movement='circle', cycling=True, has_movement=True
   [Effect Loop] APPLYING MOVEMENT OVERLAY: effect_type=static, movers=X, pattern='circle'
   ```

4. **If those messages DON'T appear, the movement wasn't applied**
   - Look for what message DID appear instead
   - Report that message

5. **If movement STILL doesn't work:**
   - Report all console output between steps (c) and (d)
   - Note: The moving head lights should pan/tilt in a circle pattern

## Key Debug Points

The console will show:
- `[Effect Loop] Detecting movers from X total fixtures`
- `[_fixture_has_pan_tilt] fixture_name: pan=TRUE, tilt=TRUE, result=TRUE`
- `[Effect Loop] APPLYING MOVEMENT OVERLAY`
- `[Effect Loop] SKIPPING position cycling because has_movement=True`

If movement doesn't happen, look for these potential issues:
- "No movers detected" - means no fixtures with pan/tilt were found
- "movers=empty" - means circle button clicked but no moving heads selected
- "effect_type=='movement'" - wrong effect type
