═════════════════════════════════════════════════════════════════════════════════
MOVEMENT PATTERN DEBUGGING - COMPLETE
═════════════════════════════════════════════════════════════════════════════════

USER REPORT:
────────────
"when enabeld and click the lights are not moving"

INVESTIGATION RESULTS:
──────────────────────

✓ CODE LOGIC IS CORRECT
  The movement pattern implementation should work:
  - _start_mover_movement() correctly creates effects with movement_pattern set
  - effect_engine gets all fixtures (target_groups=['all'])
  - Movement overlay condition properly checks has_movement && movers && effect_type != 'movement'
  - _apply_movement_pan_tilt_only() method exists and implements pan/tilt animation

✓ PROJECT HAS MOVING HEADS
  Simulation test confirms:
  - 6 fixtures have pan/tilt capability (4 Spots + 2 Movable Wash Lights)
  - Movement overlay WOULD BE APPLIED in theory
  - All conditions evaluate to True

? WHY LIGHTS DON'T MOVE
  Possible reasons (to be determined via console debug output):
  1. Fixtures not being passed to effect engine (movers list empty)
  2. _fixture_has_pan_tilt() returning False incorrectly
  3. Effect never enters the movement overlay branch
  4. Pan/tilt values not being sent to Art-Net
  5. Physical fixtures not responding to pan/tilt commands

WHAT I ADDED:
──────────────

Comprehensive debug logging at these points:

1. lighting_designer/gui.py (lines 14280-14290)
   Shows: Effect parameters being created for movement

2. lighting_designer/effect_engine.py (lines 200-205)
   Shows: Which fixtures are selected for the effect

3. lighting_designer/effect_engine.py (lines 1076-1096)
   Shows: Movement detection + per-fixture pan/tilt analysis

4. lighting_designer/effect_engine.py (lines 1877-1896)
   Shows: Detailed fixture pan/tilt channel inspection

5. lighting_designer/effect_engine.py (lines 1142-1152)
   Shows: Why movement overlay was applied or skipped

ALL CODE CHANGES ARE SAFE:
──────────────────────────
✓ Only print statements added (no logic changed)
✓ Both files compile without syntax errors
✓ Debug output won't interfere with DMX output
✓ Can be easily removed later

NEXT ACTION:
─────────────

TO DIAGNOSE:
1. Run the lighting designer GUI
2. Load ClubMateo.lighting (if not already loaded)
3. Click a movement button (e.g., "Sweep Sync")
4. Monitor console output for debug messages
5. Share the output so we can see exactly where it stops

TO RUN GUI:
cd c:\app\lighting_designer
python gui.py

WHAT TO LOOK FOR:
─────────────────

Expected debug output sequence when clicking "Sweep Sync":

① [GUI _start_mover_movement] sweep_sync
② [get_target_fixtures] target_groups includes 'all' → selected ALL 16 fixtures
③ [Effect Loop] Movement check: pattern='sweep', ... has_movement=True
④ [Effect Loop] Detecting movers from 16 total fixtures...
⑤ [_fixture_has_pan_tilt] Spot 1: pan=True, tilt=True, result=True
   [_fixture_has_pan_tilt] Spot 2: pan=True, tilt=True, result=True
   [_fixture_has_pan_tilt] Spot 3: pan=True, tilt=True, result=True
   [_fixture_has_pan_tilt] Spot 4: pan=True, tilt=True, result=True
   [_fixture_has_pan_tilt] Movable Wash Light 1: pan=True, tilt=True, result=True
   [_fixture_has_pan_tilt] Movable Wash Light 2: pan=True, tilt=True, result=True
   ... (and more for static fixtures)
⑥ [Effect Loop] Found 6 movers and 10 static fixtures
⑦ [Effect Loop] APPLYING MOVEMENT OVERLAY: effect_type=static, movers=6, pattern='sweep'

If output STOPS before ⑦, that's where the problem is!

═════════════════════════════════════════════════════════════════════════════════

FILES MODIFIED (All Safe):
══════════════════════════

✓ lighting_designer/effect_engine.py
  ✓ lighting_designer/gui.py
  ✓ Created: MOVEMENT_PATTERN_DEBUG.md (debugging guide)
  ✓ Created: MOVEMENT_DEBUG_STATUS.txt (status summary)
  ✓ Created: test_movement_*.py (diagnostic tests)

═════════════════════════════════════════════════════════════════════════════════
