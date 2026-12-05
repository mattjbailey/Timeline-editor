═════════════════════════════════════════════════════════════════════════════════
MOVEMENT PATTERN DEBUGGING - SUMMARY & FINDINGS
═════════════════════════════════════════════════════════════════════════════════

USER ISSUE:
───────────
"when enabeld and click the lights are not moving"
Lights don't move when clicking movement pattern buttons (Sweep, Circle, etc.)

ROOT CAUSE INVESTIGATION - FINDINGS:
────────────────────────────────────

1. PROJECT FIXTURES ANALYSIS
   ✓ ClubMateo.lighting has 16 fixtures total
   ✓ Includes "Movable Wash Light 1" and "Movable Wash Light 2"
   ✓ These fixtures HAVE pan/tilt channels in their profile
   ✓ Fixtures have home_pan and home_tilt properties set
   
2. EXPECTED BEHAVIOR CODE LOGIC
   ✓ _start_mover_movement() correctly sets movement_pattern = 'sweep' (or other pattern)
   ✓ effect.effect_type = 'static' (preserves existing type, doesn't force 'movement')
   ✓ effect.target_groups = ['all'] (selects all fixtures including movers)
   ✓ Effect loop has_movement calculation: 
     - has_movement = (movement_pattern AND movement_pattern not in ('none','') AND not position_cycling)
     - This SHOULD BE TRUE
   ✓ Movement overlay condition:
     - if has_movement and movers and effect.effect_type != 'movement':
     - This SHOULD ALL BE TRUE (movers detected, overlay applied)

3. POTENTIAL ISSUES IDENTIFIED
   ? Either movers list is empty (fixtures don't detect as having pan/tilt)
   ? OR fixtures aren't being passed to effect engine
   ? OR something else prevents movers from being detected

DEBUGGING CODE ADDED:
─────────────────────

The following print statements have been added to trace the movement flow:

GUI (gui.py, lines 14280-14290):
  "[GUI _start_mover_movement] {movement_key}"
  "  - effect.movement_pattern = '{pattern}'"
  "  - effect.effect_type = '{type}'"
  "  - effect.speed_bpm = {bpm}"
  "  - Calling effect_engine.start_effect()..."

Effect Engine - get_target_fixtures (effect_engine.py, lines 200-205):
  "[get_target_fixtures] target_groups includes 'all' → selected ALL {count} fixtures"
  "  - {fixture_label} ({profile_name})"

Effect Engine - Movement Check (effect_engine.py, lines 1076-1096):
  "[Effect Loop] Movement check: pattern='{pattern}', lower not in ('none','')={result}, ..."
  "[Effect Loop] Detecting movers from {count} total fixtures..."
  "  - Fixture '{label}': has_pan_tilt={result}"
  "[Effect Loop] Found {movers} movers and {static} static fixtures"

Effect Engine - Fixture Pan/Tilt Detection (effect_engine.py, lines 1877-1896):
  "[_fixture_has_pan_tilt] {label}: pan={pan}, tilt={tilt}, result={result}, channels={list}"

Effect Engine - Movement Decision (effect_engine.py, lines 1142-1152):
  "[Effect Loop] APPLYING MOVEMENT OVERLAY: effect_type={type}, movers={count}, pattern='{pattern}'"
  OR
  "[Effect Loop] SKIPPING MOVEMENT OVERLAY: {reasons}"

HOW TO USE DEBUGGING:
────────────────────

1. Run the GUI:
   python lighting_designer/gui.py

2. Load the ClubMateo.lighting project (if not already loaded)

3. Click a movement button (e.g., "Sweep" sync button)

4. Check console output for the debug messages above

5. Look for which message appears last to identify where it stops:

   EXPECTED SEQUENCE:
   ① "[GUI _start_mover_movement] sweep_sync"
   ② "[get_target_fixtures] target_groups includes 'all' → selected ALL 16 fixtures"
   ③ "[Effect Loop] Movement check: pattern='sweep', ... has_movement=True"
   ④ "[Effect Loop] Detecting movers from 16 total fixtures..."
   ⑤ "  - Fixture 'Movable Wash Light 1': has_pan_tilt=True"
   ⑥ "  - Fixture 'Movable Wash Light 2': has_pan_tilt=True"
   ⑦ "[Effect Loop] Found 2 movers and 14 static fixtures"
   ⑧ "[Effect Loop] APPLYING MOVEMENT OVERLAY: effect_type=static, movers=2, pattern='sweep'"

   If sequence stops before step ⑧, that's where the problem is!

WHAT TO REPORT:
───────────────

Once you run the GUI and click a movement button, check:
1. Are all the debug messages appearing?
2. Does it show "Found N movers"? If N=0, that's the problem
3. Does it say "APPLYING MOVEMENT OVERLAY" or "SKIPPING MOVEMENT OVERLAY"?
4. Copy the relevant console output

═════════════════════════════════════════════════════════════════════════════════
