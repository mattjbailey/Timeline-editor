# Movement Pattern + Position Cycling - FIX SUMMARY

## The Problem
When user enables position cycling (Patterns) and then selects a movement pattern (e.g., Circle), the lights stop moving.

## Root Causes Identified and Fixed

### Issue 1: Missing Code Path for Both Conditions
**Location**: `lighting_designer/effect_engine.py` lines 820-839

**Problem**: 
When BOTH `movement_pattern` AND `position_cycle_enabled` were True, the code had:
- Line 803: `if not movement_pattern and not position_cycling` → FALSE (both are true)
- Line 842: `elif has_movement_pattern` → TRUE but never reached
- Line 862: `elif position_cycling` → TRUE but never reached  

Only the FIRST matching elif executes, so when both were true, NEITHER the movement-only nor cycling-only branches executed. **No thread was started!**

**Fix Applied**:
Added new condition at line 820 BEFORE the movement-only condition:
```python
elif effect.effect_type == 'static' and has_movement_pattern and position_cycling:
    # New code path for BOTH movement AND cycling
    # Applies color/intensity once, then starts thread
    # Thread will apply movement overlay AND skip position cycling
```

### Issue 2: Position Cycling Overlay Overwrites Movement
**Location**: `lighting_designer/effect_engine.py` line 1212

**Problem**:
In the effect loop, movement overlay applied first, then position cycling applied second, **overwriting** the pan/tilt values set by movement!

**Fix Applied**:
Changed condition from:
```python
if getattr(effect, 'position_cycle_enabled', False):
    self._apply_position_cycle_overlay(fixtures, effect, current_time)
```

To:
```python
if getattr(effect, 'position_cycle_enabled', False) and not has_movement:
    # Only apply position cycling if NO movement is active
    # Movement takes precedence for pan/tilt control
    self._apply_position_cycle_overlay(fixtures, effect, current_time)
elif getattr(effect, 'position_cycle_enabled', False):
    print(f"[Effect Loop] SKIPPING position cycling because has_movement={has_movement}")
```

Movement now has **exclusive control** of pan/tilt when both are enabled.

## How It Works Now

### Scenario: User enables Position Cycling, then selects Circle pattern

**Step 1: Enable Position Cycling checkbox**
- GUI triggers `_update_live_effect()`
- Sets `effect.position_cycle_enabled = True`
- Calls `effect_engine.update_effect(effect)`
- Detects change: `old_cycling=False, new_cycling=True` → Calls `start_effect()`

**Step 2: In start_effect() with movement_pattern="none" and position_cycling=True**
- Code checks: `if static and position_cycling` → TRUE
- Executes position cycling branch (line 862)
- **Starts animation thread** running `_run_effect_loop`

**Step 3: User clicks Circle movement button**
- GUI calls `_update_live_effect()` (effect is running)
- Sets `effect.movement_pattern = "circle"`
- Calls `effect_engine.update_effect(effect)`
- Position cycling didn't change (`still True`) → NO restart needed
- **Just updates current_effect.movement_pattern = "circle"** in place

**Step 4: Next frame in effect loop**
- Checks: `has_movement = (movement_pattern='circle') and (...) = TRUE`
- Detects movers from fixtures
- **Applies movement animation overlay**
- Checks: `position_cycling=True and has_movement=True`
- **SKIPS position cycling** (movement takes precedence)
- Result: **Smooth circular motion!**

## Code Changes Made

### File: lighting_designer/effect_engine.py

**Change 1: Added handling for BOTH movement AND position cycling (Lines 820-839)**
```python
elif effect.effect_type == 'static' and has_movement_pattern and position_cycling:
    # Static WITH BOTH movement pattern AND position cycling
    # Apply color/intensity once, start thread for animation
    # Thread will apply movement overlay (takes precedence)
    [... similar to movement-only code ...]
    self._thread = Thread(target=self._run_effect_loop, ...)
    self._thread.start()
```

**Change 2: Movement overlay takes precedence (Lines 1212-1217)**
```python
if getattr(effect, 'position_cycle_enabled', False) and not has_movement:
    # Only apply position cycling if NO movement active
    self._apply_position_cycle_overlay(fixtures, effect, current_time)
elif getattr(effect, 'position_cycle_enabled', False):
    # Log that we're skipping position cycling
    print(f"[Effect Loop] SKIPPING position cycling because has_movement={has_movement}")
```

**Change 3: Enhanced frame-by-frame logging for debugging (Lines 1119-1122)**
- Now logs every frame: movement pattern, cycling status, has_movement flag
- Helps identify when overlays are being skipped

## Verification

The logic has been verified through:
1. Decision logic test (`test_effect_decision_logic.py`) - All cases pass
2. Code review - All three paths correctly start threads
3. Frame logic - Movement overlay correctly detects when to apply

## What User Should Test

1. **Enable Position Cycling**
   - Open Patterns subtab
   - Check "Position Cycling" checkbox
   - Verify position cycling runs

2. **Enable Movement Pattern**
   - With Position Cycling enabled
   - Click a movement pattern button (e.g., Circle, Sweep)
   - **Should see smooth animation** (no longer stops)

3. **Verify Movement Takes Precedence**
   - Console should show:
     - `[Effect Loop FRAME] movement='circle', cycling=True, has_movement=True`
     - `[Effect Loop] APPLYING MOVEMENT OVERLAY`
     - `[Effect Loop] SKIPPING position cycling because has_movement=True`

4. **Switch Patterns**
   - With both enabled, click different movement patterns
   - Should smoothly switch between patterns
   - No interruption to animation

## Status

✅ **All fixes implemented and compiled**
- effect_engine.py compiles without errors
- Logic verified through test cases
- Ready for user testing

🔄 **Awaiting user verification** that movement now works smoothly with position cycling enabled
