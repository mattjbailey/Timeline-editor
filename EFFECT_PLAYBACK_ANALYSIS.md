# Effect Playback Consistency Issue - Root Cause Analysis

## The Problem
Effects play differently between **Lighting Designer**, **Timeline Editor**, and **Player** apps. When you create/edit effects in Lighting Designer and import them to Timeline, they don't play back the same way.

## Root Cause: Execution Logic Duplication

The issue is **NOT** with how effect data is stored or exported. All three apps use the same:
- `EffectParameters` dataclass
- `EffectParameters.from_dict()` factory method
- `effect_engine.start_effect_htp()` method

The problem is **THREE SEPARATE IMPLEMENTATIONS** of effect execution logic:

### 1. **Lighting Designer** (`lighting_designer/gui.py`)
```python
def _handle_fader_execution_control(self, fader_id, preset_id, value):
    """Complex execution with:
    - Auto-crossfade (stopping other effects)
    - Fader level management (0.0-1.0)
    - Speed multiplier from fader position
    - Intensity/color blending between overlapping effects
    - Threshold handling (2% before effect starts)
    - Fader mode selection (fade, speed, fade_and_speed)
    - Home position transitions
    - Cooldown mechanics
    """
    # ~140 lines of complex control logic
```

### 2. **Timeline Editor** (`timeline/gui.py`)
```python
def _update_lighting_effects(self, current_time):
    """Simple sequential playback with:
    - Time-based triggering (hardcoded marker times)
    - HTP blending built into effect_engine
    - No fader level control
    - Limited speed multiplier support
    - No auto-crossfade or interaction handling
    """
    # ~50 lines of basic effect triggering
```

### 3. **Player** (`player/gui.py`)
```python
def _trigger_effects(self):
    """Even simpler playback:
    - Queued timeline execution
    - Minimal fader interaction
    - Relies purely on effect_engine
    """
```

## Specific Issues This Causes

### 1. **Fader Level Not Applied** ❌
- **Lighting Designer**: Fader position controls intensity (fader at 50% = 50% brightness)
- **Timeline/Player**: Effects always run at full intensity (fader_level = 1.0)
- **Result**: Strobe effects appear brighter in Timeline

### 2. **Speed Multiplier Lost** ❌
- **Lighting Designer**: Fader position multiplies effect speed (fader at 75% = 1.75x speed)
- **Timeline/Player**: Speed uses preset default only, no multiplier
- **Result**: "Strobe: Falling Stair" runs at wrong speed in Timeline

### 3. **Auto-Crossfade Behavior Missing** ❌
- **Lighting Designer**: Starting one effect stops others (via auto-crossfade)
- **Timeline/Player**: Effects overlap without stopping previous ones
- **Result**: Multiple effects blend differently (might look dim or wrong colors)

### 4. **Thresholds and State Management** ❌
- **Lighting Designer**: Complex state tracking (threshold at 2%, cooldown mechanics, significant movement detection)
- **Timeline/Player**: Simple on/off triggering
- **Result**: Timing of effect start/stop is different

### 5. **Mode Support Missing** ❌
- **Lighting Designer**: Supports 3 fader modes:
  - `fade` - fader controls brightness
  - `speed` - fader controls speed only
  - `fade_and_speed` - fader controls both
- **Timeline/Player**: No mode support, effects always triggered fully
- **Result**: Effects don't respond to fader adjustments

## The Solution: Create a Shared Effect Execution Module

Move effect execution logic to `shared/` so all three apps use identical code.

### Step 1: Create `shared/effect_executor.py`

```python
# shared/effect_executor.py
from dataclasses import dataclass
from typing import Optional, Callable

@dataclass
class FaderState:
    """Track state of a fader for execution control."""
    active: bool = False
    last_value: int = 0
    preset_id: str = ""
    last_update_time: float = 0.0

class EffectExecutor:
    """Shared effect execution logic used by all three apps.
    
    Handles:
    - Fader level application to effect_engine
    - Speed multiplier from fader position
    - Auto-crossfade when starting new effects
    - State tracking and thresholds
    - Fader modes (fade, speed, fade_and_speed)
    - Home position transitions
    """
    
    def __init__(self, effect_engine, fader_count: int = 16):
        self.effect_engine = effect_engine
        self.fader_states = {f"fader_{i}": FaderState() for i in range(1, fader_count + 1)}
        self.cooldown = {}
        
    def trigger_effect(self, fader_id: str, preset: object, fader_value: int,
                      fader_mode: str = 'fade', auto_crossfade: bool = True) -> bool:
        """Trigger an effect from a fader position.
        
        Args:
            fader_id: Fader identifier
            preset: Preset object with effect parameters
            fader_value: Fader position 0-100
            fader_mode: 'fade' | 'speed' | 'fade_and_speed'
            auto_crossfade: Whether to stop other effects
            
        Returns:
            True if effect was started, False if stopped
        """
        # Apply threshold logic (2% minimum)
        threshold = 2
        state = self.fader_states[fader_id]
        
        if fader_value > threshold and not state.active:
            # Starting effect
            if auto_crossfade:
                self._stop_other_effects(fader_id)
            
            effect = self._build_effect(preset)
            fader_level = fader_value / 100.0
            
            # Apply fader level based on mode
            if fader_mode == 'speed':
                self.effect_engine._fader_level = 1.0  # Full brightness
            else:
                self.effect_engine._fader_level = fader_level
            
            # Apply speed multiplier if mode includes speed
            if fader_mode in ('speed', 'fade_and_speed'):
                speed = self._calculate_speed_from_fader(fader_value)
                effect.speed_bpm = speed
            
            self.effect_engine.start_effect(effect)
            state.active = True
            return True
            
        elif fader_value <= threshold and state.active:
            # Stopping effect
            self.effect_engine.stop_effect(blackout=True)
            state.active = False
            return False
            
        elif fader_value > threshold and state.active:
            # Already active - update fader level if it changed
            fader_level = fader_value / 100.0
            if fader_mode in ('fade', 'fade_and_speed'):
                self.effect_engine._fader_level = fader_level
            if fader_mode in ('speed', 'fade_and_speed'):
                speed = self._calculate_speed_from_fader(fader_value)
                self.effect_engine.current_effect.speed_bpm = speed
            return True
        
        return False
    
    def _stop_other_effects(self, exclude_fader_id: str):
        """Stop all other active effects (auto-crossfade)."""
        for fader_id, state in self.fader_states.items():
            if fader_id != exclude_fader_id and state.active:
                self.effect_engine.stop_effect(blackout=False)
                state.active = False
    
    def _calculate_speed_from_fader(self, fader_value: int) -> int:
        """Calculate BPM from fader position (0-100)."""
        min_speed = 25   # 25 BPM
        max_speed = 400  # 4.0x at 400 BPM
        return int(min_speed + (fader_value / 100.0) * (max_speed - min_speed))
    
    def _build_effect(self, preset):
        """Build EffectParameters from preset."""
        # Implementation details...
        pass
```

### Step 2: Update Timeline to Use EffectExecutor

```python
# timeline/gui.py
from shared.effect_executor import EffectExecutor

class TimelineGUI:
    def __init__(self):
        # ... existing code ...
        self.effect_executor = EffectExecutor(self.lighting_effect_engine)
    
    def _update_lighting_effects(self, current_time):
        """Simplified - use executor for all triggering."""
        for effect_marker in self.lighting_effects:
            if self._is_effect_active_at_time(effect_marker, current_time):
                # Use same logic as Lighting Designer
                self.effect_executor.trigger_effect(
                    fader_id=effect_marker['id'],
                    preset=effect_marker['preset'],
                    fader_value=effect_marker.get('intensity_override', 100),
                    fader_mode=effect_marker.get('fader_mode', 'fade')
                )
```

### Step 3: Update Player to Use EffectExecutor

```python
# player/gui.py
from shared.effect_executor import EffectExecutor

class PlayerGUI:
    def __init__(self):
        # ... existing code ...
        self.effect_executor = EffectExecutor(self._effect_engine)
    
    def _play_queued_effects(self, timeline, current_time):
        """Use same execution logic as Timeline."""
        for effect_marker in timeline['effects']:
            if self._is_effect_time(effect_marker, current_time):
                self.effect_executor.trigger_effect(
                    fader_id=effect_marker['effect_id'],
                    preset=effect_marker['preset'],
                    fader_value=effect_marker.get('level', 100),
                    fader_mode='fade'
                )
```

## Benefits of This Approach

✅ **Single Source of Truth**: All three apps execute effects identically
✅ **Easier Maintenance**: Bug fixes/improvements happen in one place
✅ **Consistent Behavior**: No surprises when switching between apps
✅ **Future-Proof**: Any new apps using the effect engine automatically get correct behavior
✅ **Testability**: Can write tests for EffectExecutor that apply to all apps

## Implementation Priority

1. **Phase 1** (Critical): Create `shared/effect_executor.py` with core logic
2. **Phase 2** (High): Update Timeline to use EffectExecutor
3. **Phase 3** (High): Update Player to use EffectExecutor
4. **Phase 4** (Optional): Refactor Lighting Designer to use EffectExecutor as well

## Why This Fixes "Strobe: Falling Stair"

The specific issue with your strobe effect:
1. In Lighting Designer, the strobe effect may be set to use `fader_mode='fade_and_speed'`
2. Timeline imports the preset but ignores fader_mode
3. Timeline always uses `fader_level=1.0` (full brightness)
4. Timeline doesn't apply speed multiplier from intensity settings
5. **Result**: Strobe appears brighter and faster than in Lighting Designer

With EffectExecutor, Timeline will:
1. Read `fader_mode` from effect marker
2. Apply fader level and speed multiplier correctly
3. Execute identically to Lighting Designer ✅

## File Locations to Update

- Create: `shared/effect_executor.py` (NEW)
- Update: `timeline/gui.py` (import and use EffectExecutor)
- Update: `player/gui.py` (import and use EffectExecutor)
- Optional: `lighting_designer/gui.py` (use EffectExecutor instead of own logic)
