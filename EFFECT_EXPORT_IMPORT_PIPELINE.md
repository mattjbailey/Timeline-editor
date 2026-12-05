# Effect Export/Import Pipeline Analysis

## Overview
Effects in the TimelineEditor ecosystem follow a standardized export/import pipeline:
1. **Lighting Designer** creates and saves effects as `EffectPreset` objects
2. Effects are serialized to `.lighting` files via `LightingProject.to_dict()`
3. **Timeline Editor** loads effects from `.lighting` files and saves them to timeline `.meta` files
4. **Player** reconstructs effects from embedded lighting data in `.meta` files
5. Both Timeline and Player use the same `EffectParameters.from_dict()` factory method to instantiate effects

---

## 1. Data Structures

### EffectPreset (Lighting Designer Model)
**File:** [lighting_designer/models.py](lighting_designer/models.py#L557)

Stores effect preset definitions with these key fields:
```python
@dataclass
class EffectPreset:
    id: str                          # Unique preset ID
    name: str                         # Human-readable name
    effect_type: str                  # static, pulse, chase, strobe, fade, rainbow, movement, blackout
    speed_bpm: int                    # Base speed (120 default)
    target_groups: list[str]          # Group IDs to target
    target_fixtures: list[str]        # Fixture IDs to target
    color: str                        # Hex color (e.g., '#ffffff')
    intensity: int                    # 0-100%
    intensity_min: int                # Min intensity for strobe
    intensity_max: int                # Max intensity for strobe
    # ... 30+ other parameters including movement, position cycling, subtab flags
    master_speed: int                 # Global speed multiplier (10-400, 100=1.0x)
```

**to_dict()** → Serializes all fields to dictionary  
**from_dict()** → Reconstructs from dictionary

---

### EffectParameters (Effect Engine Class)
**File:** [lighting_designer/effect_engine.py](lighting_designer/effect_engine.py#L80)

Runtime effect parameters, identical structure to `EffectPreset`:
```python
@dataclass
class EffectParameters:
    # Same 40+ fields as EffectPreset
    target_groups: list[str]
    target_fixtures: list[str]
    color: str
    effect_type: str
    speed_bpm: int
    # ... etc
    
    @classmethod
    def from_dict(cls, data: dict) -> "EffectParameters":
        """Factory method - SINGLE SOURCE OF TRUTH for dict-to-object conversion"""
        return cls(
            target_groups=data.get('target_groups', []),
            target_fixtures=data.get('target_fixtures', []),
            color=data.get('color', '#ffffff'),
            # ... all 40+ parameters
        )
```

**Key Design:** `EffectParameters.from_dict()` is the **single source of truth** for reconstructing effects from saved data. Both Timeline Editor and Player use this method.

---

## 2. Export Pipeline: Lighting Designer → .lighting File

### Step 1: Effect Creation
In Lighting Designer GUI (`timeline/gui.py` or `lighting_designer/gui.py`):
- User creates/edits an effect preset
- Values stored in `EffectPreset` instance (or directly in `self.project.presets`)

### Step 2: Serialization to File
**Location:** [lighting_designer/gui.py#L34096](lighting_designer/gui.py#L34096)
```python
def _do_save(self, filepath: str):
    # Save project to .lighting file
    self.project.save(filepath)  # Calls LightingProject.save()
```

**LightingProject.save()** → [lighting_designer/models.py#L1449](lighting_designer/models.py#L1449)
```python
def save(self, filepath: str):
    """Save project to JSON file."""
    with open(filepath, 'w', encoding='utf-8') as f:
        json.dump(self.to_dict(), f, indent=2)
```

**LightingProject.to_dict()** → [lighting_designer/models.py#L1264](lighting_designer/models.py#L1264)
```python
return {
    'name': self.name,
    'fixtures': [...],
    'groups': [...],
    'presets': [p.to_dict() for p in self.presets],  # ← Effects serialized here
    'position_presets': [...],
    # ... more metadata
}
```

**Result:** `.lighting` file contains JSON with all preset data

---

## 3. Import Pipeline: Timeline Editor Loads .lighting Files

### Step 1: Load Project Data
**Location:** [timeline/gui.py](timeline/gui.py) (search for `_load_embedded_lighting_data` equivalent)

Timeline loads a `.lighting` file and stores it as `lighting_project_data`:
```python
# From player/gui.py#L6820 (_load_embedded_lighting_data)
lighting_data = metadata.get("lighting_project_data")
self._lighting_project = LightingProject.from_dict(lighting_data)
```

### Step 2: Reconstruct LightingProject
**LightingProject.from_dict()** → [lighting_designer/models.py#L1340](lighting_designer/models.py#L1340)
```python
@classmethod
def from_dict(cls, data: dict) -> 'LightingProject':
    # Load presets
    presets=[EffectPreset.from_dict(p) for p in data.get('presets', [])]
    # ... reconstruct fixtures, groups, etc.
```

### Step 3: Create Effect Markers in Timeline
Timeline creates effect markers (stored in `.meta` sidecar):
```json
{
  "name": "Strobe 1",
  "preset_id": "strobe_fast",
  "t": 5.0,
  "duration": 10.0,
  "effect_data": {
    "effect_type": "strobe",
    "speed_bpm": 300,
    "intensity": 100,
    "intensity_min": 0,
    "intensity_max": 100,
    "target_groups": ["All Lights"],
    "color": "#ffffff",
    // ... all other EffectParameters fields
  },
  "fade_in_time": 0.0,
  "fade_time": 0.0,
  "speed_multiplier": 1.0,
  "intensity_override": 100
}
```

**Key Point:** The `effect_data` dict contains a **snapshot** of `EffectParameters` at the time the marker was created.

---

## 4. Playback Pipeline: Timeline Editor & Player Apply Effects

### Timeline Editor Playback
**Location:** [timeline/gui.py#L5384](timeline/gui.py#L5384)

During playback, for each active effect marker:
```python
# Build EffectParameters from effect_data
effect_params = self._build_effect_parameters(effect_data)

# Apply timeline-specific overrides
speed_multiplier = effect_marker.get('speed_multiplier', 1.0)
if speed_multiplier != 1.0:
    effect_params.speed_bpm = int(effect_params.speed_bpm * speed_multiplier)

# Start effect in effect engine
self.lighting_effect_engine.start_effect_htp(
    effect_id, effect_params, fader_level=1.0,
    fade_in_time=fade_in_time,
    fade_out_time=fade_out_time,
    effect_duration=effect_duration,
    reverse=reverse
)
```

### Player Playback
**Location:** [player/gui.py#L7176](player/gui.py#L7176)

Uses identical approach:
```python
# Build EffectParameters from embedded effect_data
params = EffectParameters.from_dict(effect_data)

# Apply timeline-specific overrides (intensity_override, speed_multiplier)
if intensity_override is not None:
    effect_data = effect_data.copy()
    effect_data['intensity'] = intensity_override

# Start effect
self._effect_engine.start_effect_htp(
    effect_id, params, fader_level=1.0,
    fade_in_time=fade_in_time,
    fade_out_time=fade_out_time,
    effect_duration=effect_duration,
    reverse=reverse
)
```

### _build_effect_parameters() Implementation
**Location:** [timeline/gui.py#L5504](timeline/gui.py#L5504)

```python
def _build_effect_parameters(self, effect_data):
    """Build EffectParameters object from effect data dict."""
    if not _HAS_EFFECT_ENGINE:
        return None
    
    # Use the factory method for single source of truth
    return EffectParameters.from_dict(effect_data)
```

---

## 5. Strobe Effect Specific Behavior

### Creation in Lighting Designer
Strobe effects are created with `effect_type="strobe"` and speed/intensity settings.

### Rendering (Effect Engine)
**Location:** [lighting_designer/effect_engine.py#L4246](lighting_designer/effect_engine.py#L4246)

Key implementation:
```python
def _apply_strobe(self, fixtures: list, effect: EffectParameters, phase: float):
    """Apply strobe effect - rapid on/off flashing."""
    
    # Strobe speed uses global speed multiplier (what fader controls)
    strobe_bpm = max(60, effect.speed_bpm) * self._global_speed_multiplier
    flashes_per_second = strobe_bpm / 60.0
    
    # Calculate strobe phase based on elapsed time
    elapsed = time.time() - self._effect_start_time
    strobe_phase = (elapsed * flashes_per_second) % 1.0
    
    # 50% duty cycle on/off
    is_on = strobe_phase < 0.5
    raw_intensity = effect.intensity_max if is_on else effect.intensity_min
    
    # Apply pre-fader intensity
    pre_fader_intensity = int(raw_intensity * (effect.intensity / 100.0))
    
    # Apply to fixtures with color palette support
    self.apply_static(fixtures, effect.color, pre_fader_intensity, ...)
```

### Strobe-specific Fields in EffectParameters
```python
intensity_min: int = 0           # "Off" state intensity
intensity_max: int = 100         # "On" state intensity
speed_bpm: int = 120             # Flashes per minute
master_speed: int = 100          # Global multiplier (10-400)
color: str = '#ffffff'           # Strobe color
color_palette: list[str] = []    # Fixture variety (optional)
```

---

## 6. Comparison: Data Structures & Differences

### Structure Comparison
| Aspect | Lighting Designer | Timeline/Player |
|--------|-------------------|-----------------|
| **Container** | `EffectPreset` (models.py) | `dict` → `EffectParameters` (effect_engine.py) |
| **Storage** | In `LightingProject.presets[]` | In effect marker's `effect_data` dict |
| **Serialization** | `.to_dict()` method | JSON in `.meta` file |
| **Deserialization** | `.from_dict()` class method | `EffectParameters.from_dict()` |
| **Type Safety** | Dataclass fields | Explicit dictionary access with `.get()` |

### Data Flow Differences
1. **Creation → Execution Path:**
   - `EffectPreset` (class) → `.to_dict()` → JSON file
   - JSON → `dict` → `EffectParameters.from_dict()` → Effect execution

2. **Effect Parameters at Runtime:**
   - Timeline Editor: Reads from `effect_marker['effect_data']` dict
   - Player: Reads from embedded `metadata['lighting_project_data']['presets']` or effect marker data
   - Both use identical `EffectParameters.from_dict()` method

3. **Runtime Modifications:**
   - Timeline Editor can override `intensity` via `intensity_override` marker field
   - Timeline Editor can scale speed via `speed_multiplier` marker field
   - Both applied AFTER `EffectParameters.from_dict()` instantiation

---

## 7. Potential Code Duplication & Issues

### Issue 1: Intensity/Speed Override Application
**Duplication Risk:** The logic to apply `intensity_override` and `speed_multiplier` is duplicated in:
- [timeline/gui.py#L5384-5395](timeline/gui.py#L5384-5395) (Timeline Editor)
- [player/gui.py#L7152-7164](player/gui.py#L7152-7164) (Player)

Both do essentially the same thing:
```python
# Both Timeline and Player do this independently
if intensity_override is not None:
    effect_data = effect_data.copy()
    effect_data['intensity'] = intensity_override
params = EffectParameters.from_dict(effect_data)
```

**Recommendation:** Extract to shared utility function or apply overrides directly to `EffectParameters` object after instantiation.

### Issue 2: Strobe Effect Speed Control
**Location:** [lighting_designer/effect_engine.py#L4254-4255](lighting_designer/effect_engine.py#L4254-4255)

Strobe uses `_global_speed_multiplier` for real-time speed control:
```python
strobe_bpm = max(60, effect.speed_bpm) * self._global_speed_multiplier
```

This assumes the fader sets `_global_speed_multiplier` at runtime. If this field isn't synchronized between Timeline and Player, strobe speed won't respond to fader changes in the same way.

**Verification Needed:** Check if both Timeline Editor and Player set `_global_speed_multiplier` correctly during playback.

### Issue 3: Subtab Enabled Flags
**Fields:** `color_subtab_enabled`, `effect_subtab_enabled`, `strobe_subtab_enabled`, etc.

These UI flags are serialized to `effect_data` but are **never read** by the effect engine during playback. They're only used in Lighting Designer UI to determine which tabs to show.

**Implication:** These fields are wasted space in the timeline `.meta` file and could be stripped during export to Timeline.

---

## 8. Strobe-Specific Behavior Differences

### In Lighting Designer Effect Engine
1. **Real-time Phase Calculation:**
   ```python
   elapsed = time.time() - self._effect_start_time
   strobe_phase = (elapsed * flashes_per_second) % 1.0
   is_on = strobe_phase < 0.5
   ```
   Uses wall-clock time for phase tracking (always synchronized to real-time).

2. **Speed Control:**
   Uses `_global_speed_multiplier` which is updated by the fader:
   ```python
   strobe_bpm = max(60, effect.speed_bpm) * self._global_speed_multiplier
   ```

3. **Intensity Min/Max:**
   Strobe flashes between `intensity_min` (off) and `intensity_max` (on):
   ```python
   raw_intensity = effect.intensity_max if is_on else effect.intensity_min
   ```

### In Timeline/Player (Same Implementation)
- Uses identical phase calculation (wall-clock based)
- Uses identical speed multiplier logic
- Uses identical min/max intensity switching

**Key Finding:** Strobe behavior should be **identical** between Lighting Designer and Timeline/Player, assuming:
1. `speed_bpm` is correctly transferred in `effect_data`
2. `intensity_min` and `intensity_max` are preserved
3. `_global_speed_multiplier` is properly synchronized

---

## 9. Summary of Export/Import Pipeline

```
LIGHTING DESIGNER
├── Create EffectPreset
├── Edit parameters
└── Save to .lighting file
    ├── LightingProject.to_dict()
    ├── Serialize all presets via EffectPreset.to_dict()
    └── JSON written to disk

TIMELINE EDITOR (Loading .lighting)
├── Load LightingProject.from_dict()
├── Reconstruct EffectPreset objects
├── Create effect markers with 'effect_data' snapshot
└── Save to .timeline.meta file

TIMELINE EDITOR (Playback)
├── Read effect_marker['effect_data'] dict
├── Create EffectParameters via from_dict()
├── Apply timeline-specific overrides (intensity, speed_multiplier)
├── Call start_effect_htp() with EffectParameters
└── Effect engine renders strobe flashing

PLAYER (Playback)
├── Load embedded lighting_project_data from .meta
├── Reconstruct LightingProject.from_dict()
├── Read effect markers from timeline
├── Create EffectParameters via from_dict()
├── Apply timeline-specific overrides
├── Call start_effect_htp() with EffectParameters
└── Effect engine renders strobe flashing
```

---

## 10. Recommendations for Strobe Issue Investigation

If strobe effects behave differently in Timeline vs. Lighting Designer, investigate:

1. **Check _global_speed_multiplier synchronization**
   - Is it set when effects start in Timeline?
   - Is it properly initialized in Player?

2. **Verify intensity_min/intensity_max preservation**
   - Are these fields present in effect_data when saved to .meta?
   - Are they correctly read by `EffectParameters.from_dict()`?

3. **Check phase synchronization**
   - Both use `time.time()` based phase calculation
   - Should be identical assuming same system time

4. **Validate effect_type field**
   - Ensure it's set to "strobe" in effect_data
   - Check that the effect engine routing recognizes it

5. **Test intensity override interaction**
   - When `intensity_override` is applied, does it affect strobe min/max correctly?
   - Current code applies to whole effect, not just max intensity

6. **Check fader execution code**
   - How are fader level and speed multiplier applied to effects?
   - Ensure strobe speed control isn't bypassed

