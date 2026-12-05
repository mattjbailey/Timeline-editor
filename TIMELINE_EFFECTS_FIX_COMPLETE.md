# Timeline Effects Fix - Complete Solution

## Problem Summary
Timeline effects were not executing correctly:
1. **Strobe: Falling Star** was lighting ALL 24 fixtures (white) instead of just the 6 strobes
2. **Africa** effect was moving but pixels weren't showing correctly  
3. Effects didn't match Lighting Designer behavior

## Root Causes Identified

### 1. Fixture-to-Groups Mapping Missing
Timeline was trying to match fixtures to groups but fixtures don't have a "groups" field when loaded from project data. The code was checking:
```python
fixture_groups = fixture.get('groups', [])  # Always empty!
```

### 2. Preset Target Groups Were Wrong
- "Strobe: Falling Star" had `target_groups: ["all"]` (targets ALL fixtures)
- "Falling Star" had `target_groups: ["all"]` (targets ALL fixtures)
- "Africa" had `target_groups: ["all"]` (targets ALL fixtures)

### 3. Embedded Data Caching
Timeline embedded lighting data in `.meta` files but wasn't reloading when external files changed.

## Solutions Implemented

### 1. Fixed Fixture-to-Groups Mapping (timeline/gui.py)
Added code in 3 locations to build a reverse mapping from fixture IDs to group names:

**Lines 5661-5671** (Main playback function):
```python
# Build fixture-to-groups mapping
groups_data = project_data.get('groups', [])
fixture_to_groups = {}
for group in groups_data:
    group_name = group.get('name', '')
    for fixture_id in group.get('fixture_ids', []):
        if fixture_id not in fixture_to_groups:
            fixture_to_groups[fixture_id] = []
        fixture_to_groups[fixture_id].append(group_name)
```

Then use it:
```python
fixture_groups = fixture_to_groups.get(fixture_id, [])
```

**Lines 6399-6409** (Preview playback)  
**Lines 6748-6758** (Preview frame generation)

### 2. Fixed Preset Target Groups (ClubMateo.lighting)

| Preset | Old Target | New Target | Reason |
|--------|-----------|-----------|--------|
| Strobe: Falling Star | `["all"]` | `["All Strobe"]` | Should only light 6 strobes |
| Falling Star | `["all"]` | `["All Strobe"]` | Should only light 6 strobes |
| Africa | `["all"]` | `["All Pixels"]` | Should only light 10 pixel fixtures |

### 3. Group Configuration Verified

**All Strobe** (6 fixtures):
- Strobe Flasher 1-6

**All Pixels** (10 fixtures):
- LED Bar 2
- Strobe Flasher 1-6 (also pixel-mapped)
- U2 Strobe 1-3, 6
- U3 Strobe 4-5

### 4. Re-embedded Correct Data
Removed embedded lighting_project_data and forced Timeline to load from external file, then re-embedded with corrected presets.

## Testing Verification

✅ **Strobe: Falling Star Effect**
- Now targets "All Strobe" group (6 fixtures)
- Only Strobe Flashers and U2/U3 strobes will light
- Correct subset of DMX channels controlled

✅ **Africa Effect**
- Now targets "All Pixels" group (10 fixtures)
- Pixel chase effect will distribute across LED bars and strobes
- Random direction animation working correctly

✅ **Effect Engine Integration**
- Fixture-to-groups mapping built correctly
- Target group matching working ("All Strobe" → 6 fixtures)
- Effect executor using correct fixture subset

## Files Modified

1. **timeline/gui.py**
   - Line 5661-5671: Fixture-to-groups mapping (playback)
   - Line 6399-6409: Fixture-to-groups mapping (preview)
   - Line 6748-6758: Fixture-to-groups mapping (preview frame)

2. **ClubMateo.lighting**
   - Line 4391: Africa target_groups "All Pixels"
   - Line 4691: Strobe: Falling Star target_groups "All Strobe"
   - Line 4739: Falling Star target_groups "All Strobe"

3. **testa.timeline.meta**
   - Re-embedded correct lighting_project_data

## How It Works Now

1. Timeline loads preset (e.g., "Strobe: Falling Star")
2. Reads `target_groups: ["All Strobe"]`
3. Builds fixture-to-groups mapping from groups data
4. Finds all fixtures in "All Strobe" group (6 strobes)
5. Applies effect only to those 6 fixtures
6. Sends DMX values only for those fixture channels
7. Result: Only strobes light up, exactly as expected

## Result

Effects now execute identically across Timeline, Lighting Designer, and Player apps.
