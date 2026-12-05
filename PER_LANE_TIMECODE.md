# Per-Lane Timecode Configuration

## Overview
TimelineEditor now supports **per-lane timecode configuration**, allowing each timecode lane to independently select between SMPTE (audio/LTC) and MTC (MIDI Timecode) sources with dedicated device and frame rate settings.

## Key Features

### 1. **Unified Timecode Architecture**
- Renamed "SMPTE" to "Timecode" throughout the UI
- Each timecode lane can be either:
  - **SMPTE**: Audio-based Linear Timecode (LTC) decoder
  - **MTC**: MIDI Timecode via MIDI input devices

### 2. **Per-Lane Configuration**
Each timecode lane includes:
- **Name**: Custom label for the lane
- **Start Time & Duration**: Timeline position and length
- **Source Selection**: SMPTE or MTC
- **Device Selection**: 
  - SMPTE: Audio input devices (Auto or specific device)
  - MTC: MIDI input devices (Auto or specific device)
- **Frame Rate**: 24, 25, 30, or 29.97 fps
- **Use SMPTE Rate**: Option to sync with SMPTE audio rate
- **Master Lane**: Designate which lane drives the playhead position

### 3. **Visual Indicators**
- **Color Coding**: 
  - SMPTE lanes: Blue (#87CEFA, #4682B4)
  - MTC lanes: Purple (#9370DB, #8B008B)
- **Master Lane**: Thicker outline (3px) with star (★) indicator
- **Lane Labels**: Show name and source type: `"Name [SMPTE]"` or `"Name [MTC]"`

### 4. **Multiple Simultaneous Lanes**
- Run multiple timecode lanes concurrently
- Each lane has an independent listener thread
- One lane can be designated as "master" to drive playhead sync
- Non-master lanes run in parallel for monitoring/reference

## Data Structure

### New Lane Format
```json
{
  "t": 0.0,
  "name": "Timecode",
  "duration": 30.0,
  "source": "smpte",        // "smpte" or "mtc"
  "device": "Auto",          // Device identifier
  "frame_rate": 30.0,        // 24, 25, 30, or 29.97
  "use_smpte_rate": false,   // Sync with SMPTE audio rate
  "is_master": true          // Master lane drives playhead
}
```

### Backward Compatibility
Old timecode files (pre-per-lane) are automatically migrated:
- Missing `source` defaults to `"smpte"`
- Missing `device` defaults to `"Auto"`
- Missing `frame_rate` defaults to `30.0`
- Missing `use_smpte_rate` defaults to `false`
- Missing `is_master` defaults to `false`

## User Workflow

### Creating a Timecode Lane
1. Click "Add SMPTE" button (now renamed to "Add Timecode")
2. Configure lane settings in dialog:
   - Enter lane name
   - Set start time and duration
   - Select source (SMPTE or MTC)
   - Choose device (device list updates based on source)
   - Set frame rate
   - Toggle master lane checkbox
3. Click "Save" to create the lane

### Editing a Timecode Lane
1. Click on a timecode lane in the canvas
2. Edit any settings (including changing source type)
3. Click "Save" to apply changes
   - Listener is automatically restarted with new settings

### Deleting a Timecode Lane
1. Right-click on a timecode lane
2. Select "Delete"
   - Listener is automatically stopped
   - Master lane index is updated if needed

## Implementation Details

### Per-Lane Listeners
- **`_start_timecode_lane_listener(lane_idx)`**: Starts appropriate listener for lane
- **`_start_smpte_lane_listener(lane_idx)`**: Starts SMPTE/LTC decoder for lane
- **`_start_mtc_lane_listener(lane_idx)`**: Starts MTC input listener for lane
- **`_stop_timecode_lane_listener(lane_idx)`**: Stops listener for specific lane
- **`_stop_all_timecode_lane_listeners()`**: Stops all per-lane listeners

### Listener State Management
```python
self.timecode_lane_listeners = {
    lane_idx: {
        "running": True,
        "stream": None,      // SMPTE audio stream
        "handle": None,      // MTC MIDI handle
        "mido_port": None,   // MTC mido port
        "thread": None,
        "lane_idx": lane_idx,
        // ... additional state
    }
}
```

### Master Lane Orchestration
- `self.timecode_master_lane`: Index of current master lane
- When a lane is set as master, all other lanes' `is_master` flags are cleared
- Master lane updates are routed to playhead position
- Non-master lanes run independently for monitoring

## Canvas Rendering
- Lane section renamed from "SMPTE" to "Timecode"
- Each lane shows:
  - Name and source type: `"Input [SMPTE]"` or `"Input [MTC]"`
  - Master indicator: `★` for master lanes
  - Color-coded by source type
  - Thicker outline (3px) for master lanes

## Persistence
- Saved in `.timeline.meta` file as `"smpte_markers"` array
- All new fields are automatically serialized
- Backward compatible with old timeline files
- No migration step required—defaults are applied on load

## Testing
Test script: `test_timecode_lanes.py`
- Verifies data structure
- Tests backward compatibility
- Validates JSON serialization/deserialization

## Benefits
1. **Flexibility**: Choose the best timecode source for each project
2. **Multiple References**: Run SMPTE and MTC simultaneously
3. **Device Management**: Dedicated device selection per lane
4. **Frame Rate Control**: Independent frame rate per lane
5. **Master/Slave**: One lane drives playhead, others monitor
6. **Visual Clarity**: Color coding and labels show source type at a glance
7. **Backward Compatible**: Existing timelines load and migrate automatically

## Future Enhancements
- Full-frame SysEx support for instant MTC lock
- Drop-frame accurate math for 29.97 fps
- Transport toolbar indicator for timecode status
- Per-lane level meters in UI
- Lane grouping/folders for organization
