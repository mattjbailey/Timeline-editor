# Pixel Mapping Feature - Requirements Document

## Overview

Add support for multi-pixel fixtures (LED bars, panels, matrices) with a touch-friendly interface for defining pixel layouts and mapping DMX channels.

**Key Principle:** Use the existing LOCATION tab for canvas positioning. Pixel-mapped fixtures display with their actual pixel count in the location preview.

---

## 1. Core Concepts

### 1.1 Integration with Existing Systems

- **LOCATION Tab** = The canvas. Fixture positions determine where pixels render.
- **Pixel fixtures** show multiple pixels in the location preview (not just one dot).
- **Effects** use location_x and location_y combined with pixel grid position.
- **No separate canvas editor** - everything lives in existing fixture/location systems.

### 1.2 How It Works

```
CURRENT (non-pixel fixture):
    Location Preview:       Effect Application:
    ┌─────────────────┐    
    │        ●        │     Single dimmer/color
    │    (Spot 1)     │     
    └─────────────────┘    

NEW (pixel-mapped fixture):
    Location Preview:       Effect Application:
    ┌─────────────────┐    
    │   ████████████  │     8 individual pixels,
    │   (LED Bar 1)   │     each with own dimmer/color
    └─────────────────┘    
```

---

## 2. Fixture Profile Changes

### 2.1 New Fixture Properties

```python
# On the Fixture model
is_pixel_mapped: bool = False
pixel_width: int = 1           # Number of pixels horizontally
pixel_height: int = 1          # Number of pixels vertically (1 for bars)
channels_per_pixel: int = 3    # 1=Dimmer, 3=RGB, 4=RGBW
pixel_channel_order: list[str] = ["red", "green", "blue"]
pixel_layout: str = "ltr"      # ltr, rtl, snake, zigzag, custom
pixel_start_channel: int = 0   # Offset from base address for first pixel
pixel_channel_map: list[dict]  # Manual per-pixel channel mapping (for custom)
```

### 2.2 Pixel Size in Location Preview

The fixture's visual size in LOCATION should reflect the pixel count:

```python
# Visual width/height calculation
fixture_visual_width = pixel_width * pixel_size_multiplier
fixture_visual_height = pixel_height * pixel_size_multiplier

# User can adjust pixel_size_multiplier to fit their stage layout
```

---

## 3. Touch-Friendly Pixel Mapping UI

### 3.1 Fixture Editor - "Pixel Configuration" Section

When editing/adding a fixture:

```
┌─────────────────────────────────────────────────────────────┐
│  FIXTURE SETTINGS                                           │
├─────────────────────────────────────────────────────────────┤
│                                                             │
│  Name: [ LED Bar 1                    ]                     │
│  Profile: [ Generic RGB Bar ▼ ]                             │
│  Universe: [ 1 ]   Start Address: [ 1 ]                     │
│                                                             │
├─────────────────────────────────────────────────────────────┤
│  ☑ This fixture has addressable pixels                      │
├─────────────────────────────────────────────────────────────┤
│                                                             │
│  PIXEL GRID SIZE                                            │
│                                                             │
│     Width:   [ - ]  [   8   ]  [ + ]   pixels              │
│     Height:  [ - ]  [   1   ]  [ + ]   pixels              │
│                                                             │
│     Total Pixels: 8                                         │
│                                                             │
├─────────────────────────────────────────────────────────────┤
│  CHANNELS PER PIXEL                                         │
│                                                             │
│     ┌─────────┐  ┌─────────┐  ┌─────────┐  ┌─────────┐     │
│     │    1    │  │    3    │  │    4    │  │ Custom  │     │
│     │ Dimmer  │  │   RGB   │  │  RGBW   │  │   ...   │     │
│     │  Only   │  │  ████   │  │  ████   │  │         │     │
│     └─────────┘  └─────────┘  └─────────┘  └─────────┘     │
│                   ▲ selected                                │
│                                                             │
│     Channel Order: [ R ][ G ][ B ]  (tap to change)        │
│                                                             │
├─────────────────────────────────────────────────────────────┤
│  PIXEL CHANNEL TABLE                        [Auto-Fill]     │
│                                                             │
│  ┌──────┬───────┬───────┬───────┬───────────────────────┐  │
│  │Pixel │  Red  │ Green │ Blue  │ (DMX offset from base)│  │
│  ├──────┼───────┼───────┼───────┼───────────────────────┤  │
│  │  1   │   0   │   1   │   2   │                       │  │
│  │  2   │   3   │   4   │   5   │                       │  │
│  │  3   │   6   │   7   │   8   │                       │  │
│  │  4   │   9   │  10   │  11   │                       │  │
│  │  5   │  12   │  13   │  14   │                       │  │
│  │  6   │  15   │  16   │  17   │                       │  │
│  │  7   │  18   │  19   │  20   │                       │  │
│  │  8   │  21   │  22   │  23   │                       │  │
│  └──────┴───────┴───────┴───────┴───────────────────────┘  │
│                                                             │
│  Tap any cell to edit. Total channels used: 24             │
│                                                             │
│  Starting Channel Offset: [  0  ]                          │
│  (First pixel starts at base address + this offset)        │
│                                                             │
└─────────────────────────────────────────────────────────────┘
```

### 3.2 Auto-Fill Options

```
┌─────────────────────────────────────────────────────────────┐
│  AUTO-FILL PIXEL CHANNELS                                   │
├─────────────────────────────────────────────────────────────┤
│                                                             │
│  Fill Pattern:                                              │
│                                                             │
│  ┌─────────────┐  ┌─────────────┐  ┌─────────────┐         │
│  │ Sequential  │  │   Snake     │  │   Zigzag    │         │
│  │ 1→2→3→4→5  │  │ 1→2→3→4    │  │ 1→2→3→4    │         │
│  │             │  │ 8←7←6←5    │  │ 5→6→7→8    │         │
│  │ (L to R)    │  │ (alternates)│  │ (diagonal)  │         │
│  └─────────────┘  └─────────────┘  └─────────────┘         │
│                                                             │
│  [ Fill Table ]    [ Clear Table ]                         │
│                                                             │
└─────────────────────────────────────────────────────────────┘
```

### 3.3 Visual Grid Editor (Alternative to Table)

For 2D matrices, a visual grid might be easier:

```
┌─────────────────────────────────────────────────────────────┐
│  VISUAL PIXEL MAPPER                                        │
├─────────────────────────────────────────────────────────────┤
│                                                             │
│  Tap a pixel to select, then set its channels:              │
│                                                             │
│  ┌────┬────┬────┬────┬────┬────┬────┬────┐                 │
│  │ 1  │ 2  │ 3  │ 4  │ 5  │ 6  │ 7  │ 8  │   Row 1        │
│  │0-2 │3-5 │6-8 │9-11│    │    │    │    │                 │
│  └────┴────┴────┴────┴────┴────┴────┴────┘                 │
│                     ▲                                       │
│               (selected)                                    │
│                                                             │
│  SELECTED PIXEL: 4                                          │
│  ┌──────────────────────────────────────────┐              │
│  │  Red Channel:   [  9  ]  [ + ][ - ]     │              │
│  │  Green Channel: [ 10  ]  [ + ][ - ]     │              │
│  │  Blue Channel:  [ 11  ]  [ + ][ - ]     │              │
│  └──────────────────────────────────────────┘              │
│                                                             │
│  [ ← Prev Pixel ]        [ Next Pixel → ]                  │
│                                                             │
└─────────────────────────────────────────────────────────────┘
```

---

## 4. Location Tab Integration

### 4.1 Pixel Fixture Display in Location Preview

When a pixel-mapped fixture is in the location view:

```
BEFORE (current - single dot):
┌────────────────────────────────────────────┐
│                                            │
│              ●                             │
│          LED Bar 1                         │
│                                            │
└────────────────────────────────────────────┘

AFTER (pixel-mapped - shows pixel grid):
┌────────────────────────────────────────────┐
│                                            │
│         ████████████████                   │
│          LED Bar 1                         │
│                                            │
└────────────────────────────────────────────┘

For 2D fixtures (e.g., 4x4 panel):
┌────────────────────────────────────────────┐
│                                            │
│              ████                          │
│              ████                          │
│              ████                          │
│              ████                          │
│            Panel 1                         │
│                                            │
└────────────────────────────────────────────┘
```

### 4.2 Drag-to-Resize Fixture (Like an Image)

Pixel fixtures should be resizable by dragging, similar to resizing an image:

```
┌──────────────────────────────────────────────────────────────┐
│  LOCATION PREVIEW                                            │
├──────────────────────────────────────────────────────────────┤
│                                                              │
│         ┌─────────────────────────────┐                     │
│         │ ████████████████████████████ │ ○  ← Corner handle │
│         └─────────────────────────────┘                     │
│                LED Bar 1                                     │
│                                                              │
│  INTERACTION:                                                │
│  • Drag fixture body → moves position (X, Y)                │
│  • Drag corner handles → resizes width/height               │
│  • Drag edge handles → resize one dimension only            │
│                                                              │
│         ○────────────────────────────○                      │
│         │                            │                       │
│         ○           ████████         ○  ← Edge handles      │
│         │                            │                       │
│         ○────────────────────────────○                      │
│                                                              │
│  HANDLES:                                                    │
│  ○ Corner = resize both width & height (maintains aspect)   │
│  ○ Edge = resize width OR height only                       │
│                                                              │
│  Hold SHIFT while dragging corner → free resize (no aspect) │
│                                                              │
└──────────────────────────────────────────────────────────────┘
```

### 4.3 Fixture Properties Panel (Alternative to Dragging)

For precise control, a properties panel is also available:

```
┌─────────────────────────────────────────────────────────────┐
│  FIXTURE PROPERTIES: LED Bar 1                              │
├─────────────────────────────────────────────────────────────┤
│                                                             │
│  Position X:  [ 0.25 ]    Position Y:  [ 0.10 ]            │
│                                                             │
│  Width:       [ 0.50 ]    Height:      [ 0.05 ]            │
│                                                             │
│  Rotation:    [0°] [90°] [180°] [270°]                     │
│                                                             │
│  ☑ Lock Aspect Ratio                                       │
│                                                             │
│  [ Reset Size ]  [ Match Selection ]                       │
│                                                             │
└─────────────────────────────────────────────────────────────┘
```

### 4.4 Location Preview with Effect Running

When effects run, the location preview shows actual pixel colors:

```
┌────────────────────────────────────────────┐
│                                            │
│    ░░░███████░░░░░░   ← LED Bar 1         │
│         (chase effect traveling)           │
│                                            │
│    ██████████████████ ← LED Bar 2         │
│         (rainbow spread)                   │
│                                            │
│          ●  ●  ●  ●   ← Spots (regular)   │
│                                            │
└────────────────────────────────────────────┘
```

---

## 5. Effect Engine Changes

### 5.1 Pixel-Aware Effect Rendering

Effects need to iterate over each pixel, using canvas position:

```python
def apply_effect_to_fixture(fixture, effect, phase):
    if fixture.is_pixel_mapped:
        # Iterate over each pixel
        for py in range(fixture.pixel_height):
            for px in range(fixture.pixel_width):
                # Calculate this pixel's canvas position
                # (fixture location + pixel offset within fixture)
                pixel_canvas_x = fixture.location_x + (px / fixture.pixel_width) * fixture.visual_width
                pixel_canvas_y = fixture.location_y + (py / fixture.pixel_height) * fixture.visual_height
                
                # Calculate color based on canvas position
                color = calculate_effect_color(pixel_canvas_x, pixel_canvas_y, effect, phase)
                
                # Set this pixel's DMX channels
                set_pixel_channels(fixture, px, py, color)
    else:
        # Traditional single-fixture behavior
        apply_single_fixture(fixture, effect, phase)
```

### 5.2 Cross-Fixture Effects

When multiple pixel fixtures are positioned, effects naturally span across them:

```
Stage Layout:
    LED Bar 1 at x=0.0 to 0.30
    LED Bar 2 at x=0.35 to 0.65
    LED Bar 3 at x=0.70 to 1.0

Horizontal Chase Effect:
    Phase 0.0: ███░░░░░  ░░░░░░░░  ░░░░░░░░   (left lit)
    Phase 0.3: ░░░░░░░░  ░░░███░░  ░░░░░░░░   (center lit)  
    Phase 0.6: ░░░░░░░░  ░░░░░░░░  ░░░░░███   (right lit)

The effect naturally travels across all three bars because
it uses the canvas X position (0.0 to 1.0).
```

### 5.3 Effect Mode Toggle

In CREATE tab, when targeting pixel fixtures:

```
┌─────────────────────────────────────────────────────────────┐
│  PIXEL EFFECT MODE                                          │
├─────────────────────────────────────────────────────────────┤
│                                                             │
│  ● Per-Fixture     ○ Across Stage (Canvas)                 │
│                                                             │
│  Per-Fixture: Each bar runs its own chase independently    │
│  Across Stage: Chase travels across ALL bars as one        │
│                                                             │
└─────────────────────────────────────────────────────────────┘
```

---

## 6. Table-Based Pixel Configuration UI

### 6.1 Rows and Columns Grid Definition

The user wants to define pixel layouts using a table interface with rows and columns:

```
┌─────────────────────────────────────────────────────────────┐
│  PIXEL GRID DEFINITION                                      │
├─────────────────────────────────────────────────────────────┤
│                                                             │
│  Define the pixel grid for this fixture:                    │
│                                                             │
│  Rows:    [ - ]  [   2   ]  [ + ]                          │
│  Columns: [ - ]  [   8   ]  [ + ]                          │
│                                                             │
│  Total Pixels: 16       Channels per Pixel: 3 (RGB)        │
│  Total Channels: 48                                         │
│                                                             │
│  ┌─────────────────────────────────────────────────────┐   │
│  │   PIXEL CHANNEL MAPPING TABLE                       │   │
│  ├──────┬──────┬──────┬──────┬──────┬──────────────────┤   │
│  │ Row  │ Col  │ Pixel│  R   │  G   │  B   │ Preview  │   │
│  ├──────┼──────┼──────┼──────┼──────┼──────┼──────────┤   │
│  │  1   │  1   │   1  │   0  │   1  │   2  │   ████   │   │
│  │  1   │  2   │   2  │   3  │   4  │   5  │   ████   │   │
│  │  1   │  3   │   3  │   6  │   7  │   8  │   ████   │   │
│  │  1   │  4   │   4  │   9  │  10  │  11  │   ████   │   │
│  │  1   │  5   │   5  │  12  │  13  │  14  │   ████   │   │
│  │  1   │  6   │   6  │  15  │  16  │  17  │   ████   │   │
│  │  1   │  7   │   7  │  18  │  19  │  20  │   ████   │   │
│  │  1   │  8   │   8  │  21  │  22  │  23  │   ████   │   │
│  │  2   │  1   │   9  │  24  │  25  │  26  │   ████   │   │
│  │  2   │  2   │  10  │  27  │  28  │  29  │   ████   │   │
│  │ ...  │ ...  │ ...  │ ...  │ ...  │ ...  │   ...    │   │
│  └──────┴──────┴──────┴──────┴──────┴──────┴──────────┘   │
│                                                             │
│  [Auto-Fill Sequential]  [Auto-Fill Snake]  [Clear All]    │
│                                                             │
└─────────────────────────────────────────────────────────────┘
```

### 6.2 Editable Table Cells with Test Button

- User can tap any cell to edit the channel number
- Cells are highlighted in red if channels overlap/conflict
- **TEST button** per row - flashes that pixel on the physical fixture to verify correct mapping
- Preview column shows live color output from that pixel

```
┌─────────────────────────────────────────────────────────────┐
│   PIXEL CHANNEL MAPPING TABLE                               │
├──────┬──────┬──────┬──────┬──────┬──────┬─────────┬────────┤
│ Row  │ Col  │ Pixel│  R   │  G   │  B   │ Preview │  Test  │
├──────┼──────┼──────┼──────┼──────┼──────┼─────────┼────────┤
│  1   │  1   │   1  │   0  │   1  │   2  │   ████  │ [TEST] │
│  1   │  2   │   2  │   3  │   4  │   5  │   ████  │ [TEST] │
│  1   │  3   │   3  │   6  │   7  │   8  │   ████  │ [TEST] │
│  1   │  4   │   4  │   9  │  10  │  11  │   ████  │ [TEST] │
│  1   │  5   │   5  │  12  │  13  │  14  │   ████  │ [TEST] │
│  1   │  6   │   6  │  15  │  16  │  17  │   ████  │ [TEST] │
│  1   │  7   │   7  │  18  │  19  │  20  │   ████  │ [TEST] │
│  1   │  8   │   8  │  21  │  22  │  23  │   ████  │ [TEST] │
└──────┴──────┴──────┴──────┴──────┴──────┴─────────┴────────┘

[TEST] button behavior:
- Tap: Flashes that pixel WHITE for 1 second on the physical fixture
- Long press: Holds the pixel ON until released
- This helps verify the channel mapping is correct for each position
```

### 6.3 Editing a Single Pixel
│                                                             │
│  Red Channel:    [ 12 ]   [ - ][ + ]                       │
│  Green Channel:  [ 13 ]   [ - ][ + ]                       │
│  Blue Channel:   [ 14 ]   [ - ][ + ]                       │
│                                                             │
│  Quick Set: (base channel for this pixel)                  │
│  Start at: [ 12 ]  → Sets R=12, G=13, B=14                │
│                                                             │
│  [ Apply ]  [ Cancel ]                                      │
│                                                             │
└─────────────────────────────────────────────────────────────┘
```

### 6.3 Table View vs Visual Grid View

Toggle between table editing and visual grid:

```
┌─────────────────────────────────────────────────────────────┐
│  VIEW:  [● Table]  [○ Visual Grid]                         │
├─────────────────────────────────────────────────────────────┤
│                                                             │
│  VISUAL GRID (shows pixel arrangement):                     │
│                                                             │
│  Row 1:  ┌────┐┌────┐┌────┐┌────┐┌────┐┌────┐┌────┐┌────┐  │
│          │ 1  ││ 2  ││ 3  ││ 4  ││ 5  ││ 6  ││ 7  ││ 8  │  │
│          │0-2 ││3-5 ││6-8 ││9-11││12-1││15-1││18-2││21-2│  │
│          └────┘└────┘└────┘└────┘└────┘└────┘└────┘└────┘  │
│                                                             │
│  Row 2:  ┌────┐┌────┐┌────┐┌────┐┌────┐┌────┐┌────┐┌────┐  │
│          │ 9  ││10  ││11  ││12  ││13  ││14  ││15  ││16  │  │
│          │24-2││27-2││30-3││33-3││36-3││39-4││42-4││45-4│  │
│          └────┘└────┘└────┘└────┘└────┘└────┘└────┘└────┘  │
│                                                             │
│  Tap any pixel to edit its channel mapping.                │
│                                                             │
└─────────────────────────────────────────────────────────────┘
```

---

## 7. Location Tab Integration (Pixel Preview)

### 7.1 Pixel Fixtures Show Multiple Pixels

When a fixture is pixel-mapped, the LOCATION preview renders it with its actual pixel count instead of a single dot:

```
BEFORE (standard fixture):
┌──────────────────────────────────────────────────┐
│                                                  │
│                    ●                             │
│               (LED Bar 1)                        │
│                                                  │
│         ●           ●           ●               │
│      (Spot 1)    (Spot 2)    (Spot 3)          │
│                                                  │
└──────────────────────────────────────────────────┘

AFTER (pixel-mapped fixture):
┌──────────────────────────────────────────────────┐
│                                                  │
│         ████████████████████████                │
│               (LED Bar 1)                        │
│         8 individual pixels visible             │
│                                                  │
│         ●           ●           ●               │
│      (Spot 1)    (Spot 2)    (Spot 3)          │
│                                                  │
└──────────────────────────────────────────────────┘
```

### 7.2 Live Effect Preview in Location

When effects are running, the LOCATION preview shows actual pixel colors:

```
┌──────────────────────────────────────────────────┐
│                                                  │
│    ░░░████████░░░░░░░░░░░░░░░░                  │
│         ^ chase effect position                  │
│                                                  │
│    ████░░░░████░░░░████░░░░████                 │
│         ^ alternating pattern                    │
│                                                  │
│         ●           ●           ●               │
│        red       green       blue               │
│                                                  │
└──────────────────────────────────────────────────┘
```

*Note: Drag-to-resize functionality is covered in Section 4.2*

---

## 8. Timeline Editor & Player Support

**CRITICAL REQUIREMENT:** Pixel mapping must work across all three applications:
1. **Lighting Designer** - Create and preview pixel effects
2. **Timeline Editor** - Record and playback pixel effects with timecode
3. **Player** - Standalone playback of shows with pixel effects

### 8.1 Shared Components

All three apps should use the same core modules:

```
┌─────────────────────────────────────────────────────────────┐
│                    SHARED ARCHITECTURE                       │
├─────────────────────────────────────────────────────────────┤
│                                                             │
│   lighting_designer/              timeline/                 │
│   ├── models.py          ←──────→ gui.py                   │
│   │   (Fixture model)             (uses same Fixture)      │
│   │                                                         │
│   ├── effect_engine.py   ←──────→ effect rendering         │
│   │   (pixel effects)             (same engine)            │
│   │                                                         │
│   └── dmx_output.py      ←──────→ playback                 │
│       (pixel DMX)                 (same output)            │
│                                                             │
└─────────────────────────────────────────────────────────────┘
```

### 8.2 Project File Format

Pixel mapping configuration must be saved/loaded correctly:

```python
# In .lighting project file:
{
    "fixtures": [
        {
            "id": "led_bar_1",
            "name": "LED Bar 1",
            "universe": 1,
            "start_address": 1,
            "is_pixel_mapped": True,
            "pixel_rows": 1,
            "pixel_columns": 8,
            "channels_per_pixel": 3,
            "pixel_channel_table": [
                {"row": 1, "col": 1, "pixel_num": 1, "red": 0, "green": 1, "blue": 2},
                {"row": 1, "col": 2, "pixel_num": 2, "red": 3, "green": 4, "blue": 5},
                # ... etc
            ],
            "visual_width": 0.4,
            "visual_height": 0.05,
            "location_x": 0.3,
            "location_y": 0.1
        }
    ],
    "presets": [
        {
            "name": "Pixel Chase",
            "effect_parameters": {
                "pixel_effect": "chase",
                "pixel_direction": "forward",
                "pixel_width": 2,
                "pixel_tail_fade": 0.5
            }
        }
    ]
}
```

### 8.3 Timeline Editor Requirements

The Timeline Editor (`timeline/gui.py`) must:

1. **Load pixel fixture definitions** from project files
2. **Render pixel effects** in the preview window (same as Lighting Designer)
3. **Output correct DMX** for each pixel based on channel mapping
4. **Record pixel effect states** to timeline events
5. **Playback pixel effects** synchronized to timecode/audio

```
┌─────────────────────────────────────────────────────────────┐
│  TIMELINE EDITOR - Pixel Support                            │
├─────────────────────────────────────────────────────────────┤
│                                                             │
│  PREVIEW WINDOW:                                            │
│  ┌────────────────────────────────────────────────────┐    │
│  │                                                    │    │
│  │     ░░░████████░░░░░░  ← LED Bar with chase       │    │
│  │                                                    │    │
│  │         ●    ●    ●    ← Regular spots            │    │
│  │                                                    │    │
│  └────────────────────────────────────────────────────┘    │
│                                                             │
│  TIMELINE:                                                  │
│  ┌────────────────────────────────────────────────────┐    │
│  │ 00:00   00:30   01:00   01:30   02:00              │    │
│  │ ├───────┼───────┼───────┼───────┼                 │    │
│  │ │▓▓▓▓▓▓▓│░░░░░░░│▓▓▓▓▓▓▓│░░░░░░░│  LED Bar 1     │    │
│  │ │ chase │ static│rainbow│ off   │                 │    │
│  │ ├───────┼───────┼───────┼───────┼                 │    │
│  └────────────────────────────────────────────────────┘    │
│                                                             │
└─────────────────────────────────────────────────────────────┘
```

### 8.4 Player Requirements

The standalone Player (`player_main.py`) must:

1. **Load projects** with pixel fixture definitions
2. **Play back effects** without the full Lighting Designer UI
3. **Output correct DMX** to all pixels
4. **Support all pixel effect types** (chase, rainbow, etc.)

### 8.5 DMX Output for Pixel Fixtures

When outputting DMX, the system must iterate through each pixel:

```python
def output_pixel_fixture_dmx(fixture, color_data):
    """
    Output DMX for a pixel-mapped fixture.
    
    color_data = list of RGB tuples, one per pixel
    e.g., [(255, 0, 0), (0, 255, 0), (0, 0, 255), ...]
    """
    for pixel_info in fixture.pixel_channel_table:
        pixel_idx = pixel_info["pixel_num"] - 1
        if pixel_idx < len(color_data):
            r, g, b = color_data[pixel_idx]
            
            # Get channel offsets for this pixel
            r_ch = fixture.start_address + pixel_info["red"]
            g_ch = fixture.start_address + pixel_info["green"]
            b_ch = fixture.start_address + pixel_info["blue"]
            
            # Send to DMX
            dmx_buffer[r_ch] = r
            dmx_buffer[g_ch] = g
            dmx_buffer[b_ch] = b
```

### 8.6 Effect Engine Sharing

The same `effect_engine.py` should be used by all apps:

```python
# lighting_designer/effect_engine.py

def calculate_pixel_effect(fixture, effect_params, phase):
    """
    Calculate colors for each pixel in a fixture.
    
    Returns: list of (R, G, B) tuples, one per pixel
    """
    colors = []
    total_pixels = fixture.pixel_rows * fixture.pixel_columns
    
    for i in range(total_pixels):
        # Normalize position (0.0 to 1.0)
        norm_pos = i / max(1, total_pixels - 1)
        
        if effect_params.pixel_effect == "chase":
            color = calculate_chase_pixel(norm_pos, phase, effect_params)
        elif effect_params.pixel_effect == "rainbow_spread":
            color = calculate_rainbow_pixel(norm_pos, phase, effect_params)
        else:
            color = (0, 0, 0)
        
        colors.append(color)
    
    return colors
```

---

## 9. Implementation Phases (Revised)

### Phase 1: Pixel Mapping Foundation ★ (Start Here)
- [ ] Add pixel mapping fields to Fixture model (`models.py`)
- [ ] Create "☑ This fixture has addressable pixels" checkbox in fixture editor
- [ ] Build table-based pixel channel mapping UI (rows × columns)
- [ ] Add TEST button per pixel row (flashes pixel on physical fixture)
- [ ] Auto-fill sequential and snake patterns
- [ ] Store/load pixel configuration in project files
- [ ] Update LOCATION preview to show pixel fixtures with multiple pixels
- [ ] Add drag-to-resize for pixel fixtures in LOCATION (like resizing an image)

### Phase 2: Basic Pixel Effects (Lighting Designer)
- [ ] Modify effect engine to iterate over pixels within a fixture
- [ ] Implement "Pixel Chase" effect
- [ ] Implement "Rainbow Spread" effect
- [ ] Add pixel effect controls to CREATE tab
- [ ] Live preview of pixel effects in LOCATION

### Phase 3: Timeline Editor & Player Integration ★★
- [ ] Timeline Editor: Load pixel fixture definitions from project
- [ ] Timeline Editor: Render pixel effects in preview window
- [ ] Timeline Editor: Output correct DMX per pixel channel
- [ ] Timeline Editor: Record/playback pixel effect states
- [ ] Player: Load and play pixel effects
- [ ] Player: Support all pixel effect types
- [ ] Ensure effect_engine.py is shared between all apps

### Phase 4: Cross-Fixture Effects
- [ ] Effects use fixture location_x/location_y for spanning
- [ ] Horizontal wipe across all fixtures based on X position
- [ ] Vertical wipe based on Y position
- [ ] Effect mode toggle: Per-Fixture vs Across Stage

### Phase 5: Advanced Effects
- [ ] Radial Burst (from center)
- [ ] Diagonal Wave
- [ ] Plasma
- [ ] Comet / Scanner
- [ ] Sparkle
- [ ] Fire

### Phase 6: Media Mapping (Future)
- [ ] Import images
- [ ] Basic video playback
- [ ] Text/marquee rendering

---

## 10. Data Model Summary

### 9.1 Fixture Model Additions

```python
@dataclass
class Fixture:
    # ... existing fields ...
    
    # Existing location fields (already present)
    location_x: float = 0.5    # Position on stage (0.0 to 1.0)
    location_y: float = 0.5    # Position on stage (0.0 to 1.0)
    
    # NEW: Pixel mapping fields
    is_pixel_mapped: bool = False
    pixel_rows: int = 1              # Number of rows in grid
    pixel_columns: int = 1           # Number of columns in grid
    channels_per_pixel: int = 3      # 1=Dimmer, 3=RGB, 4=RGBW
    pixel_channel_order: list[str] = field(default_factory=lambda: ["red", "green", "blue"])
    pixel_layout: str = "sequential"  # sequential, snake, custom
    pixel_channel_offset: int = 0     # First pixel starts at base + offset
    pixel_channel_table: list[dict] = field(default_factory=list)  # Per-pixel channel mapping
    
    # NEW: Visual size in LOCATION preview
    visual_width: float = 0.1   # Width as percentage of stage (0.0 to 1.0)
    visual_height: float = 0.05 # Height as percentage of stage (0.0 to 1.0)
    rotation: int = 0           # 0, 90, 180, 270 degrees
```

### 9.2 Pixel Channel Table Format

```python
# pixel_channel_table is a list of dicts, one per pixel:
[
    {"row": 1, "col": 1, "pixel_num": 1, "red": 0, "green": 1, "blue": 2},
    {"row": 1, "col": 2, "pixel_num": 2, "red": 3, "green": 4, "blue": 5},
    {"row": 1, "col": 3, "pixel_num": 3, "red": 6, "green": 7, "blue": 8},
    # ... etc
]

# For RGBW:
[
    {"row": 1, "col": 1, "pixel_num": 1, "red": 0, "green": 1, "blue": 2, "white": 3},
    # ...
]

# For Dimmer only:
[
    {"row": 1, "col": 1, "pixel_num": 1, "dimmer": 0},
    {"row": 1, "col": 2, "pixel_num": 2, "dimmer": 1},
    # ...
]
```

### 10.3 EffectParameters Additions

```python
@dataclass
class EffectParameters:
    # ... existing fields ...
    
    # NEW: Pixel effect settings
    pixel_effect: str = "none"  # chase, rainbow_spread, gradient, etc.
    pixel_direction: str = "forward"  # forward, reverse, bounce, alternate
    pixel_width: int = 1  # Width of effect in pixels (chase head size)
    pixel_tail_fade: float = 0.5  # 0-1, how much tail fades
    pixel_effect_mode: str = "per_fixture"  # per_fixture, across_stage
```

---

## 11. Summary of Requirements

### Core Requirements:

| Requirement | Description |
|-------------|-------------|
| **Table-based mapping** | Define rows × columns, edit channel numbers per pixel |
| **TEST button** | Flash individual pixels to verify mapping |
| **Drag-to-resize** | Resize fixtures in LOCATION by dragging handles |
| **Multi-app support** | Lighting Designer, Timeline Editor, and Player all support pixel effects |
| **Shared effect engine** | Same `effect_engine.py` used by all apps |
| **Project file storage** | Pixel config saved/loaded with .lighting files |

### UI Requirements:

| Area | Requirement |
|------|-------------|
| Fixture Editor | Checkbox "This fixture has addressable pixels" |
| Fixture Editor | Rows/columns inputs |
| Fixture Editor | Channel mapping table with TEST button per row |
| Fixture Editor | Auto-fill (sequential, snake) |
| LOCATION | Pixel fixtures render with multiple pixels (not single dot) |
| LOCATION | Drag handles to resize fixtures |
| LOCATION | Live preview of pixel effects |
| CREATE | Pixel effect type selector (chase, rainbow, etc.) |
| CREATE | Direction, width, tail fade controls |

### Technical Requirements:

| Component | Requirement |
|-----------|-------------|
| `models.py` | Add pixel mapping fields to Fixture dataclass |
| `effect_engine.py` | Add pixel effect calculations |
| `dmx_output.py` | Iterate pixels and output per-channel |
| `timeline/gui.py` | Load pixel configs, render preview, output DMX |
| `player_main.py` | Load and play pixel effects |
| Project files | Save/load pixel_channel_table |

---

## 12. Ready to Implement?

The requirements are defined. We can discuss any additional details or I can start implementing Phase 1.

**Phase 1 deliverables:**
1. Fixture model updates (`pixel_rows`, `pixel_columns`, `pixel_channel_table`, etc.)
2. Fixture editor UI with table-based channel mapping
3. TEST button functionality
4. LOCATION preview showing pixel fixtures with proper size
5. Drag-to-resize handles in LOCATION
6. Save/load pixel configuration

Let me know:
- Any requirements to add or change?
- Ready to start implementation?
- Want to discuss any specific technical approach?

---

*Document Version: 2.0*
*Last Updated: Based on user feedback*
*Focus: 1D LED bars, table-based UI, drag-to-resize, multi-app support*
- Discuss any technical details

---

*Document last updated based on user feedback:*
- *Pixel mapping as Phase 1 priority*
- *Use existing LOCATION tab for fixture positioning*
- *Show multiple pixels in location preview (not single dot)*
- *Table-based UI for defining rows × columns*
- *Fixture size adjustment for proper visual scaling*
