# Lighting Designer - Design Specification

> **Status:** Planning Phase  
> **Last Updated:** January 8, 2026  
> **Related:** TimelineEditor integration

---

## Overview

A standalone application for designing and controlling DMX lighting fixtures with AI-assisted effect creation. Presets created here can be exported and triggered from the Timeline Editor.

---

## Core Principles

1. **Simplicity First** - Make lighting control accessible to non-technical users
2. **Touchscreen-Friendly** - Every control designed for touch interaction (large targets, proper spacing)
3. **AI-Assisted** - Natural language effect creation ("slow blue pulse")
4. **Offline-First** - Local AI processing, no internet required
5. **No Built-in Preview** - Use external visualizers via Art-Net output
6. **Venue Independent** - Presets based on roles/groups, not addresses
7. **Integration** - Seamless workflow with Timeline Editor

---

## Architecture

```
┌─────────────────────────┐     ┌─────────────────────────┐
│   Lighting Designer     │     │   Timeline Editor       │
├─────────────────────────┤     ├─────────────────────────┤
│ • Patch fixtures        │     │ • Audio/Video timeline  │
│ • Create effects (AI)   │────▶│ • Import .lighting file │
│ • Live DMX output       │     │ • Lighting preset lane  │
│ • Save presets          │◀────│ • Trigger presets       │
│ • Export .lighting      │     │ • Art-Net playback      │
└──────────┬──────────────┘     └─────────────────────────┘
           │
           ▼ Art-Net
┌─────────────────────────┐
│ External Visualizer     │
│ (Capture, MA3D, L8,     │
│  EasyView Connect)      │
└─────────────────────────┘
```

---

## Fixture Management

### Fixture Library
- **Source:** Open Fixture Library (OFL) - open source, 2000+ fixtures
- **Format:** JSON definitions with channel mappings
- **Features:** Search, browse by manufacturer, import custom definitions

### Patching
- Assign fixtures to Universe + Start Address
- Quantity support (auto-addresses multiple fixtures)
- Fixture modes (different channel counts per mode)

### Groups / Roles
- User-defined groups: "Front Wash", "Back Light", "Spots", "Effects"
- Control by role, not individual fixture
- Same preset works across different venues

### Export Formats (for visualizers)
| Format | Target Apps | Notes |
|--------|-------------|-------|
| MVR | MA3, Capture, Vectorworks, Depence | Industry standard |
| GDTF | MA3, Capture, others | Fixture definitions |
| CSV | Universal | Simple fallback |

---

## Effect Creation

### Methods

1. **AI Natural Language**
   - User types: "slow blue pulse on back wash"
   - AI interprets → generates effect parameters
   - User can refine: "make it faster"

2. **Manual Controls**
   - Sliders, color pickers, dropdowns
   - Direct parameter adjustment

3. **Live Recording** (future)
   - Record slider movements in real-time
   - Capture as automation curves

### Effect Parameters
```json
{
  "name": "Blue Pulse",
  "target": "Back Wash",
  "color": "#0066FF",
  "effect_type": "pulse",
  "speed": 3.0,
  "intensity_range": [50, 100],
  "fade_in": 1.0
}
```

### Available Effect Types
- Static (fixed color/intensity)
- Fade (transition to new state)
- Pulse / Breathe (oscillate intensity)
- Strobe (fast on/off)
- Chase (sequential across fixtures)
- Rainbow (color cycle)
- Audio Reactive (future)

---

## Color System

### The Core Problem

Different fixtures handle color differently:
- **RGB/CMY fixtures** - Can mix any color
- **Color wheel fixtures** - Limited to fixed gobo colors
- **Single color fixtures** - Cannot change (e.g., amber par cans)

**Our solution:** Intelligent color routing that makes them all work together.

### Fixture Color Classification

During patching, each fixture declares its color capability:

```
┌─────────────────────────────────────────────────────────────┐
│ Color Type: [Color Mixing ▼]                                │
│                                                             │
│ ○ Color Mixing (RGB/RGBW/RGBA/CMY)                         │
│   └─ Channels auto-detected from fixture profile           │
│                                                             │
│ ○ Color Wheel (Fixed Colors)                               │
│   └─ Define available colors:                              │
│      [Red] [Orange] [Blue] [Cyan] [Green] [White] [+]      │
│                                                             │
│ ○ Single Color (No control)                                │
│   └─ This fixture is: [Amber ▼]                            │
│                                                             │
│ ○ No Color (Dimmer only)                                   │
└─────────────────────────────────────────────────────────────┘
```

### Color Routing System

When user picks a color, system routes to each fixture type:

```
Target Color: #FF6B35 (Sunset Orange)
         ↓
┌────────────────────────────────────────────────────────────┐
│ Color Router                                               │
├────────────────────────────────────────────────────────────┤
│                                                            │
│ RGB Fixtures:        → Send R:255, G:107, B:53            │
│                                                            │
│ CMY Fixtures:        → Convert to C:0, M:148, Y:202       │
│                                                            │
│ RGBW Fixtures:       → Calculate optimal RGBW mix         │
│                                                            │
│ Color Wheel:         → Find closest: "Orange" (slot 3)    │
│                        Distance: 8% (excellent match)      │
│                                                            │
│ Single Color Amber:  → Full intensity (perfect match!)    │
│                                                            │
└────────────────────────────────────────────────────────────┘
```

### Color Wheel Best-Match Algorithm

```
Available colors: [Red, Orange, Yellow, Green, Cyan, Blue, Magenta, White]
Stored as hex:    [#FF0000, #FF8000, #FFFF00, #00FF00, #00FFFF, #0000FF, #FF00FF, #FFFFFF]

Target: #0066FF (blue with some green)

Calculate perceptual distance to each:
  Red:     ████████████████████ 90%  far
  Orange:  ██████████████████ 85%    far
  Yellow:  ██████████████ 70%        far
  Green:   ████████ 45%              medium
  Cyan:    ████ 25%                  close (2nd)
  Blue:    ██ 12%                    CLOSEST ✓
  Magenta: ██████████ 55%            medium
  White:   ██████████████ 68%        far

→ Select: Blue (DMX value for slot 6)
```

### Color Wheel Fixture Profile

```json
{
  "name": "Generic Par Can",
  "color_type": "color_wheel",
  "color_wheel": {
    "channel": 5,
    "colors": [
      {"slot": 0,   "name": "Open/White", "hex": "#FFFFFF"},
      {"slot": 15,  "name": "Red",        "hex": "#FF0000"},
      {"slot": 30,  "name": "Orange",     "hex": "#FF8000"},
      {"slot": 45,  "name": "Yellow",     "hex": "#FFFF00"},
      {"slot": 60,  "name": "Green",      "hex": "#00FF00"},
      {"slot": 75,  "name": "Cyan",       "hex": "#00FFFF"},
      {"slot": 90,  "name": "Blue",       "hex": "#0000FF"},
      {"slot": 105, "name": "Magenta",    "hex": "#FF00FF"}
    ]
  }
}
```

### AI Color Intelligence

When user uses natural language, AI provides rich color info:

**User says:** "Warm sunset orange on everything"

**AI interprets:**
```json
{
  "color": "#FF6B35",
  "color_name": "Sunset Orange",
  "fallback_names": ["Orange", "Amber", "Red"],
  "color_temperature": "warm",
  "exclude_if_no_match": false
}
```

This helps the router make smarter decisions for color wheel fixtures.

### User Feedback UI

When user picks a color, show what each fixture group will do:

```
┌─────────────────────────────────────────────────────────┐
│ Color: Sunset Orange (#FF6B35)                          │
├─────────────────────────────────────────────────────────┤
│ ✓ Front Wash (RGB LED)     → Exact match               │
│ ✓ Back Light (Color Wheel) → Orange (95% match)        │
│ ✓ Spots (CMY)              → Exact match               │
│ ✓ House Lights (Amber)     → Full on (it's amber!)     │
│                                                         │
│ ⚠ Side Fill (Color Wheel)  → Yellow (72% match)        │
│   [Show on wheel] [Use anyway] [Exclude from preset]   │
└─────────────────────────────────────────────────────────┘
```

### Color Models Supported

| Model | Use Case | Conversion |
|-------|----------|------------|
| RGB | Standard LED | Native |
| RGBW | LEDs with white chip | Calculate W from RGB |
| RGBA | LEDs with amber chip | Calculate A from RGB |
| CMY | Moving heads, conventionals | Invert from RGB |
| HSV | User-friendly picking | Convert to RGB |
| Color Temp | 2700K-6500K | Map to RGB or dedicated channel |

### Color Picker UI Options
- Color wheel (intuitive)
- RGB/HSV sliders (precise)
- Hex input (exact values)
- Preset swatches (quick picks)
- Image color sampling (pick from photo)
- Gel library (Lee, Rosco filter colors)

### Smart Defaults

When importing fixtures from OFL library:
- Auto-detect color type from profile
- Pre-populate color wheel slots if defined
- User can override/customize

---

## AI Integration

### Offline AI (Primary)
- **Runtime:** ONNX Runtime with DirectML
- **NPU Support:** Leverages NPU on modern laptops (Surface, etc.)
- **Model:** Small LLM (Phi-3, Llama 3.2, or fine-tuned)
- **Fallback:** Ollama for broader model support

### Translation Pipeline
```
User: "warm amber wash at 70%"
         ↓
    AI Interprets
         ↓
    {color: #FFBF00, intensity: 70%, target: "selected"}
         ↓
    User confirms/tweaks
         ↓
    Save as preset
```

### Cloud AI (Premium - Future)
- Claude API or GPT-4 for complex requests
- "Pro" tier feature
- Faster, more capable
- Fallback when offline AI struggles

---

## Output

### Art-Net
- Standard Art-Net protocol (port 6454)
- Broadcast or unicast
- Multiple universe support

### Output Modes
- **Live** - Changes go out immediately
- **Blind** - Build looks without affecting output
- **Blackout** - Panic button, always accessible

---

## Preset System

### Preset Structure
```json
{
  "name": "Blue Wash",
  "created": "2026-01-08T12:00:00",
  "effects": [
    {
      "target": "Front Wash",
      "color": "#0055FF",
      "intensity": 80,
      "effect_type": "static"
    }
  ],
  "transition": {
    "type": "crossfade",
    "duration": 2.0
  }
}
```

### Transition Options
- **Instant** - Snap to new state
- **Crossfade** - Smooth blend over duration
- **Follow** - Transition after previous completes

---

## File Format (.lighting)

```json
{
  "version": "1.0",
  "show_name": "Summer Concert 2026",
  "fixture_patch": {
    "fixtures": [...],
    "groups": [...]
  },
  "presets": [
    {"name": "Blue Wash", ...},
    {"name": "Red Pulse", ...},
    {"name": "Blackout", ...}
  ],
  "settings": {
    "artnet_ip": "192.168.1.255",
    "frame_rate": 44
  }
}
```

---

## Timeline Editor Integration

### Import
- File → Import Lighting File (.lighting)
- Or drag-drop onto timeline

### Lighting Lane
- New lane type alongside MIDI, OSC, TTS
- Shows preset markers with names
- Drag presets from palette to timeline

### Playback
- At marker time, trigger preset
- Send DMX via Art-Net
- Respect transition settings

### UI Addition
```
┌──────────────────┐
│ Lighting Presets │  ← New sidebar section
├──────────────────┤
│ ● Blue Wash      │
│ ● Red Pulse      │
│ ● Blackout       │
└──────────────────┘
```

---

## GUI Layout (Lighting Designer)

**Simple tabbed interface - 100% touchscreen friendly**

> **Design Rule:** Every button, slider, dropdown, and interactive element must be touch-friendly:
> - Minimum 44x44 pixel touch targets
> - Adequate spacing between controls (no accidental taps)
> - Large sliders with visible thumb controls
> - Big, readable text and icons
> - Works equally well with mouse + keyboard

Tabs on left side (or bottom on smaller screens):
1. **Patch** - Fixture library, patching, addresses
2. **Groups** - Organize fixtures into groups, set order
3. **Create** - AI assistant, effect controls, presets  
4. **Refine** - Fine-tune effects, speed control, layering

```
┌─────────────────────────────────────────────────────────────────────────────┐
│  Lighting Designer                                           [─] [□] [X]   │
├──────┬──────────────────────────────────────────────────────┬───────────────┤
│      │                                                      │ OUTPUT        │
│ ┌──┐ │  ═══════════════════════════════════════════════════ │───────────────│
│ │📍│ │                                                      │ Universe 1    │
│ │  │ │                    PAGE CONTENT                      │ ████░░░░ 45%  │
│ │P │ │               (changes per tab)                      │               │
│ │A │ │                                                      │ Universe 2    │
│ │T │ │                                                      │ ██░░░░░░ 20%  │
│ │C │ │                                                      │               │
│ │H │ │                                                      │ ┌───────────┐ │
│ └──┘ │                                                      │ │  ● LIVE   │ │
│      │                                                      │ │  ○ Blind  │ │
│ ┌──┐ │                                                      │ └───────────┘ │
│ │🎨│ │                                                      │               │
│ │C │ │                                                      │ [BLACKOUT]    │
│ │R │ │                                                      │               │
│ │E │ │                                                      │               │
│ │A │ │                                                      │               │
│ │T │ │                                                      │               │
│ │E │ │                                                      │               │
│ └──┘ │                                                      │               │
│      │                                                      │               │
│ ┌──┐ │                                                      │               │
│ │⚙️│ │                                                      │               │
│ │R │ │                                                      │               │
│ │E │ │                                                      │               │
│ │F │ │                                                      │               │
│ │I │ │                                                      │               │
│ │N │ │                                                      │               │
│ │E │ │                                                      │               │
│ └──┘ │                                                      │               │
└──────┴──────────────────────────────────────────────────────┴───────────────┘
```

### Tab 1: PATCH
```
┌────────────────────────────────────────────────────────────────────────┐
│  [Search Fixtures...]                    [+ Import from OFL] [Update]  │
├────────────────────────────────────────────────────────────────────────┤
│                                                                        │
│  FIXTURE LIBRARY                                                       │
│  ─────────────────                                                     │
│  📁 Recently Used                                                      │
│  📁 LED Par        ← drag fixture to patch grid below                  │
│  📁 Moving Head                                                        │
│  📁 Spot                                                               │
│  📁 Wash                                                               │
│                                                                        │
├────────────────────────────────────────────────────────────────────────┤
│  PATCH GRID - Universe 1                            [Universe ▼] [+]   │
│  ──────────────────────────────────────────────────────────────────    │
│  Channel: 1        50        100       150       200       250    512  │
│           ├────────┼─────────┼─────────┼─────────┼─────────┼──────┤   │
│           │▓▓▓▓▓▓▓▓▓▓▓▓▓▓▓▓▓▓▓▓▓│                    │░░░░░░░│       │
│           │  Par 1-3 (7ch each) │                    │ Spot 1│       │
│           │     Ch 1-21         │      (empty)       │ 50-69 │       │
│           └─────────────────────┘                    └───────┘       │
│                                                                        │
│  Drag fixtures to reposition │ Resize to change address               │
│                                                                        │
├────────────────────────────────────────────────────────────────────────┤
│  PATCHED FIXTURES                                                      │
│  ┌──────────┬──────┬───────┬──────────┬────────────────────────────┐  │
│  │ Fixture  │ Univ │ Start │ Channels │ Range                      │  │
│  ├──────────┼──────┼───────┼──────────┼────────────────────────────┤  │
│  │ Par 1    │  1   │   1   │   7ch    │ 1-7                        │  │
│  │ Par 2    │  1   │   8   │   7ch    │ 8-14                       │  │
│  │ Par 3    │  1   │  15   │   7ch    │ 15-21                      │  │
│  │ Spot 1   │  1   │  50   │  20ch    │ 50-69                      │  │
│  └──────────┴──────┴───────┴──────────┴────────────────────────────┘  │
│                                                                        │
│  [Auto-Address]  [Find Gaps]  [Clear All]                              │
└────────────────────────────────────────────────────────────────────────┘
```

**Patch Grid Features:**
- Visual bar shows channel usage (filled = used, empty = available)
- Drag fixture from library → drop on grid to patch
- Drag patched fixture to move to new address
- Shows conflicts (red) if fixtures overlap
- Resize fixture bar to change mode (different channel counts)
- Click fixture in grid to select and edit properties

### Tab 2: GROUPS
```
┌────────────────────────────────────────────────────────────────────────┐
│  GROUPS                                            [+ New Group]       │
├────────────────────────────────────────────────────────────────────────┤
│                                                                        │
│  📁 Front Wash                │  GROUP: Front Wash                     │
│     ├ Par 1                   │  ──────────────────────────────────    │
│     ├ Par 2                   │                                        │
│     └ Par 3                   │  FIXTURES IN GROUP:                    │
│                               │  ┌─────┬─────┬─────┐                   │
│  📁 Spots                     │  │Par 1│Par 2│Par 3│  (drag to order)  │
│     ├ Spot 1                  │  └─────┴─────┴─────┘                   │
│     └ Spot 2                  │                                        │
│                               │  ORDER: Left → Right (for chases)      │
│  📁 All Fixtures              │                                        │
│     └ (auto-generated)        │  [Test Group]  [Locate]                │
│                               │                                        │
├────────────────────────────────────────────────────────────────────────┤
│  UNASSIGNED FIXTURES                                                   │
│  (none)                                                                │
└────────────────────────────────────────────────────────────────────────┘
```

### Tab 3: CREATE
```
┌────────────────────────────────────────────────────────────────────────┐
│  ┌─ AI Assistant ────────────────────────────────────────────────────┐ │
│  │                                                                   │ │
│  │  [Slow blue pulse on the front wash...                      ]    │ │
│  │                                                        [Ask AI]  │ │
│  └───────────────────────────────────────────────────────────────────┘ │
│                                                                        │
│  ┌─ Effect Controls ─────────────────────────────────────────────────┐ │
│  │  Target:   [Front Wash              ▼]                            │ │
│  │  Color:    [████████████████████████] #0066FF                     │ │
│  │  Effect:   [Pulse                   ▼]                            │ │
│  │  Speed:    ○━━━━━━━━●━━━━━━━━━━━━━━━○  3.0 sec                    │ │
│  │  Range:    [50%] ───────────── [100%]                             │ │
│  └───────────────────────────────────────────────────────────────────┘ │
│                                                                        │
│  [▶ Preview]    [Save Preset...]                                       │
│                                                                        │
├────────────────────────────────────────────────────────────────────────┤
│  PRESETS                                                               │
│  ────────                                                              │
│  [● Blue Wash] [● Red Pulse] [● Blackout] [● Chase 1]                  │
│                                                                        │
└────────────────────────────────────────────────────────────────────────┘
```

### Tab 4: REFINE
```
┌────────────────────────────────────────────────────────────────────────┐
│  Selected Preset: [Blue Wash                    ▼]                     │
│                                                                        │
│  ┌─ Speed Modifier ──────────────────────────────────────────────────┐ │
│  │                                                                   │ │
│  │   0.25x     0.5x      1x       2x       4x                        │ │
│  │    ○────────○────────●────────○────────○                          │ │
│  │                                                                   │ │
│  │   Current: 1.0x (3.0 sec base → 3.0 sec actual)                   │ │
│  └───────────────────────────────────────────────────────────────────┘ │
│                                                                        │
│  ┌─ Color Tweaks ────────────────────────────────────────────────────┐ │
│  │  Hue:        ○━━━━━━━━━━━━●━━━━━━━━━━━━━━━━○                      │ │
│  │  Saturation: ○━━━━━━━━━━━━━━━━━━━━━━━━━━●━━○                      │ │
│  │  Brightness: ○━━━━━━━━━━━━━━━━━━●━━━━━━━━━━○                      │ │
│  └───────────────────────────────────────────────────────────────────┘ │
│                                                                        │
│  ┌─ Layers ──────────────────────────────────────────────────────────┐ │
│  │  ☑ Base: Blue Wash       Priority: 1                              │ │
│  │  ☐ Layer 2: (none)       Priority: 2        [+ Add Layer]         │ │
│  └───────────────────────────────────────────────────────────────────┘ │
│                                                                        │
│  [▶ Preview]    [Update Preset]    [Save As New...]                    │
└────────────────────────────────────────────────────────────────────────┘
```

**Output Panel (always visible on right)**
- Universe activity meters
- Live/Blind toggle  
- Blackout button
- Art-Net status indicator

---

## Development Phases

### Overview

Three applications work together:
```
┌──────────────────┐    .lighting    ┌──────────────────┐    .timeline    ┌──────────────────┐
│ Lighting Designer│───────────────▶│ Timeline Editor  │───────────────▶│ Timeline Player  │
│ (create presets) │                 │ (arrange on time)│                 │ (playback shows) │
└────────┬─────────┘                 └────────┬─────────┘                 └────────┬─────────┘
         │                                    │                                    │
         ▼ Art-Net                            ▼ Art-Net                            ▼ Art-Net
    [Visualizer]                         [Visualizer]                         [Real Lights]
    [Real Lights]                        [Real Lights]
```

---

### Phase 1: Application Foundation & Fixture Setup

**Goal:** Complete fixture management system with live Art-Net testing

> **CONFIRMED REQUIREMENTS (2026-01-10):**
> - Separate standalone application (like Timeline Player)
> - Modern, touch-responsive UI (consider alternatives to Tkinter)
> - Table-based patching with easy reordering and channel visibility
> - Both OFL integration AND manual fixture creation
> - Art-Net output with test/identify button per fixture
> - Setup wizard for new projects
> - JSON format for .lighting files
> - Keyboard shortcuts for fast editing (duplicate fixtures, etc.)

#### 1.0 New Project Wizard
- [ ] **Wizard launches on File → New or first run**
- [ ] Step 1: Project name and save location
- [ ] Step 2: Universe configuration
  - How many universes? (1-16, can add more later)
  - Art-Net output IP (broadcast or unicast)
- [ ] Step 3: Quick-add fixtures (optional)
  - Search Open Fixture Library
  - Add common fixtures to get started
  - Can skip and add later
- [ ] Step 4: Summary and create
- [ ] Wizard can be skipped for experienced users

#### 1.1 Application Shell
- [ ] **Standalone application** in `lighting_designer/` folder
  - Separate from Timeline Editor (like Timeline Player)
  - Own entry point: `lighting_designer/main.py`
  - Can be packaged independently
- [x] **UI Framework: PyQt6** ✅ CONFIRMED 2026-01-10
  - Modern dark theme with accent colors
  - Touch-friendly (40px+ button heights, large touch targets)
  - Responsive splitter layout
- [ ] **Simple tabbed interface** (see GUI Layout section)
  - Tab 1: **Patch** - Fixtures, patching, groups
  - Tab 2: **Groups** - Organize fixtures, set order for chases
  - Tab 3: **Create** - AI assistant, effect controls, presets
  - Tab 4: **Refine** - Speed control, color tweaks, layering
  - Tabs on left side (large touch targets)
  - Output panel always visible on right
- [ ] **Modern, touchscreen-friendly interface**
  - Large touch targets (buttons, sliders)
  - Touch-friendly spacing between controls
  - Swipe gestures where appropriate
  - Works with mouse + keyboard too
- [ ] Dark theme matching Timeline Editor
- [ ] Menu bar: File, Edit, View, Help
- [ ] Application icon and branding

#### 1.2 Settings System
- [ ] Settings persistence to JSON file
- [ ] Art-Net output IP address (broadcast/unicast)
- [ ] Art-Net frame rate
- [ ] Default universe
- [ ] Window size/position memory
- [ ] Recently opened files
- [ ] Theme preferences
- [ ] OFL cache location (default: `%LOCALAPPDATA%/LightingDesigner/fixtures/`)

#### 1.3 Fixture Library Integration (Open Fixture Library)
> **All fixtures downloaded from OFL and cached locally** - no bundled fixture data

- [ ] **OFL API Integration** (https://open-fixture-library.org)
  - Search fixtures by manufacturer/name/type
  - Browse by category
  - View fixture details (channels, modes, capabilities)
  
- [ ] **Local fixture cache**
  - Separate folder: `%LOCALAPPDATA%/LightingDesigner/fixtures/`
  - Downloaded fixtures stored as JSON
  - Index file for fast searching
  - Cache survives app updates
  
- [ ] **Download workflow**
  - Search OFL → Preview fixture → Download to local cache
  - Bulk download by manufacturer
  - "Update Library" button to refresh cached fixtures
  - Show "last updated" date per fixture
  
- [ ] **Offline mode**
  - App works fully offline using cached fixtures
  - "Offline" indicator when OFL unreachable
  - Can still create custom fixtures offline

- [ ] **Wizard integration**
  - New project wizard searches OFL directly
  - Quick-add common fixtures during setup

#### 1.4 Manual Fixture Profile Creator
- [ ] **Create custom fixture from scratch** (for unlisted/custom fixtures)
- [ ] Fixture profile wizard:
  - Name, manufacturer, type
  - Total DMX channels
  - Define each channel:
    - Channel number
    - Function (Dimmer, Red, Green, Blue, White, Pan, Tilt, Color Wheel, Gobo, Strobe, etc.)
    - Range mappings (e.g., 0-127 = closed, 128-255 = open)
  - Define fixture modes (different channel counts)
- [ ] Color wheel editor:
  - Add color slots (name + hex + DMX value)
  - Preview color swatches
- [ ] Test profile live with connected fixture
- [ ] Save to local library
- [ ] Export profile (share with others)
- [ ] Import profile from file
- [ ] Edit existing profiles (including OFL imports)

#### 1.5 Patching System (Table-Based)
> **Design Focus:** Fast, easy editing with keyboard shortcuts. Touch-friendly but power-user capable.

- [ ] **Fixture Patch Table** (main view)
  - Columns: #, Name, Type, Universe, Address, Channels, Group, Test
  - Rows are fixtures - one row per patched fixture
  - **Channel detail expansion**: Click row to expand and show channel mapping:
    ```
    ┌─────┬──────────┬─────────┬────┬─────┬────┬───────┬──────┐
    │ #   │ Name     │ Type    │ Uni│ Addr│ Ch │ Group │ Test │
    ├─────┼──────────┼─────────┼────┼─────┼────┼───────┼──────┤
    │ 1   │ Front L  │ Par LED │ 1  │ 1   │ 7  │ Front │ [💡] │
    │     └─► Ch1: Dimmer, Ch2: Red, Ch3: Green, Ch4: Blue...  │
    │ 2   │ Front R  │ Par LED │ 1  │ 8   │ 7  │ Front │ [💡] │
    │ 3   │ Mover 1  │ Wash 7r │ 1  │ 15  │ 16 │ Movers│ [💡] │
    │     └─► Ch1: Pan, Ch2: Tilt, Ch3: Dimmer, Ch4: Red...    │
    └─────┴──────────┴─────────┴────┴─────┴────┴───────┴──────┘
    ```
  
- [ ] **Drag-and-drop reordering**
  - Drag rows to change fixture order
  - Order affects chase/sequence effects
  - Visual drop indicator

- [ ] **Keyboard shortcuts for speed:**
  - `Ctrl+D` / `Cmd+D` - Duplicate selected fixture(s)
  - `Ctrl+Shift+D` - Duplicate with auto-increment address
  - `Delete` - Remove selected fixture(s)
  - `Enter` - Edit selected fixture
  - `Tab` - Move to next cell (inline editing)
  - `Ctrl+↑/↓` - Move fixture up/down in order
  - `Ctrl+G` - Assign to group
  - `Ctrl+A` - Select all
  - `Space` - Toggle test light on selected fixture

- [ ] **Inline editing**
  - Double-click cell to edit (name, address, universe)
  - Dropdown for group assignment
  - Dropdown for fixture type (change fixture)

- [ ] **Multi-select operations**
  - Shift+click for range select
  - Ctrl+click for individual select  
  - Bulk change universe/group
  - Bulk duplicate
  - Bulk delete

- [ ] **Address management**
  - Auto-address button: assign next available address
  - Conflict detection with red highlight
  - "Pack addresses" - remove gaps
  - Address preview shows channel span (e.g., "1-7")

- [ ] **Universe selector** (tabs or dropdown above table)
  - Filter table by universe
  - "All universes" view option
  - Quick-add universe button

- [ ] **Import/Export patch separately**
  - Export fixture patch only (.patch.json)
  - Import patch into existing project
  - Merge or replace options

#### 1.6 Fixture Organization
- [ ] Create fixture groups (e.g., "Front Wash", "Back Light")
- [ ] Assign fixtures to groups
- [ ] Create fixture types/categories
- [ ] Set fixture order within groups (for chase effects)
- [ ] Rename fixtures with friendly names
- [ ] Multi-select for bulk operations
- [ ] Tree view: Groups > Fixtures

#### 1.7 Color Configuration
- [ ] Set color capability per fixture:
  - Color Mixing (RGB/RGBW/RGBA/CMY)
  - Color Wheel (fixed colors)
  - Single Color (e.g., amber par)
  - No Color (dimmer only)
- [ ] For color wheel fixtures: define available colors
  - Color name + hex value + DMX slot value
  - Import from fixture profile if available
- [ ] Color matching tolerance settings

#### 1.8 Live Testing & Art-Net Output
> **REQUIRED for Phase 1** - Must be able to test fixtures are patched correctly

- [ ] **Art-Net output implementation**
  - Port 6454 (standard)
  - Broadcast or unicast (from wizard settings)
  - Configurable frame rate (default 40fps)
  
- [ ] **Test button per fixture** (in patch table)
  - Click 💡 button → fixture turns ON at 100%
  - If fixture has color channels → white output
  - If fixture has dimmer only → full intensity
  - Click again to turn OFF
  - Visual indicator shows which fixtures are in test mode
  
- [ ] **Locate/Identify function**
  - Hold button → fixture flashes rapidly
  - Helps identify which physical fixture is which
  - Works on single fixture or selection
  
- [ ] **Quick test controls** (panel beside table)
  - Intensity slider (0-100%)
  - Color picker (for color fixtures)
  - Applied to currently selected fixture(s)
  
- [ ] **Output modes**
  - Live: Changes go out immediately
  - Blind: Build looks without affecting output
  - Blackout: Panic button (always accessible, top of screen)
  
- [ ] **Universe activity meters**
  - Shows which universes are outputting
  - Packet rate indicator

#### 1.9 Save/Load
- [ ] **JSON format** for .lighting files (human-readable, debuggable)
- [ ] Save project to .lighting file
- [ ] Load existing .lighting file
- [ ] New/Clear project (launches wizard)
- [ ] Recent files list
- [ ] **Separate patch export/import**
  - Export: File → Export Patch (.patch.json)
  - Import: File → Import Patch (merge or replace)

**Phase 1 Deliverable:** Complete fixture management system - import from OFL, create custom profiles, table-based patching with keyboard shortcuts, live Art-Net testing, project wizard

**Phase 1 Decisions (CONFIRMED 2026-01-10):**
- ✅ Separate standalone application (like Timeline Player)
- ✅ Modern touch-responsive UI (evaluate: PyQt6, CustomTkinter, or web-based)
- ✅ Table-based patching (not visual grid)
- ✅ Both OFL integration AND manual fixture creation
- ✅ Art-Net with test/identify buttons in Phase 1
- ✅ Setup wizard for new projects
- ✅ JSON format for all files
- ✅ Keyboard shortcuts for fast editing
- ✅ Universe count: configurable (1-16 default, scalable)
- ✅ Fixtures downloaded from OFL, cached locally in separate folder

---

### Phase 2: AI Effects & Presets

**Goal:** Create effects using natural language, save as presets

#### 2.1 AI Setup
- [ ] Ollama integration (local LLM)
- [ ] ONNX Runtime option (for NPU acceleration)
- [ ] Detect hardware: NPU → GPU → CPU fallback
- [ ] Model download/management
- [ ] AI status indicator in UI

#### 2.2 Natural Language Interface
- [ ] Text input field for commands
- [ ] "Ask AI" / Enter to submit
- [ ] AI interprets intent → generates effect parameters
- [ ] Examples:
  - "Slow blue pulse on back wash"
  - "Red and amber chase on front lights"
  - "Warm white at 50%"
  - "Blackout everything except spots"

#### 2.3 Effect Generation
- [ ] AI outputs structured effect data:
  - Target group/fixtures
  - Color (with fallback names for color wheels)
  - Intensity / intensity range
  - Effect type (static, pulse, chase, strobe, fade, rainbow)
  - Speed / timing
  - Additional parameters per effect type
- [ ] System prompt with lighting domain knowledge
- [ ] Handle ambiguous requests gracefully

#### 2.4 Effect Preview
- [ ] Preview generated effect live via Art-Net
- [ ] Preview plays on loop until stopped
- [ ] Adjust parameters and re-preview
- [ ] Side-by-side: AI suggestion vs manual tweaks

#### 2.5 Refinement Loop
- [ ] After initial generation, user can refine:
  - "Make it faster"
  - "More blue, less green"
  - "Add the front wash too"
  - "Change to a strobe"
- [ ] AI maintains conversation context
- [ ] Apply refinements incrementally

#### 2.6 Manual Effect Controls
- [ ] Sliders/controls for each parameter
- [ ] Can use without AI (traditional approach)
- [ ] Modify AI-generated effects manually
- [ ] Color picker with routing preview

#### 2.7 Preset System
- [ ] Save current effect as named preset
- [ ] Preset stores:
  - Name, description
  - Target group(s)
  - Color (hex + fallback names)
  - Effect type and parameters
  - Transition settings (instant/crossfade/duration)
- [ ] Preset list panel
- [ ] Recall preset (preview or apply)
- [ ] Edit/rename/delete presets
- [ ] Organize presets into categories/folders
- [ ] Duplicate preset as starting point

**Phase 2 Deliverable:** Can create effects by typing natural language, preview them live, refine, and save as presets

**Open Questions - Phase 2:**
- [ ] AI model: Phi-3 vs Llama 3.2 vs other?
- [ ] Require AI or make it optional feature?
- [ ] How many effect types to support initially?

---

### Phase 3: Effect Sequencing & Layering

**Goal:** Arrange and layer effects, prepare for timeline integration

#### 3.1 Effect Timing
- [ ] Set effect duration (how long it runs)
- [ ] Set transition in/out times
- [ ] Delay before effect starts
- [ ] Hold time at end

#### 3.2 Cue List / Stack
- [ ] Create ordered list of presets (cues)
- [ ] Manual trigger: Go button advances to next cue
- [ ] Auto-follow: cue triggers next after duration
- [ ] Back button to go to previous
- [ ] Jump to specific cue number

#### 3.3 Effect Layering
- [ ] Multiple effects can run simultaneously
- [ ] Layer priority (which effect wins conflicts)
- [ ] Blend modes:
  - Override (layer replaces base)
  - HTP - Highest Takes Precedence (for intensity)
  - LTP - Latest Takes Precedence
  - Add (combine values)
- [ ] Layer enable/disable toggle

#### 3.4 Effect Modifiers
- [ ] **Speed control modifier**
  - Adjust playback speed of any AI-generated effect
  - Slider: 0.25x to 4x speed multiplier
  - Does not alter saved preset, applied at runtime
  - Per-preset speed override option
- [ ] Master intensity: scale all outputs
- [ ] (Future) Audio reactive: beat detection → intensity

#### 3.5 Show File
- [ ] Save complete show:
  - Fixture patch
  - Groups and organization
  - All presets
  - Cue list(s)
  - Layer configuration
- [ ] .lighting file format (JSON)

**Phase 3 Deliverable:** Can sequence presets into cue lists, layer effects, create complete show files

**Open Questions - Phase 3:**
- [ ] Is cue list needed or does timeline replace this?
- [ ] How complex should layering be initially?
- [ ] Internal timeline in Lighting Designer or rely on Timeline Editor?

---

### Phase 4: Timeline Editor & Player Integration

**Goal:** Import lighting shows into Timeline Editor, playback in Player

#### 4.1 Export from Lighting Designer
- [ ] Export .lighting file with:
  - **Complete fixture patch (REQUIRED)** - Timeline Editor and Player need this to generate DMX
  - Group definitions
  - All presets with full effect data
  - Color routing information per fixture
  - (Optional) Cue list sequences

> **Note:** The .lighting file must be self-contained. Timeline Editor and Player use the fixture patch to know which DMX addresses to send for each preset.

#### 4.2 Timeline Editor - Import System
- [ ] File → Import Lighting File
- [ ] Drag-drop .lighting file support
- [ ] Parse and store lighting data in project
- [ ] Save in .timeline.meta sidecar

#### 4.3 Timeline Editor - Lighting Palette
- [ ] New sidebar section: "Lighting"
- [ ] Collapsible panel with:
  - Imported presets list
  - Fixture groups (for reference)
  - Quick actions
- [ ] Preset icons/colors for visual identification
- [ ] Search/filter presets

#### 4.4 Timeline Editor - Lighting Lane
- [ ] New lane type: "Lighting" 
- [ ] Distinct visual style (suggest: amber/gold color)
- [ ] Lane appears when lighting file imported
- [ ] Drag presets from palette to lane
- [ ] Markers show preset name
- [ ] Resize markers to set duration
- [ ] Markers are enabled/disabled (D key works)

#### 4.5 Timeline Editor - Lighting Marker Properties
- [ ] Double-click to edit marker
- [ ] Properties:
  - Time position
  - Preset (dropdown to change)
  - Duration (or use preset default)
  - Transition: Instant / Crossfade
  - Crossfade time
  - Enabled checkbox
- [ ] Drag to move on timeline
- [ ] Snap to grid/markers

#### 4.6 Timeline Editor - DMX Generation
- [ ] At playback, generate DMX from:
  - Preset effect definition
  - Fixture patch (addresses)
  - Color routing per fixture type
- [ ] Handle transitions/crossfades
- [ ] Send via Art-Net output

#### 4.7 Timeline Editor - Playback Integration
- [ ] Lighting triggers sync with audio/video
- [ ] Preview lighting during scrub (optional)
- [ ] Lighting respects transport (play/pause/stop)
- [ ] Loop region includes lighting

#### 4.8 Player - Lighting Support
- [ ] Load lighting data from .timeline.meta
- [ ] Display Lighting lane in player view
- [ ] Generate DMX at runtime
- [ ] Art-Net output settings (IP may differ from editor)
- [ ] Merge rules with recorded Art-Net:
  - Lighting presets override specific universes
  - Or blend with recorded data
  - Per-universe configuration

#### 4.9 Player - Show Execution
- [ ] Trigger presets at correct times
- [ ] Execute transitions smoothly
- [ ] Handle disabled markers
- [ ] Maintain sync with audio/video
- [ ] Clean shutdown (fade to black or hold last state)

**Phase 4 Deliverable:** Complete workflow from Lighting Designer → Timeline Editor → Player with full show playback

**Open Questions - Phase 4:**
- [ ] Lighting + recorded Art-Net: merge or separate universes?
- [ ] Re-import .lighting if show is updated?
- [ ] Edit presets in Timeline Editor or require Lighting Designer?

---

### Phase Summary

| Phase | Focus | Key Outcome |
|-------|-------|-------------|
| 1 | Setup | Fixture patching, groups, colors, live testing |
| 2 | Creation | AI effects, natural language, presets |
| 3 | Sequencing | Cue lists, layering, show files |
| 4 | Integration | Timeline Editor + Player support |

### What's NOT in Initial Phases (Future)

- Cloud AI (premium feature)
- Moving head position control (pan/tilt)
- Advanced fixture features (gobos, prisms, zoom)
- GDTF import (beyond OFL)
- MVR export for visualizers
- Audio reactive effects
- Live recording mode

---

## Open Questions

1. **Color picker style** - Wheel vs sliders vs both?
2. **Gel library** - Include Lee/Rosco? Legal considerations?
3. **Fixture library bundling** - Include OFL or download on demand?
4. **AI model choice** - Phi-3 vs Llama 3.2 vs custom fine-tune?
5. **Pricing model** - Free + Pro tier? What's in Pro?

---

## Notes

*Add discussion notes and decisions here as we continue planning.*

- 2026-01-08: Initial spec created from chat discussion
- Visualizer targets: Capture, MA3D, L8, EasyView Connect (not xLights)
- NPU support important for Surface laptops
- Offline-first, cloud AI as paid upgrade

