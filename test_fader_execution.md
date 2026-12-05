# Fader Execution Control Feature - Testing Guide

## Feature Overview
You can now assign programmable faders (Fader 1-9) to control execution buttons. When a fader is assigned:
- **Moving the fader above 2%** starts the effect
- **Fader position controls dimmer/shutter intensity** (0-100%)
- **Moving the fader to 0%** stops the effect

This provides smooth intensity control while the effect is running - perfect for bringing lights up and down during a performance!

## How to Assign a Fader to an Execution Button

### Step 1: Right-Click on a Fader
- In the "Control" panel on the right side, find the "Programmable Faders" section
- Right-click on any of the 9 fader sliders (Fader 1-9)

### Step 2: Select "Assign to Execution Button..."
- A dialog will appear showing all your execution buttons (presets)
- Select the preset/effect you want to control with this fader
- Click "Assign"

### Step 3: Visual Confirmation
- The fader slider will turn **orange** to indicate it's assigned
- Hover over the fader to see which preset it controls (tooltip)

## How to Use the Assigned Fader

### With GUI Faders:
1. **Start Effect**: Move the fader slider up from 0
   - Effect starts automatically when you reach 2%
   - Lights will be off at first (dimmer at 0%)

2. **Control Intensity**: Continue moving fader up
   - As fader moves from 0-100%, dimmer/shutter increases
   - Effect keeps running, lights get brighter

3. **Stop Effect**: Move fader back to 0%
   - Effect stops automatically
   - Lights turn off

### With Icon V1-M Motorized Faders:
1. **Learn MIDI** first (if not already done):
   - Right-click the fader → "Learn MIDI Fader..."
   - Move the physical fader on your V1-M
   
2. **Bidirectional Control**:
   - Moving the physical fader controls the effect + intensity
   - Moving the GUI fader updates the physical motorized fader
   - Both work seamlessly together!

## Example Workflow

### Example 1: Color Chase with Intensity Control
```
1. Create a preset: "Red Chase" with color effect
2. Right-click Fader 1 → Assign to "Red Chase"
3. Move Fader 1:
   - At 0%: Lights off, effect not running
   - At 25%: Effect starts, lights at 25% brightness
   - At 75%: Lights at 75% brightness, effect still running
   - At 100%: Full brightness
   - Back to 0%: Effect stops, lights off
```

### Example 2: Multiple Effects on Different Faders
```
1. Fader 1 → "Red Chase"
2. Fader 2 → "Blue Strobe"
3. Fader 3 → "White Wash"
4. Now you can crossfade between effects by moving faders!
```

## Clear Assignment
- Right-click on an assigned fader
- Select "Clear Execution Assignment"
- Fader returns to normal (gray) color

## Technical Details

### Intensity Control Mechanism
- The fader controls the **master level** (Art-Net master multiplier)
- This scales all dimmer and shutter channels proportionally
- Threshold: Effect starts at >2% to avoid accidental triggering

### Behavior
- Only ONE effect runs at a time (latest fader > threshold wins)
- When fader goes to 0%, effect stops via `_execute_off()`
- Master level updates smoothly as you move the fader
- Works with all preset types (static, chase, strobe, etc.)

## Testing Checklist

- [ ] Assign fader to preset - visual indicator appears (orange slider)
- [ ] Move fader from 0 → 100 - effect starts, intensity increases
- [ ] Move fader from 100 → 0 - intensity decreases, effect stops at 0
- [ ] Test with Icon V1-M - physical fader controls effect + intensity
- [ ] Test bidirectional - GUI changes update physical fader
- [ ] Assign multiple faders to different presets
- [ ] Clear assignment - fader returns to normal
- [ ] Save/reload project - assignments persist

## Tips

1. **Start at 0%**: Always start with faders at 0 for clean effect starts
2. **Smooth Transitions**: Move faders slowly for smooth intensity fades
3. **Multiple Faders**: Use different faders for different effect "scenes"
4. **V1-M Integration**: With motorized faders, you get tactile feedback!

## Troubleshooting

**Fader doesn't start effect:**
- Check the fader is assigned (should be orange)
- Move fader above 2% threshold
- Check effect is valid (try executing it normally first)

**Intensity not changing:**
- Verify your fixtures have dimmer/shutter channels
- Check master fader isn't at 0%
- Verify Art-Net is running

**Assignment lost after restart:**
- Assignments are saved to `~/.lighting_designer_settings.json`
- Check file permissions if they don't persist
