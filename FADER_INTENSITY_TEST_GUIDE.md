# Fader Intensity Control - Testing Guide

## What Changed
Your Icon V1-M faders now automatically control execution button effects with smooth intensity fading! When you MIDI-learn a fader to an execution button, it instantly becomes an intensity controller.

## How It Works
When you move a fader that's mapped to an execution button:
- **Fader > 2%**: Effect starts (if not running) + intensity follows fader position
- **Fader at 0-2%**: Effect stops completely
- **Intensity control**: Master level is updated continuously (0-100%)
- **No extra setup needed**: Just use your existing MIDI learn workflow!

## Quick Start

### Learn a Fader (if not already done)
1. Right-click any execution button
2. Click "🎹 Learn MIDI..."
3. Move a fader (e.g., fader 1)
4. It's now mapped AND intensity-enabled automatically!

### Test Intensity Control

#### With fader at zero
1. Start with fader 1 at the bottom (0%)
2. Verify no effect is running and lights are off

#### Move fader up slowly
1. Slowly push fader 1 from 0% to 100%
2. Effect should start around 3%
3. Lights should gradually get brighter as you move up
4. At 100%, lights at full brightness

#### Move fader down
1. Pull fader back down to 0%
2. Lights should dim smoothly
3. Effect stops when fader reaches 0-2%

## Expected Console Output
   ```
   [FaderIntensity] pb:1 -> <PresetName> @ 15%
   [FaderIntensity] Starting effect: <PresetName>
   [FaderIntensity] Set master_level to 0.15
   ```
3. The effect should start when fader passes ~3%
4. Lights should get brighter as you move the fader up

#### C. Test intensity range
1. Move fader from 0% to 100%
2. Lights should fade from off → dim → bright
3. Console should show master_level updates (0.00 to 1.00)

#### D. Stop effect
1. Move fader back down to 0%
2. Console should show:
   ```
   [FaderIntensity] Stopping effect (fader at 0%)
   ```
3. Effect should stop and lights go off

### 3. Debug Output
You should see these messages when moving a mapped fader:

**When fader moves:**
```
[FaderIntensity] pb:1 -> Cool Blue Wash @ 45%
[FaderIntensity] Set master_level to 0.45
```

**When fader starts from zero:**
```
[FaderIntensity] pb:1 -> Cool Blue Wash @ 8%
[FaderIntensity] Starting effect: Cool Blue Wash
[FaderIntensity] Set master_level to 0.08
```

**When fader returns to zero:**
```
[FaderIntensity] pb:1 -> Cool Blue Wash @ 0%
[FaderIntensity] Stopping effect (fader at 0%)
```

## Troubleshooting

### No console output when moving fader
- Check MIDI connection: Look for `[MIDI] Auto-connected to: [0] iCON V1-M`
- Verify fader is mapped: Right-click execution button → should show "MIDI Mappings" with your fader

### Effect starts but intensity doesn't change
- Check if `master_level` updates appear in console
- Try different fader positions (10%, 50%, 90%)
- Verify your effect has dimmer/shutter channels

### Effect doesn't start
- Check console for `[FaderIntensity] Starting effect: <name>`
- Verify fader is above 2% threshold
- Check if another effect is already running

### Multiple presets mapped to same fader
- Only the first preset in the mapping will be controlled
- Consider unmapping extras or using different faders

## Expected Behavior

✅ **Correct:**
- Fader at 0-2% → Effect off
- Fader at 3-100% → Effect running, intensity follows position
- Smooth transitions as fader moves

❌ **Old behavior (before this change):**
- Fader acts like button → triggers preset on/off
- No intensity control, always 100%

## Technical Details

### What's Different
- **Before**: MIDI fader → triggers `_execute_preset()` → runs at full intensity
- **After**: MIDI fader → emits intensity signal → starts effect + controls `artnet.master_level`

### Signal Flow
1. Icon V1-M sends Pitch Bend (pb:1-9)
2. `MIDIManager._handle_message_mido()` receives message
3. Checks if `pb:X` is mapped to a preset
4. Emits `midi_fader_intensity` signal with intensity percentage
5. `LightingDesignerWindow._on_midi_fader_intensity()` handles it:
   - Starts effect if not running
   - Updates `artnet.master_level = intensity / 100.0`
   - Stops effect if intensity ≤ 2%

### Master Level Effect
`artnet.master_level` scales dimmer and shutter channels:
- 0.0 = lights off (even if effect says 100%)
- 0.5 = 50% brightness
- 1.0 = full brightness from effect

This allows smooth fading without modifying the effect parameters.

## Next Steps
1. Test with your existing fader mappings
2. Report any issues (include console output)
3. Test with different effect types (static, chase, rainbow, etc.)
4. Verify it works with all 9 faders
