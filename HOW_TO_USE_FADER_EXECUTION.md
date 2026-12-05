# How to Use Fader Execution Control

## ⚠️ IMPORTANT: You Must Assign the Fader First!

The fader execution feature requires a **2-step setup**:

### Step 1: Assign Fader to Preset
1. **Right-click** on any programmable fader (Fader 1-9) in the Control panel
2. Select **"⚡ Assign to Execution Button..."**
3. Choose a preset from the dialog
4. Click **"Assign"**
5. The fader slider will turn **ORANGE** to show it's assigned

### Step 2: Use the Fader
Now when you move that fader:
- **0-2%**: Effect is OFF, lights are off
- **Above 2%**: Effect starts, lights fade in based on fader position
- **100%**: Full brightness
- **Back to 0%**: Effect stops, lights off

## Current Status

Looking at your terminal output, **Fader 1 is NOT assigned yet**. 

You see messages like:
```
[FaderFeedback] fader_1: val=30/100...
```

But you should see:
```
[Fader] fader_1=30% -> Assigned to preset: MyPreset
[Fader Execute] fader_1 starting effect: MyPreset (value=30)
[Fader Execute] fader_1 intensity: 30% (master=0.30)
```

## Quick Test

1. **Launch the app** (already running)
2. **Open the Control panel** (right side of window)
3. **Find "Programmable Faders"** section
4. **Right-click on Fader 1 slider** (not the label)
5. **Choose** "⚡ Assign to Execution Button..."
6. **Select any preset** from your project
7. **Move Fader 1** with your V1-M or in the GUI
8. **Watch the effect start** and lights fade up!

## Visual Indicators

**Before Assignment:**
- Fader slider is gray/standard color
- No tooltip

**After Assignment:**
- Fader slider is **ORANGE** (handle and track)
- Tooltip shows: "⚡ Controls: [PresetName]"
- Right-click menu shows "⚡ Assigned to: [PresetName]"

## Troubleshooting

**"Nothing happens when I move the fader"**
→ You forgot Step 1! Right-click the fader and assign it first.

**"I right-clicked but don't see the assign option"**
→ Make sure you're right-clicking on the slider itself, not the label or value display.

**"Effect starts but doesn't fade"**
→ Check that your fixtures have dimmer/shutter channels in the profile.

**"Want to remove the assignment"**
→ Right-click the assigned fader → "Clear Execution Assignment"

## Example Workflow

```
You have presets:
- "Red Chase"
- "Blue Strobe"  
- "White Wash"

1. Right-click Fader 1 → Assign to "Red Chase" (slider turns orange)
2. Right-click Fader 2 → Assign to "Blue Strobe" (slider turns orange)
3. Right-click Fader 3 → Assign to "White Wash" (slider turns orange)

Now you can:
- Slowly push Fader 1 up → Red chase fades in
- Push Fader 2 up while Fader 1 is up → Blue strobe takes over
- Pull both down, push Fader 3 → White wash fades in
- Create smooth transitions by crossfading between faders!
```

## Demo Video Steps

1. Show all 3 faders at 0%
2. Right-click Fader 1, assign to "Red Chase"  
3. Notice the orange color
4. Slowly move Fader 1 from 0 → 100%
5. Watch lights fade from black to full red
6. Move back down to 0%
7. Lights fade out, effect stops

That's it! 🎛️✨
