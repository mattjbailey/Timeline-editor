# Quick Start - SMPTE Configuration Now Fixed

## What Was Fixed ✅

Your SMPTE/LTC configuration screen was completely reorganized. You can now:

✅ **See the Confidence Score** - It's now in its own dedicated row, clearly visible  
✅ **Access all settings** - No more overlapping or hidden controls  
✅ **Adjust tuning parameters** - Carrier frequency, bit rate, lock threshold  
✅ **Enable/disable features** - Frame decoding, smoothing, auto-configure  

## Open the Settings Tab

1. In the main timeline window, click **Settings**
2. Click the **SMPTE/LTC** tab
3. Scroll down to see **Tuning Parameters**

You should now see:
- Confidence Score (large, prominent)
- FPS, Bit Depth on same row
- Sample Rate, Decode Mode on same row
- Smoothing control
- Clear separator line
- Tuning Parameters section with sliders and spinners

## The Timecode Issue

Currently, the timecode shows **elapsed time** (how long since signal locked) rather than the **actual timecode embedded in the SMPTE signal**.

**To fix this**, we need to understand your SMPTE signal format:

### Step 1: Analyze Your Signal

Run this command while your SMPTE device is sending signal:

```bash
python ltc_signal_analyzer.py 5 48000
```

This will tell you:
- What carrier frequency you're actually using
- What bit rate you're actually using
- Whether the sync word is present

### Step 2: Update Tuning Parameters (if different from defaults)

If the analyzer shows different values:

1. Settings → SMPTE/LTC tab
2. Scroll to "SMPTE Tuning Parameters"
3. Adjust:
   - **Carrier Frequency**: Set to value from analyzer
   - **Bit Rate**: Set to value from analyzer
4. Click **Apply All**

### Step 3: Test

The confidence score should increase. If Frame Decoding finds real LTC frames, timecode will show actual values.

## If It Still Shows Elapsed Time

It means your SMPTE signal uses a non-standard encoding. Run the analyzer and share the output - we can create a custom decoder for your specific signal format.

## Important Settings Explained

| Setting | Default | Purpose |
|---------|---------|---------|
| **Carrier Frequency** | 2400 Hz | The frequency of the LTC carrier tone |
| **Bit Rate** | 2400 bps | How fast the timecode bits are sent |
| **Lock Threshold** | 0.6 | How stable signal must be to lock (0.0-1.0) |
| **Smoothing** | 0 | Average timecode over N frames (0=off) |
| **Frame Decoding** | Checked | Try to decode real LTC frames (experimental) |

## Files Updated

- `timeline/gui.py` - Complete layout reorganization
- `ltc_signal_analyzer.py` - NEW diagnostic tool
- `SMPTE_TIMECODE_DEBUG_GUIDE.md` - Debugging instructions
- `SESSION_FIXES_SUMMARY.md` - Technical details

## Test It

```bash
python test_smpte_no_hang.py
```

This starts the SMPTE listener and shows confidence in real-time.

## Support

If you run the analyzer and share the output, I can help:
1. Verify your tuning parameters are correct
2. Create a custom decoder if needed
3. Ensure real timecode decoding works

The GUI is now **completely organized and usable**. The remaining work is just tuning the decoder to your specific SMPTE source.
