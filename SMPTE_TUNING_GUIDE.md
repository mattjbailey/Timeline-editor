# SMPTE Detection Tuning Guide

## New Settings Added

The SMPTE configuration screen now includes a "Detection Tuning" section with parameters to help diagnose and adjust SMPTE/LTC detection:

### 1. **Lock Threshold** (0.0 - 1.0, default: 0.6)
**What it does**: Controls when the software considers the signal "locked"

- **Lower values** (0.3-0.5): More lenient, locks to weaker signals
- **Default (0.6)**: Balanced - locks to good signals, rejects noise
- **Higher values** (0.8-1.0): Stricter, only locks to strong clean signals

**When to adjust**:
- Signal too weak? Lower threshold to 0.4-0.5
- Too much jitter/noise? Raise to 0.7-0.8
- Clean strong signal? Keep at 0.6 (default)

---

### 2. **Carrier Frequency (Hz)** (2000-2800, default: 2400)
**What it does**: Tells the decoder what frequency the SMPTE carrier is at

SMPTE/LTC standard uses 2400 Hz carrier frequency. If your source uses a different carrier:

- **2400 Hz** (standard NTSC): Default, don't change
- **2000-2200 Hz**: Some equipment uses lower frequencies
- **2600-2800 Hz**: Some equipment uses higher frequencies

**When to adjust**:
- Decoder can't find sync word? Try ±100-200 Hz variation
- Equipment spec says non-standard frequency? Set that value
- If unsure, leave at 2400 (standard)

**How to find your carrier frequency**:
1. Use frequency analyzer or spectrum viewer on SMPTE signal
2. Look for strong peak - that's your carrier frequency
3. Enter that value here

---

### 3. **Bit Rate (bps)** (1200-4800, default: 2400)
**What it does**: Tells decoder how many bits per second the SMPTE signal uses

SMPTE/LTC standard uses 2400 bps. Variations:

- **2400 bps** (standard): Default, don't change
- **1200 bps**: Slower signal, larger bit periods
- **4800 bps**: Faster signal, smaller bit periods

**When to adjust**:
- Equipment spec mentions non-standard bit rate? Set it
- Decoder having trouble? Try reducing to 1200 or increasing to 4800
- If unsure, leave at 2400 (standard)

**How bit rate affects detection**:
- Higher bit rate = shorter bit periods = stricter timing
- Lower bit rate = longer bit periods = more tolerant

---

### 4. **Attempt Frame Decoding** (checkbox, default: ON)
**What it does**: Enables the decoder to search for real LTC frames in the signal

- **Checked (ON)**: Decoder tries multiple strategies to find actual timecode values
- **Unchecked (OFF)**: Skips frame decoding, uses only signal lock + time-based timecode

**When to disable**:
- Frame decoding is interfering with signal lock detection
- You don't need actual timecode values, just lock + elapsed time
- Signal is incompatible with frame decoding algorithms

**When to enable** (default):
- Want actual timecode values from SMPTE source
- Signal quality is good and you want real synchronization

---

## Layout Fix

The **Confidence Score** text box is now properly positioned on the right side of the Input Device row so nothing overlaps:

```
Input Device:        [28] PreSonus...       Confidence: [85 %]
Frames Per Second:   30
Sample Rate:         48000
...
```

Updates every audio block for real-time feedback.

---

## Troubleshooting Workflow

### If Signal Locks But Timecode Doesn't Update:

1. **Check Confidence Score**
   - Is it showing > 60%? 
   - If yes → signal is locking ✓
   - If no → go to "Signal Won't Lock" section

2. **Check Frame Decoding**
   - Is "Attempt Frame Decoding" enabled?
   - If disabled → enable it, signal might find real timecode
   - If enabled but not working → try disabling, use time-based instead

3. **Adjust Lock Threshold** if needed
   - If confidence bounces 50-70% → increase threshold to 0.65-0.70
   - If confidence solid 80%+ → you're good

### If Signal Won't Lock:

1. **Check audio levels** (-20 to -6 dB is ideal)

2. **Try different channels**
   - Change "Decode Mode" from Stereo → Left or Right

3. **Verify sample rate**
   - Most SMPTE sources work at 48 kHz
   - Try 44.1k or 96k if 48k doesn't work

4. **Adjust Lock Threshold**
   - Lower to 0.3-0.4 to catch weaker signals
   - (This accepts more noise but might help diagnosis)

5. **Check SMPTE source**
   - Verify it's outputting valid signal at expected FPS (30 default)
   - Try connecting to different audio interface
   - Check cables and connections

### If Timecode Keeps Jumping:

1. **Disable or reduce smoothing**
   - Set "Smoothing" to 0 (no averaging)
   - Currently set to 0 by default, but check if changed

2. **Check carrier/bit rate settings**
   - If you changed them, reset to defaults (2400 Hz, 2400 bps)
   - Wrong settings cause bit extraction timing issues

3. **Enable Frame Decoding**
   - Might provide more stable timecode values

---

## Parameter Combinations to Try

### For Weak/Noisy Signal:
```
Lock Threshold:     0.40
Carrier Freq:       2400 (unchanged)
Bit Rate:           2400 (unchanged)
Frame Decoding:     OFF
```
Uses only envelope detection, more forgiving.

### For Standard Clean SMPTE:
```
Lock Threshold:     0.60 (default)
Carrier Freq:       2400 (default)
Bit Rate:           2400 (default)
Frame Decoding:     ON (default)
```
Best for standard equipment.

### For Non-Standard Source:
```
Lock Threshold:     0.65
Carrier Freq:       [value from spectrum analyzer]
Bit Rate:           [value from equipment spec]
Frame Decoding:     ON (try both)
```
Customize for your specific source.

---

## Real-Time Feedback

All settings update immediately:
- **Confidence Score**: Updates every ~100ms with live signal quality
- **Carrier/Bit Rate**: Takes effect on next decoder initialization
- **Lock Threshold**: Applied immediately to next frame comparison
- **Frame Decoding**: Toggled immediately without restart

You can adjust these while receiving SMPTE signal and see results in real-time!

---

## Default Values Summary

| Setting | Default | Range | Standard |
|---------|---------|-------|----------|
| Lock Threshold | 0.60 | 0.0-1.0 | NTSC typical |
| Carrier Freq | 2400 Hz | 2000-2800 | LTC standard |
| Bit Rate | 2400 bps | 1200-4800 | LTC standard |
| Frame Decoding | ON | ON/OFF | Recommended |
| Smoothing | 0 | 0-30 | No jitter |

All settings persist across app restarts.
