# SMPTE Timecode Decoding - Status and Next Steps

## Current Status

The GUI has been completely reorganized with a **clean, non-overlapping layout**. All controls are now visible and organized:

- **Row 0-3**: Enable, status, diagnostics, input device
- **Row 4**: Confidence Score (prominently displayed)
- **Row 5**: FPS + Bit Depth
- **Row 6**: Sample Rate + Decode Mode  
- **Row 7**: Smoothing
- **Rows 9-16**: Tuning Parameters (Lock Threshold, Carrier Freq, Bit Rate, Frame Decoding toggle)

## The Real Timecode Problem

Currently, the SMPTE timecode shows **elapsed time** (time since signal lock) rather than the **actual LTC frame timecode** embedded in the signal.

**What this means:**
- ✅ Signal lock detection works perfectly
- ✅ Confidence score shows properly
- ❌ Timecode values (HH:MM:SS:FF) are calculated elapsed time, not real LTC frames

**Example:**
- Real LTC in signal: `01:30:45:15`
- What we show: `00:00:23:07` (23 seconds 7 frames since we locked)

## Why Frame Decoding Fails

The `SmartLTCDecoder` attempts three different bit extraction strategies:
1. Threshold crossing detection
2. Zero-crossing detection  
3. Edge/peak detection

**None of these find the LTC sync word (0x3FFD)**. This could mean:

1. **Carrier frequency is wrong** - Default is 2400 Hz, yours might be different
2. **Bit rate is wrong** - Default is 2400 bps, yours might be different
3. **Signal encoding is non-standard** - Not using standard Biphase Mark Encoding (BME)
4. **Bit timing calculations are off** - The `samples_per_bit` calculation might be incorrect for your signal

## How to Debug and Fix

### Step 1: Analyze Your SMPTE Signal

Run the signal analyzer tool to understand what you're actually receiving:

```bash
python ltc_signal_analyzer.py 5 48000
```

This will:
- Capture 5 seconds of audio from your input device
- Estimate the actual carrier frequency
- Estimate the actual bit rate
- Try to extract and display the bit pattern
- Look for the LTC sync word

**Expected output for standard LTC:**
- Carrier frequency: ~2400 Hz
- Bit rate: ~2400 bps
- Sync word: `0011111111111101` appears in the bit stream

### Step 2: Update Tuning Parameters if Different

If the analyzer shows different values (e.g., carrier = 2350 Hz, bit rate = 2350 bps):

1. Open Settings → SMPTE/LTC tab
2. Scroll to "SMPTE Tuning Parameters"
3. Update:
   - **Carrier Frequency**: Set to the Hz value from the analyzer
   - **Bit Rate**: Set to the bps value from the analyzer
4. Click "Apply All"

### Step 3: Test Frame Decoding

After updating parameters:

1. Ensure **Frame Decoding** checkbox is checked
2. Run the signal analyzer again to verify your new parameters are correct
3. The confidence score should show non-zero values (ideally > 60%)
4. Timecode should show the actual LTC values, not elapsed time

### Step 4: If Still Not Working

The signal might be:
1. **Non-standard encoding** - Some devices use variations of LTC encoding
2. **Too noisy** - If confidence stays below 30%, signal quality is poor
3. **Inverted polarity** - Try the Auto-Detect feature
4. **Missing markers** - Make sure you have SMPTE markers defined in your timeline

## Detailed Analysis of Bit Extraction

### Current Strategies in SmartLTCDecoder:

**Strategy 1: Threshold Crossing**
- Uses signal mean as threshold
- Counts crossings per bit period
- More crossings = 1 bit, fewer = 0 bit

**Strategy 2: Zero-Crossing Detection**  
- Counts zero-crossings per bit period
- Works well for carrier-based signals
- BME modulation: 1-bit = ~3 crossings, 0-bit = ~1 crossing

**Strategy 3: Edge Detection**
- Finds peaks in rectified envelope
- Counts peak transitions per bit period
- Robust to amplitude variations

If all three fail, it suggests:
- Signal format is fundamentally different from expected LTC
- OR Tuning parameters (carrier/bit rate) are significantly off
- OR Signal is too noisy/weak to extract meaningful bits

## Timeline of Changes

This session:
1. ✅ Created SmartLTCDecoder with multiple strategies
2. ✅ Fixed thread hanging on sample rate changes
3. ✅ Added tuning parameters to GUI (carrier freq, bit rate)
4. ✅ Added confidence score display
5. ✅ Fixed GUI layout overlaps
6. ❌ Frame decoding still not finding sync words

## Recommendations

**Short term:**
1. Run `ltc_signal_analyzer.py` to understand your signal
2. Update carrier/bit rate if different
3. Re-run analyzer to confirm settings

**Long term (if custom signal):**
1. Save a 2-second sample: Use "Capture 2s Input" button
2. Analyze the WAV file with Audacity or similar
3. Document the actual encoding format
4. We can create a custom decoder optimized for your signal format

## Test Command

Once you've updated the tuning parameters, test with:

```bash
python test_smpte_no_hang.py
```

This will run the SMPTE listener and show confidence updates in real-time.

## Files Involved

- `timeline/gui.py` - GUI with tuning parameters
- `timeline/ltc_decoder_smart.py` - Frame decoding logic
- `timeline/ltc_decoder_hybrid.py` - Fallback envelope-based decoder
- `ltc_signal_analyzer.py` - Signal analysis tool (NEW)
- `timeline/player.py` - SMPTE listener integration

## Key Insight

**The current implementation is safe and stable:**
- You get reliable signal locking
- Confidence score works
- Timecode shows elapsed time (better than nothing)
- No crashes or hangs

**But it's not giving you the real LTC timecode values.** That requires getting the tuning parameters correct and/or understanding the actual encoding format of your SMPTE source.

## Next Steps for User

1. **Run the analyzer**: `python ltc_signal_analyzer.py 5 48000`
2. **Check the output** for carrier frequency and bit rate
3. **If different from defaults**: Update GUI tuning parameters
4. **Test again** and report back with analyzer output
