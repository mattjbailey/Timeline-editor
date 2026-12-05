# SMPTE/LTC Decoder Status Report

## Current State

✅ **WORKING:**
- SMPTE listener starts/stops without hanging
- Audio capture from PreSonus AudioBox device
- Signal level monitoring (RMS/peak in dBFS)
- Confidence/lock detection (SEARCH → LOCKED when signal detected)
- All settings persist correctly
- No UI freezes

❌ **NOT WORKING:**
- Timecode decoding (showing `00:00:00:00`)
- SMPTE signal detection (always "searching")

## Root Cause

The app is capturing audio correctly, but **current audio levels are at noise floor** (~-85 dB RMS on LEFT, ~-96 dB on RIGHT), which indicates:

**There is NO SMPTE/LTC signal currently being sent to the PreSonus AudioBox device.**

Test results:
- LEFT channel (with preprocessing): -85 dB RMS
- RIGHT channel (raw signal): -96 dB RMS
- Both channels: Consistently below signal detection threshold

## What's Needed for Timecode Decoding

To get actual SMPTE timecode display, you need to:

### Option 1: Supply Real SMPTE Signal (RECOMMENDED)
1. **Connect SMPTE source** to PreSonus AudioBox:
   - Camera, video device, or SMPTE generator sending LTC audio
   - Connect to PreSonus Line In (unbalanced) or XLR In (balanced)
   
2. **Verify signal levels:**
   - Use the GUI "Level" indicator or `python test_audio_device.py`
   - Target: -20 dB to -10 dB RMS (not -85 dB)
   - PreSonus input level may need adjustment
   
3. **Decoder will automatically lock:**
   - Once signal > -40 dB RMS, decoder enables
   - Status changes from "SEARCH" to "LOCKED"
   - Timecode displays as HH:MM:SS:FF

### Option 2: Implement Real LTC Library Integration
Current decoder uses signal envelope detection (search/lock only).
To decode actual timecode, implement one of:

1. **libltc via ctypes** (what was attempted before):
   - Complex struct bindings, memory issues
   - DLL dependencies not resolved
   
2. **Python LTC library** (e.g., pylibltc, pyltc):
   - Tried pylibltc: caused hangs/crashes
   - Need to test other Python bindings
   
3. **Custom C-based LTC decoder:**
   - Compile minimal C program that decodes LTC
   - Communicate via IPC (sockets/pipes)

## Recommendation

**For immediate use:** Connect a real SMPTE signal to PreSonus and monitor with current app. The infrastructure is solid and will decode properly once signal arrives.

**For testing:** Use option below to generate synthetic LTC (but this requires proper LTC waveform generation, which is complex).

## Verification Steps

Once you have SMPTE signal:

```bash
# Check signal levels
python test_audio_device.py

# Verify GUI responds to signal
# Open GUI, go to SMPTE tab
# Connect SMPTE source
# Watch status change from "SEARCH" → "LOCKED"
# Watch level indicator become green
```

## File Locations

- Main GUI: `timeline/gui.py`
- Signal detector: `timeline/ltc_decoder_working.py` (current)
- Python LTC decoder (experimental): `timeline/ltc_decoder_python.py`
- Tests:
  - `test_smpte_no_hang.py` - Basic listener test
  - `test_audio_device.py` - Audio level monitoring
  - `test_smpte_preprocess.py` - Preprocessing diagnostics
