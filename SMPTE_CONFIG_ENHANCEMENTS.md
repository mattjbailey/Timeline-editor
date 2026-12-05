# SMPTE Config Screen Enhancements

## Changes Made

### 1. Confidence Score Display
Added a new read-only field that displays the current signal confidence score as a percentage:
- **Location**: SMPTE config screen, row 3
- **Display**: Shows "-- %" when no signal, updates to "0-100 %" when decoder is running
- **Updates**: Real-time, refreshes with each audio block (~100ms)
- **Color**: Blue text to distinguish from other fields
- **Formula**: `confidence * 100` (e.g., 0.75 → 75%)

### 2. Frames Per Second (FPS) Selector
Enhanced the existing frame rate selector with clearer labeling:
- **Label Changed**: "Frame Rate:" → "Frames Per Second:" (clearer terminology)
- **Location**: SMPTE config screen, row 4
- **Options**: 23.976, 24, 25, 29.97, 30 fps
- **Default**: 30 fps (NTSC standard)
- **Persistent**: Saved in settings, survives app restart

### 3. Diagnostic Display Update
Updated the status line to include FPS value:
- **Format**: `Decoder: [type] | Device: [dev] | SR: [rate] | Bit: [depth] | FPS: [fps] | Conf: [confidence]`
- **Example**: `Decoder: ltc-smart | Device: [28] PreSonus | SR: 48000 | Bit: 16-bit | FPS: 30 | Conf: 0.85`
- **Updates**: Shows current configured FPS and live confidence reading

---

## SMPTE Signal Quality Guide

The **Confidence Score** indicates how strong/reliable the SMPTE signal is:

| Confidence | Status | Meaning |
|------------|--------|---------|
| 0-20% | Searching | No signal or very weak/noisy |
| 20-60% | Weak | Signal present but unreliable |
| 60-85% | Good | Solid lock, reliable timecode |
| 85-100% | Excellent | Strong, clean signal |

**Lock Threshold**: Default is 60%. The app shows "SMPTE: locked" when confidence >= 60%.

---

## Default Frames Per Second

**The default FPS is 30** (NTSC video standard)

This represents:
- 30 frames per second
- 1 LTC frame every 33.33 milliseconds  
- 80 bits per frame at 2400 bps
- 80,000 bits per second total bitrate

---

## How Confidence is Calculated

The SmartLTCDecoder calculates confidence based on:

1. **Frame Decoding Success** (when possible)
   - Successfully finding and decoding real LTC frames → 70% confidence

2. **Signal Envelope Stability** (fallback method)
   - Measures variance in signal strength
   - High stability = high confidence (up to 95%)
   - Noisy signal = lower confidence

3. **Lock Persistence**
   - Confidence maintained while signal is locked
   - Drops when signal becomes unstable

---

## Config Screen Layout

```
SMPTE / LTC Configuration
┌─────────────────────────────────────────────────────────────┐
│ ☑ Enable SMPTE/LTC (acts as transport when no audio)       │
│                                                              │
│ Status: SMPTE: locked | Level: -15 dB | Timecode: 00:00:00:15
│ Decoder: ltc-smart | Device: [28] | SR: 48000 | Bit: 16-bit│
│ | FPS: 30 | Conf: 85%                                       │
│                                                              │
│ Confidence Score:    85 %                    ← NEW FIELD   │
│ Frames Per Second:   30 fps                  ← ENHANCED    │
│ Sample Rate:         48000                                  │
│ Bit Depth:          16-bit                                  │
│ Input Device:        [28] PreSonus AudioBox iTwo           │
│ ...                                                          │
└─────────────────────────────────────────────────────────────┘
```

---

## Technical Notes

- Confidence score is calculated **per audio block** (typically ~100ms)
- FPS setting affects timecode calculation in the decoder:
  - At 30 fps: 30 frames per second
  - At 29.97 fps: 29.97 frames per second (NTSC drop-frame compatible)
  - At 23.976 fps: 23.976 frames per second (film compatible)
  
- The FPS value is stored in `self.settings["smpte_frame_rate"]` and persists across app restarts

- Confidence display is **read-only** - it reflects the decoder's assessment, not user-configurable

---

## Troubleshooting Low Confidence

If your confidence score is stuck below 60%:

1. **Check audio input level** (-20 to -6 dB is ideal)
2. **Verify device selection** (should show your SMPTE input device)
3. **Try different channels** (Left/Right/Stereo option)
4. **Change sample rate** (48k is most common, try 44.1k or 96k)
5. **Check SMPTE source** (verify it's outputting valid signal at correct FPS)
6. **Reduce system noise** (electromagnetic interference can reduce confidence)
