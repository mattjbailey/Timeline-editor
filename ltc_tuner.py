#!/usr/bin/env python3
"""
Advanced LTC Signal Analyzer and Tuner
=====================================

This tool captures SMPTE/LTC signal and automatically:
1. Detects carrier frequency
2. Estimates bit rate
3. Tries to extract and decode timecode
4. Suggests tuning parameters
5. Validates sync word presence

Run: python ltc_tuner.py [duration] [sample_rate]
Example: python ltc_tuner.py 10 48000
"""

import sys
import os
import numpy as np
import sounddevice as sd
import json
import time

# Try to import scipy for FFT analysis
try:
    from scipy import signal as scipy_signal
    from scipy.fft import rfft, rfftfreq
    HAS_SCIPY = True
except ImportError:
    HAS_SCIPY = False
    print("Note: scipy not available - some analysis features will be limited")


def find_carrier_frequency_fft(signal, sample_rate):
    """Estimate carrier using FFT (requires scipy)."""
    if not HAS_SCIPY:
        return None, None
    
    try:
        # Compute FFT
        freqs = rfftfreq(len(signal), 1/sample_rate)
        fft = np.abs(rfft(signal))
        
        # Find peak in expected range (1500-3000 Hz for LTC)
        mask = (freqs >= 1500) & (freqs <= 3000)
        peak_idx = np.argmax(fft[mask])
        peak_freq = freqs[mask][peak_idx]
        
        return float(peak_freq), fft[mask][peak_idx]
    except Exception as e:
        print(f"FFT analysis failed: {e}")
        return None, None


def find_carrier_frequency_zerocross(signal, sample_rate):
    """Estimate carrier using zero-crossing counting."""
    try:
        # Count zero crossings
        zero_crossings = np.where(np.diff(np.sign(signal)))[0]
        
        if len(zero_crossings) < 20:
            return None
        
        # Average spacing between crossings (samples)
        spacings = np.diff(zero_crossings)
        avg_spacing = np.mean(spacings)
        
        # Carrier frequency (2 crossings per period)
        carrier_freq = sample_rate / (2 * avg_spacing)
        
        return float(carrier_freq)
    except Exception:
        return None


def find_bit_rate(signal, sample_rate, carrier_freq=None):
    """Estimate bit rate from envelope modulation."""
    try:
        if HAS_SCIPY:
            # Use Hilbert transform for envelope
            analytic = scipy_signal.hilbert(signal)
            envelope = np.abs(analytic)
        else:
            # Fallback: use absolute value
            envelope = np.abs(signal)
        
        # Smooth envelope
        window_size = max(1, int(sample_rate * 0.001))  # 1ms window
        smoothed = np.convolve(envelope, np.ones(window_size)/window_size, mode='same')
        
        # Find transitions in envelope
        env_diff = np.abs(np.diff(smoothed))
        threshold = np.mean(env_diff) + np.std(env_diff) * 0.5
        transitions = np.where(env_diff > threshold)[0]
        
        if len(transitions) < 10:
            return None
        
        # Average spacing between transitions
        spacings = np.diff(transitions)
        avg_spacing = np.median(spacings)
        
        # Each bit period should have ~2 transitions (BME)
        samples_per_bit = avg_spacing / 2
        
        if samples_per_bit < 1:
            return None
        
        bit_rate = sample_rate / samples_per_bit
        return float(bit_rate)
    except Exception as e:
        print(f"Bit rate estimation failed: {e}")
        return None


def extract_bits_smart(signal, sample_rate, carrier_freq, bit_rate):
    """Extract bits using multiple strategies, return best result."""
    if not carrier_freq or not bit_rate:
        return None, None, None
    
    samples_per_bit = sample_rate / bit_rate
    if samples_per_bit < 1:
        return None, None, None
    
    try:
        # Strategy 1: Envelope following
        abs_sig = np.abs(signal)
        window_size = max(1, int(sample_rate * 0.0005))
        smoothed = np.convolve(abs_sig, np.ones(window_size)/window_size, mode='same')
        
        # Threshold-based extraction
        threshold = np.mean(smoothed)
        bits_env = []
        
        for i in range(0, len(smoothed) - int(samples_per_bit), int(samples_per_bit)):
            segment = smoothed[i:i+int(samples_per_bit)]
            if len(segment) > 0:
                bits_env.append(1 if np.mean(segment) > threshold else 0)
        
        # Strategy 2: Zero-crossing counting
        zero_cross = np.where(np.diff(np.sign(signal)))[0]
        bits_zc = []
        
        for i in range(0, len(signal) - int(samples_per_bit), int(samples_per_bit)):
            bit_start = i
            bit_end = i + int(samples_per_bit)
            crossings = np.sum((zero_cross >= bit_start) & (zero_cross < bit_end))
            bits_zc.append(1 if crossings >= 2 else 0)
        
        # Prefer the longer bit sequence
        if len(bits_zc) > len(bits_env):
            return bits_zc, "zero-crossing", len(bits_zc)
        else:
            return bits_env, "envelope", len(bits_env)
    
    except Exception as e:
        print(f"Bit extraction failed: {e}")
        return None, None, None


def search_sync_word(bits):
    """Search for LTC sync word in bit sequence."""
    if not bits or len(bits) < 16:
        return None, None, None
    
    # Convert bits to string for searching
    bits_str = ''.join(str(int(b)) for b in bits)
    
    # LTC sync word is 0x3FFD = 0011111111111101
    sync_normal = '0011111111111101'
    sync_inverted = '1100000000000010'
    
    # Search for sync word
    for i in range(len(bits_str) - 16):
        window = bits_str[i:i+16]
        if window == sync_normal:
            return i, "normal", bits_str
        elif window == sync_inverted:
            return i, "inverted", bits_str
    
    return None, None, bits_str


def decode_ltc_timecode(bits_str, sync_pos, inverted=False):
    """Attempt to decode timecode from LTC frame starting before sync word."""
    try:
        if sync_pos < 58:  # Need at least 58 bits before sync
            return None
        
        # Timecode is 32 bits before the sync word
        tc_start = sync_pos - 58
        tc_bits = bits_str[tc_start:tc_start+32]
        
        if len(tc_bits) < 32:
            return None
        
        # Invert if signal was inverted
        if inverted:
            tc_bits = ''.join('1' if b == '0' else '0' for b in tc_bits)
        
        # Decode BCD nibbles
        def bcd_decode(bits_4char):
            val = 0
            for b in bits_4char:
                val = (val << 1) | int(b)
            return val if val < 10 else None
        
        ff_units = bcd_decode(tc_bits[0:4])
        ff_tens = bcd_decode(tc_bits[4:8])
        ss_units = bcd_decode(tc_bits[10:14])
        ss_tens = bcd_decode(tc_bits[14:18])
        mm_units = bcd_decode(tc_bits[20:24])
        mm_tens = bcd_decode(tc_bits[24:28])
        hh_units = bcd_decode(tc_bits[28:32]) if len(tc_bits) >= 32 else 0
        hh_tens = 0  # Usually 0 for most timecodes
        
        if None in [ff_units, ff_tens, ss_units, ss_tens, mm_units, mm_tens]:
            return None
        
        ff = ff_tens * 10 + ff_units
        ss = ss_tens * 10 + ss_units
        mm = mm_tens * 10 + mm_units
        hh = hh_tens * 10 + hh_units
        
        # Validate ranges
        if ff >= 30 or ss >= 60 or mm >= 60 or hh >= 24:
            return None
        
        return f"{hh:02d}:{mm:02d}:{ss:02d}:{ff:02d}"
    except Exception:
        return None


def analyze_signal(duration=5.0, sample_rate=48000):
    """Main analysis function."""
    print("\n" + "="*70)
    print("LTC SIGNAL ANALYZER & TUNER")
    print("="*70)
    print(f"\nRecording {duration}s of audio at {sample_rate}Hz...")
    print("Make sure your SMPTE/LTC signal is being sent now...\n")
    
    # Record audio
    signal = sd.rec(int(duration * sample_rate), samplerate=sample_rate, channels=1, dtype='float32')
    sd.wait()
    signal = signal.flatten()
    
    print(f"✓ Recorded {len(signal)} samples")
    rms = np.sqrt(np.mean(signal**2))
    peak = np.max(np.abs(signal))
    print(f"  RMS level: {rms:.6f}")
    print(f"  Peak level: {peak:.6f}")
    
    if rms < 0.001:
        print("\n⚠ WARNING: Signal level very low (< 0.001 RMS)")
        print("  Check that SMPTE/LTC is being sent to your input device")
        return None
    
    # Analyze carrier frequency
    print("\n" + "-"*70)
    print("CARRIER FREQUENCY ANALYSIS")
    print("-"*70)
    
    carrier_fft = None
    carrier_zc = find_carrier_frequency_zerocross(signal, sample_rate)
    print(f"\nZero-crossing method: {carrier_zc:.1f} Hz" if carrier_zc else "Zero-crossing method: Failed")
    
    if HAS_SCIPY:
        carrier_fft, peak_mag = find_carrier_frequency_fft(signal, sample_rate)
        print(f"FFT method:           {carrier_fft:.1f} Hz" if carrier_fft else "FFT method: Failed")
    
    carrier_freq = carrier_fft or carrier_zc
    if not carrier_freq:
        print("\n❌ Could not determine carrier frequency")
        return None
    
    print(f"\n✓ Estimated carrier: {carrier_freq:.1f} Hz")
    
    # Analyze bit rate
    print("\n" + "-"*70)
    print("BIT RATE ANALYSIS")
    print("-"*70)
    
    bit_rate = find_bit_rate(signal, sample_rate, carrier_freq)
    if bit_rate:
        print(f"\n✓ Estimated bit rate: {bit_rate:.1f} bps")
    else:
        print("\n⚠ Could not estimate bit rate, assuming standard 2400 bps")
        bit_rate = 2400
    
    # Extract bits
    print("\n" + "-"*70)
    print("BIT EXTRACTION")
    print("-"*70)
    
    bits, method, num_bits = extract_bits_smart(signal, sample_rate, carrier_freq, bit_rate)
    
    if bits:
        print(f"\n✓ Extracted {num_bits} bits using {method} method")
        print(f"  First 80 bits: {''.join(str(int(b)) for b in bits[:80])}")
    else:
        print("\n❌ Failed to extract bits")
        return None
    
    # Search for sync word
    print("\n" + "-"*70)
    print("SYNC WORD SEARCH")
    print("-"*70)
    
    bits_str = ''.join(str(int(b)) for b in bits)
    sync_pos, sync_type, _ = search_sync_word(bits)
    
    if sync_pos is not None:
        print(f"\n✓ Found sync word at bit position {sync_pos}")
        print(f"  Type: {sync_type}")
        
        # Try to decode timecode
        tc = decode_ltc_timecode(bits_str, sync_pos, inverted=(sync_type=="inverted"))
        if tc:
            print(f"\n✓✓ DECODED TIMECODE: {tc}")
            print(f"  (This is the real LTC timecode from your signal!)")
        else:
            print("\n⚠ Sync word found but couldn't decode timecode")
    else:
        print("\n⚠ Sync word NOT found")
        print("  Checking for partial patterns...")
        
        # Show most common patterns
        patterns = {}
        for i in range(len(bits_str) - 16):
            pattern = bits_str[i:i+16]
            patterns[pattern] = patterns.get(pattern, 0) + 1
        
        sorted_patterns = sorted(patterns.items(), key=lambda x: x[1], reverse=True)
        print(f"\n  Top 10 bit patterns:")
        for pattern, count in sorted_patterns[:10]:
            print(f"    {pattern}: {count} times")
    
    # Generate recommendations
    print("\n" + "="*70)
    print("TUNING RECOMMENDATIONS")
    print("="*70)
    
    # Compare with defaults
    default_carrier = 2400
    default_bitrate = 2400
    
    carrier_diff = abs(carrier_freq - default_carrier)
    bitrate_diff = abs(bit_rate - default_bitrate)
    
    print(f"\nCarrier Frequency:")
    print(f"  Default:    {default_carrier} Hz")
    print(f"  Detected:   {carrier_freq:.1f} Hz")
    print(f"  Difference: {carrier_diff:.1f} Hz")
    
    if carrier_diff > 50:
        print(f"  ⚠ RECOMMENDATION: Update carrier to {int(round(carrier_freq))}")
    else:
        print(f"  ✓ Carrier is standard")
    
    print(f"\nBit Rate:")
    print(f"  Default:    {default_bitrate} bps")
    print(f"  Detected:   {bit_rate:.1f} bps")
    print(f"  Difference: {bitrate_diff:.1f} bps")
    
    if bitrate_diff > 50:
        print(f"  ⚠ RECOMMENDATION: Update bit rate to {int(round(bit_rate))}")
    else:
        print(f"  ✓ Bit rate is standard")
    
    # Generate config
    config = {
        "carrier_freq": int(round(carrier_freq)),
        "bit_rate": int(round(bit_rate)),
        "sample_rate": sample_rate,
        "analysis_timestamp": time.strftime("%Y-%m-%d %H:%M:%S"),
        "sync_word_found": sync_pos is not None,
        "decoded_timecode": tc if sync_pos is not None and 'tc' in locals() else None
    }
    
    print("\n" + "="*70)
    print("NEXT STEPS")
    print("="*70)
    
    if sync_pos is not None and 'tc' in locals() and tc:
        print(f"""
✓ SUCCESS! Real timecode decoded: {tc}

To enable real timecode in the GUI:
1. Go to Settings → SMPTE/LTC tab
2. Scroll to SMPTE Tuning Parameters
3. Set Carrier Frequency to: {int(round(carrier_freq))} Hz
4. Set Bit Rate to: {int(round(bit_rate))} bps
5. Ensure "Frame Decoding" checkbox is CHECKED
6. Click "Apply All"

The decoder should now show real timecode instead of elapsed time.
""")
    else:
        print(f"""
⚠ Could not decode real timecode yet.

To try with updated parameters:
1. Go to Settings → SMPTE/LTC tab
2. Scroll to SMPTE Tuning Parameters
3. Set Carrier Frequency to: {int(round(carrier_freq))} Hz (detected)
4. Set Bit Rate to: {int(round(bit_rate))} bps (detected)
5. Ensure "Frame Decoding" checkbox is CHECKED
6. Click "Apply All"

Then run this analyzer again to see if sync word appears.

If still no timecode:
- Your SMPTE signal might use non-standard encoding
- Try running with "Frame Decoding" UNCHECKED to use envelope lock instead
- Share the detected carrier/bitrate values for further analysis
""")
    
    # Save config
    config_path = os.path.join(os.getcwd(), "ltc_tuner_config.json")
    try:
        with open(config_path, 'w') as f:
            json.dump(config, f, indent=2)
        print(f"\n✓ Config saved to: {config_path}")
    except Exception as e:
        print(f"\n⚠ Could not save config: {e}")
    
    return config


if __name__ == '__main__':
    try:
        duration = float(sys.argv[1]) if len(sys.argv) > 1 else 10.0
        sample_rate = int(sys.argv[2]) if len(sys.argv) > 2 else 48000
        
        config = analyze_signal(duration, sample_rate)
        
        if config and config.get('sync_word_found'):
            print("\n" + "="*70)
            print("✓✓✓ REAL TIMECODE FOUND - Frame decoding should work! ✓✓✓")
            print("="*70)
        
    except KeyboardInterrupt:
        print("\n\nInterrupted by user")
    except Exception as e:
        print(f"\n❌ Error: {e}")
        import traceback
        traceback.print_exc()
