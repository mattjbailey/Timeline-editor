"""
LTC Signal Analyzer - Diagnostic tool to understand actual SMPTE signal format.

Usage:
    python ltc_signal_analyzer.py [duration_seconds] [sample_rate]
    
This tool captures audio from the default input device and analyzes:
1. Carrier frequency (primary tone)
2. Modulation pattern (bit encoding)
3. Signal strength and stability
4. Bit timing and rate
5. Attempts to extract raw bit patterns
"""

import sys
import numpy as np
import sounddevice as sd
try:
    from scipy.fft import rfft, rfftfreq
    HAS_SCIPY = True
except ImportError:
    HAS_SCIPY = False
    print("Warning: scipy not available - frequency analysis will be limited")


def analyze_carrier(signal, sample_rate):
    """Estimate the carrier frequency using zero-crossing counting."""
    # Count zero crossings
    zero_crossings = np.where(np.diff(np.sign(signal)))[0]
    
    if len(zero_crossings) < 10:
        return None, 0
    
    # Average spacing between crossings
    spacing = np.mean(np.diff(zero_crossings))
    
    # Carrier frequency (2 crossings per period)
    carrier_freq = sample_rate / (2 * spacing)
    
    return carrier_freq, len(zero_crossings)


def estimate_bit_rate(signal, sample_rate, estimated_carrier=None):
    """Estimate the bit rate from modulation pattern."""
    # Get envelope of signal
    from scipy import signal as sig_mod
    analytic_signal = sig_mod.hilbert(signal)
    amplitude = np.abs(analytic_signal)
    
    # Smooth envelope
    window_size = int(sample_rate * 0.001)  # 1ms window
    if window_size < 1:
        window_size = 1
    smoothed = np.convolve(amplitude, np.ones(window_size)/window_size, mode='same')
    
    # Find modulation pattern
    env_diff = np.abs(np.diff(smoothed))
    
    # Threshold to find transitions
    threshold = np.mean(env_diff) + np.std(env_diff)
    transitions = np.where(env_diff > threshold)[0]
    
    if len(transitions) < 10:
        return None, transitions
    
    # Average spacing
    spacing = np.mean(np.diff(transitions))
    
    # Each bit has ~2 transitions (mark-space encoding)
    samples_per_bit = spacing / 2
    
    if samples_per_bit < 1:
        return None, transitions
    
    bit_rate = sample_rate / samples_per_bit
    
    return bit_rate, transitions


def extract_bits_simple(signal, sample_rate, estimated_bit_rate=None):
    """Extract bits using simple envelope following."""
    # Rectify and smooth
    abs_sig = np.abs(signal)
    
    window_size = int(sample_rate * 0.001)
    if window_size < 1:
        window_size = 1
    smoothed = np.convolve(abs_sig, np.ones(window_size)/window_size, mode='same')
    
    # Threshold
    threshold = np.mean(smoothed)
    bits = (smoothed > threshold).astype(int)
    
    # If bit rate is known, resample to bit periods
    if estimated_bit_rate and estimated_bit_rate > 100:
        samples_per_bit = int(sample_rate / estimated_bit_rate)
        
        resampled_bits = []
        for i in range(0, len(bits) - samples_per_bit, samples_per_bit):
            segment = bits[i:i+samples_per_bit]
            resampled_bits.append(1 if np.mean(segment) > 0.5 else 0)
        
        return resampled_bits
    
    return bits.tolist()


def main():
    duration = float(sys.argv[1]) if len(sys.argv) > 1 else 5.0
    sample_rate = int(sys.argv[2]) if len(sys.argv) > 2 else 48000
    
    print(f"LTC Signal Analyzer")
    print(f"==================")
    print(f"Duration: {duration}s")
    print(f"Sample rate: {sample_rate} Hz")
    print(f"\nRecording from default input device...")
    print(f"Listening for LTC/SMPTE signal...\n")
    
    # Record audio
    signal = sd.rec(int(duration * sample_rate), samplerate=sample_rate, channels=1, dtype='float32')
    sd.wait()
    signal = signal.flatten()
    
    print(f"Signal recorded: {len(signal)} samples")
    print(f"RMS level: {np.sqrt(np.mean(signal**2)):.6f}")
    print(f"Peak level: {np.max(np.abs(signal)):.6f}")
    print()
    
    # Analyze carrier
    print("=== CARRIER ANALYSIS ===")
    carrier_freq, zero_xings = analyze_carrier(signal, sample_rate)
    if carrier_freq:
        print(f"Estimated carrier frequency: {carrier_freq:.1f} Hz")
        print(f"Zero crossings found: {zero_xings}")
    else:
        print("Could not estimate carrier frequency")
    print()
    
    # Analyze modulation
    print("=== MODULATION ANALYSIS ===")
    try:
        bit_rate, transitions = estimate_bit_rate(signal, sample_rate, carrier_freq)
        if bit_rate:
            print(f"Estimated bit rate: {bit_rate:.1f} bps")
            print(f"Modulation transitions found: {len(transitions)}")
        else:
            print("Could not estimate bit rate")
    except ImportError:
        print("scipy required for modulation analysis")
    print()
    
    # Try bit extraction
    print("=== BIT EXTRACTION ===")
    try:
        extracted_bits = extract_bits_simple(signal, sample_rate, bit_rate if 'bit_rate' in locals() else None)
        if extracted_bits:
            print(f"Extracted {len(extracted_bits)} bits")
            
            # Show first 80 bits (approximately one frame)
            print(f"First 80 bits (frame 0): {''.join(str(b) for b in extracted_bits[:80])}")
            print()
            
            # Look for sync word pattern
            print("=== SYNC WORD SEARCH ===")
            bits_str = ''.join(str(b) for b in extracted_bits[:200])
            
            # Search for 0x3FFD (0011111111111101) or inverted
            sync_word = '0011111111111101'
            inverted_sync = '1100000000000010'
            
            if sync_word in bits_str:
                pos = bits_str.index(sync_word)
                print(f"Found sync word 0x3FFD at bit position {pos}")
                # Show context
                start = max(0, pos - 16)
                end = min(len(bits_str), pos + 32)
                print(f"Context: {bits_str[start:end]}")
            elif inverted_sync in bits_str:
                pos = bits_str.index(inverted_sync)
                print(f"Found inverted sync word at bit position {pos}")
                # Show context
                start = max(0, pos - 16)
                end = min(len(bits_str), pos + 32)
                print(f"Context: {bits_str[start:end]}")
            else:
                print("No sync word pattern found")
                
                # Show most common 16-bit patterns
                print("\nMost common 16-bit patterns in first 200 bits:")
                patterns = {}
                for i in range(len(bits_str) - 16):
                    pattern = bits_str[i:i+16]
                    patterns[pattern] = patterns.get(pattern, 0) + 1
                
                sorted_patterns = sorted(patterns.items(), key=lambda x: x[1], reverse=True)
                for pattern, count in sorted_patterns[:10]:
                    print(f"  {pattern}: {count} occurrences")
    except Exception as e:
        print(f"Error during bit extraction: {e}")
    
    print("\n=== SUMMARY ===")
    print("If carrier frequency is wrong (not ~2400 Hz),")
    print("update smpte_carrier_freq in the GUI Tuning Parameters")
    print()
    if 'bit_rate' in locals() and bit_rate:
        print(f"If bit rate is wrong (not ~2400 bps),")
        print(f"update smpte_bitrate in the GUI Tuning Parameters")
    
    if carrier_freq and bit_rate:
        expected_frame_duration = 1600 * (48000 / sample_rate)  # at 30fps
        print(f"\nExpected frame duration at {sample_rate}Hz: ~{expected_frame_duration:.0f} samples")


if __name__ == '__main__':
    try:
        main()
    except KeyboardInterrupt:
        print("\nInterrupted by user")
    except Exception as e:
        print(f"Error: {e}")
        import traceback
        traceback.print_exc()
