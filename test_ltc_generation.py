#!/usr/bin/env python
"""
Generate and decode synthetic LTC frame to verify decoder works.
"""
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import numpy as np
from timeline.ltc_decoder_python import Decoder

def generate_ltc_frame(hh=1, mm=23, ss=45, ff=15, sample_rate=48000, fps=30):
    """
    Generate a proper LTC frame with biphase mark encoding.
    
    LTC frame structure (80 bits):
    - Bits 0-3: Frame units (BCD, LSB first)
    - Bits 4-7: Frame tens (BCD, LSB first)
    - Bits 8-11: Second units
    - Bits 12-15: Second tens
    - Bits 16-19: Minute units
    - Bits 20-23: Minute tens
    - Bits 24-27: Hour units
    - Bits 28-31: Hour tens
    - Bits 32-63: Data/flags
    - Bits 64-79: Sync word 0x3FFD
    """
    
    # Build 80-bit frame
    bits = [0] * 80
    
    # Helper: encode BCD digit into 4 bits (LSB first)
    def encode_bcd(digit, start_bit):
        d = int(digit)
        bits[start_bit] = (d >> 0) & 1
        bits[start_bit+1] = (d >> 1) & 1
        bits[start_bit+2] = (d >> 2) & 1
        bits[start_bit+3] = (d >> 3) & 1
    
    # Encode timecode
    ff_u = ff % 10
    ff_t = ff // 10
    ss_u = int(ss) % 10
    ss_t = int(ss) // 10
    mm_u = int(mm) % 10
    mm_t = int(mm) // 10
    hh_u = int(hh) % 10
    hh_t = int(hh) // 10
    
    encode_bcd(ff_u, 0)
    encode_bcd(ff_t, 4)
    encode_bcd(ss_u, 8)
    encode_bcd(ss_t, 12)
    encode_bcd(mm_u, 16)
    encode_bcd(mm_t, 20)
    encode_bcd(hh_u, 24)
    encode_bcd(hh_t, 28)
    
    # Sync word (bits 64-79): 0x3FFD = 0011111111111101
    sync = 0x3FFD
    for i in range(16):
        bits[64 + i] = (sync >> (15 - i)) & 1
    
    # Generate audio frame with biphase mark encoding
    # Biphase mark:
    # - 1 bit: transition in middle (like Manchester encoding)
    # - 0 bit: transition at boundary only
    
    frame_duration = 1.0 / fps  # seconds per frame
    samples_per_frame = int(sample_rate * frame_duration)
    samples_per_bit = samples_per_frame / 80.0
    
    signal = np.zeros(samples_per_frame, dtype=np.float32)
    
    # 2400 Hz LTC carrier
    carrier_freq = 2400.0
    
    for bit_idx, bit_val in enumerate(bits):
        bit_start = int(bit_idx * samples_per_bit)
        bit_end = int((bit_idx + 1) * samples_per_bit)
        bit_samples = bit_end - bit_start
        
        t = np.arange(bit_samples) / sample_rate
        
        if bit_val == 1:
            # 1 bit: phase reversal in middle (simulate with amplitude modulation)
            # High amplitude then low (or phase shift)
            if bit_samples > 0:
                half = bit_samples // 2
                signal[bit_start:bit_start+half] = np.sin(2*np.pi*carrier_freq*t[:half]) * 0.9
                signal[bit_start+half:bit_end] = -np.sin(2*np.pi*carrier_freq*t[half:]) * 0.9
        else:
            # 0 bit: continuous carrier
            t_full = np.arange(bit_end - bit_start) / sample_rate
            signal[bit_start:bit_end] = np.sin(2*np.pi*carrier_freq*t_full) * 0.9
    
    return signal, f"{hh:02}:{mm:02}:{ss:02}:{ff:02}"

def test_decoder():
    """Test LTC decoder with synthetic signal."""
    print("[TEST] Initializing Python LTC decoder...")
    decoder = Decoder(sample_rate=48000, fps=30)
    
    # Generate synthetic LTC frames
    test_cases = [
        (1, 23, 45, 15),
        (0, 0, 0, 0),
        (10, 30, 0, 5),
    ]
    
    total_decoded = 0
    total_tested = 0
    
    for hh, mm, ss, ff in test_cases:
        print(f"\n[TEST] Generating LTC frame: {hh:02}:{mm:02}:{ss:02}:{ff:02}")
        signal, tc_label = generate_ltc_frame(hh=hh, mm=mm, ss=ss, ff=ff)
        print(f"[TEST]   Signal: {len(signal)} samples")
        print(f"[TEST]   RMS: {np.sqrt(np.mean(signal**2)):.3f}")
        print(f"[TEST]   Peak: {np.max(np.abs(signal)):.3f}")
        
        # Test decoding multiple times (should eventually lock)
        for attempt in range(1, 6):
            tc = decoder.process(signal)
            if tc and tc.confidence > 0.5:
                result = f"{tc.hh:02}:{tc.mm:02}:{tc.ss:02}:{tc.ff:02}"
                print(f"[TEST]   Attempt {attempt}: ✓ Decoded {result} (conf={tc.confidence:.2f})")
                total_decoded += 1
                break
            else:
                confidence = tc.confidence if tc else 0.0
                print(f"[TEST]   Attempt {attempt}: decoded {confidence:.2f}")
        
        total_tested += 1
    
    print(f"\n[TEST] Results: {total_decoded}/{total_tested} frames decoded successfully")
    return total_decoded == total_tested

if __name__ == '__main__':
    try:
        success = test_decoder()
        sys.exit(0 if success else 1)
    except Exception as e:
        print(f"[TEST] FATAL: {e}")
        import traceback
        traceback.print_exc()
        sys.exit(1)
