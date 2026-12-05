#!/usr/bin/env python
"""
Test the Python LTC decoder with synthetic LTC signal.
"""
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import numpy as np
from timeline.ltc_decoder_python import Decoder

def generate_ltc_frame(hh=1, mm=30, ss=45, ff=15, sample_rate=48000, fps=30):
    """
    Generate a synthetic LTC frame with given timecode.
    Returns a numpy array of audio samples.
    
    Very simplified: just generate a frequency-shifted sine wave
    to simulate LTC envelope.
    """
    frame_duration = 1.0 / fps  # seconds
    samples_per_frame = int(sample_rate * frame_duration)
    
    # Create time vector
    t = np.linspace(0, frame_duration, samples_per_frame, endpoint=False)
    
    # Generate a modulated sine wave (simulating LTC bit transitions)
    # LTC uses ~2400 Hz carrier with ~1200 Hz biphase modulation
    carrier_freq = 2400  # Hz
    mod_freq = 100  # Hz (envelope modulation for bits)
    
    # Carrier
    carrier = np.sin(2 * np.pi * carrier_freq * t)
    
    # Amplitude modulation to simulate bits
    # Create a simple pattern: alternating high/low amplitude
    bit_pattern = np.tile([0.8, 0.2, 0.8, 0.2], samples_per_frame // 4 + 1)[:samples_per_frame]
    
    # Modulated LTC signal
    signal = carrier * bit_pattern
    
    return signal.astype(np.float32), f"{hh:02}:{mm:02}:{ss:02}:{ff:02}"

def test_decoder():
    """Test LTC decoder with synthetic signal."""
    print("[TEST] Initializing Python LTC decoder...")
    decoder = Decoder(sample_rate=48000, fps=30)
    
    # Generate synthetic LTC frame
    print("[TEST] Generating synthetic LTC frame (01:30:45:15)...")
    signal, tc_label = generate_ltc_frame(hh=1, mm=30, ss=45, ff=15)
    print(f"[TEST] Generated {len(signal)} samples, {signal.dtype}")
    print(f"[TEST] Signal level: RMS={np.sqrt(np.mean(signal**2)):.3f}, Peak={np.max(np.abs(signal)):.3f}")
    
    # Process multiple copies of the frame to accumulate bits
    print("[TEST] Processing frames...")
    for i in range(5):
        print(f"[TEST] Processing chunk {i+1}...")
        tc = decoder.process(signal)
        if tc:
            result = f"{tc.hh:02}:{tc.mm:02}:{tc.ss:02}:{tc.ff:02} (conf={tc.confidence:.2f})"
            print(f"[TEST] Result: {result}")
            if tc.confidence > 0.5:
                print(f"[TEST] ✓ Decoded timecode: {result}")
                return True
    
    print("[TEST] ✗ No timecode decoded")
    return False

if __name__ == '__main__':
    try:
        success = test_decoder()
        sys.exit(0 if success else 1)
    except Exception as e:
        print(f"[TEST] FATAL: {e}")
        import traceback
        traceback.print_exc()
        sys.exit(1)
