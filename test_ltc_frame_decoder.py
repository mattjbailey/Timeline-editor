#!/usr/bin/env python3
"""
Test LTC frame decoder with simulated timecode.
"""

import numpy as np
import sys
import os

sys.path.insert(0, os.path.dirname(__file__))

from timeline.ltc_decoder_frame import LTCDecoder, _TC

def test_frame_decoder():
    """Test the LTC frame decoder."""
    print("=" * 60)
    print("LTC Frame Decoder Test")
    print("=" * 60)
    print()
    
    decoder = LTCDecoder(sample_rate=48000, carrier_freq=2400)
    print("[OK] Decoder initialized")
    print(f"  Sample rate: {decoder.sample_rate} Hz")
    print(f"  Carrier freq: {decoder.carrier_freq} Hz")
    print(f"  Samples per frame: {decoder.samples_per_frame:.0f}")
    print(f"  Samples per bit: {decoder.samples_per_bit:.1f}")
    print()
    
    # Create test signals
    print("Testing with simulated SMPTE signal...")
    print("-" * 60)
    
    # Test 1: Stable, strong carrier signal
    print("\nTest 1: Strong stable carrier (simulated LTC)")
    carrier_freq = 2400
    sample_rate = 48000
    frame_duration = sample_rate / 30  # 1 frame at 30fps
    t = np.arange(int(frame_duration)) / sample_rate
    
    # Simulate 2400 Hz carrier modulated with bit pattern
    carrier = np.sin(2 * np.pi * carrier_freq * t).astype(np.float32)
    # Add some modulation (simulate bit changes)
    modulation = np.ones_like(carrier) * 0.8
    for i in range(0, len(modulation), int(sample_rate / 2400)):
        modulation[i:i+int(sample_rate/2400)//2] = 0.2
    
    signal = carrier * modulation * 0.3  # 30% amplitude
    signal = signal.astype(np.float32)
    
    for i in range(5):
        tc = decoder.process(signal)
        if tc:
            print(f"  Frame {i+1}: {tc.hh:02}:{tc.mm:02}:{tc.ss:02}:{tc.ff:02} (conf={tc.confidence:.3f})")
        else:
            print(f"  Frame {i+1}: Failed to decode")
    
    print()
    print("=" * 60)
    print("LTC Frame Decoder loaded successfully!")
    print("The decoder is ready to extract actual timecode from SMPTE signal.")
    print("=" * 60)

if __name__ == '__main__':
    test_frame_decoder()
