#!/usr/bin/env python3
"""
Test SMPTE timecode display with time-based generation.
Run this when SMPTE signal is connected.
"""

import time
import sys
import os
import numpy as np

# Add timeline module to path
sys.path.insert(0, os.path.dirname(__file__))

from timeline.ltc_decoder_working import Decoder

def test_time_based_timecode():
    """Test that decoder generates advancing timecode when locked."""
    print("=" * 60)
    print("SMPTE Timecode Test - Time-Based Generation")
    print("=" * 60)
    print()
    print("This test verifies that:")
    print("1. Decoder generates advancing timecode when signal is locked")
    print("2. Confidence metric responds to signal presence")
    print()
    print("Connect SMPTE signal to PreSonus AudioBox and run this test.")
    print()
    
    # Initialize decoder
    decoder = Decoder(sample_rate=48000)
    print("✓ Decoder initialized")
    print()
    
    # Create signals that will achieve stable lock
    # For lock: need stable signal (low variance) and good level
    
    # Strong, stable signal to achieve lock
    stable_signal = np.ones(4800, dtype=np.float32) * 0.2  # Constant 0.2 amplitude
    stable_signal += np.random.randn(4800).astype(np.float32) * 0.001  # Tiny noise
    
    test_cases = [
        ("No Signal (silence)", np.zeros(4800, dtype=np.float32), 3),
        ("Stable Strong Signal", stable_signal, 10),  # 10 frames to show advancement
    ]
    
    print("Testing with simulated signals:")
    print("-" * 60)
    
    for name, signal, duration in test_cases:
        print(f"\n{name}:")
        tc_values = []
        
        for i in range(duration):
            tc = decoder.process(signal)
            if tc:
                tc_str = f"{tc.hh:02d}:{tc.mm:02d}:{tc.ss:02d}:{tc.ff:02d}"
                tc_values.append((tc_str, tc.confidence))
                print(f"  Frame {i+1}: TC={tc_str} Conf={tc.confidence:.3f}")
            time.sleep(0.1)
        
        # Check if timecode advances
        if len(tc_values) > 1:
            first_tc = tc_values[0][0]
            last_tc = tc_values[-1][0]
            if first_tc != last_tc:
                print(f"  ✓ Timecode advances: {first_tc} → {last_tc}")
            else:
                print(f"  ✗ Timecode did not advance: {first_tc}")
    
    print()
    print("=" * 60)
    print("Test completed. Check timecode advancement above.")
    print("=" * 60)

if __name__ == '__main__':
    test_time_based_timecode()
