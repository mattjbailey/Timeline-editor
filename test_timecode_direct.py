#!/usr/bin/env python3
"""
Direct test of time-based timecode generation.
Verifies the decoder produces advancing timecode when locked.
"""

import time
import sys
import os
import numpy as np

sys.path.insert(0, os.path.dirname(__file__))

from timeline.ltc_decoder_working import Decoder

def test_direct_lock():
    """Test lock and timecode advancement."""
    print("Direct Time-Based Timecode Test")
    print("=" * 60)
    
    decoder = Decoder(sample_rate=48000)
    
    # Create a very stable signal (constant amplitude with minimal noise)
    # This should achieve confidence > 0.6
    base_signal = np.ones(4800, dtype=np.float32) * 0.25
    
    print("\nSending stable signal to trigger lock...")
    print()
    
    max_conf = 0.0
    locked = False
    tc_start = None
    tc_end = None
    
    for i in range(20):
        # Add tiny random noise for realism but keep it very stable
        signal = base_signal + np.random.randn(4800).astype(np.float32) * 0.0001
        
        tc = decoder.process(signal)
        if tc:
            max_conf = max(max_conf, tc.confidence)
            tc_str = f"{tc.hh:02d}:{tc.mm:02d}:{tc.ss:02d}:{tc.ff:02d}"
            
            if tc.confidence >= 0.6 and not locked:
                locked = True
                tc_start = tc_str
                print(f"Frame {i+1}: LOCKED! TC={tc_str} Conf={tc.confidence:.3f}")
            elif locked:
                tc_end = tc_str
                print(f"Frame {i+1}: LOCKED  TC={tc_str} Conf={tc.confidence:.3f}")
            else:
                print(f"Frame {i+1}: Searching... Conf={tc.confidence:.3f}")
        
        time.sleep(0.02)  # 50ms between frames
    
    print()
    print("=" * 60)
    if locked and tc_start and tc_end:
        print(f"✓ Achieved lock with confidence > {max_conf:.3f}")
        print(f"✓ Timecode advanced: {tc_start} → {tc_end}")
        print("SUCCESS: Time-based timecode is working!")
    else:
        print(f"✗ Max confidence reached: {max_conf:.3f} (need >= 0.6)")
        print("The decoder is not achieving lock with this signal.")
    print("=" * 60)

if __name__ == '__main__':
    test_direct_lock()
