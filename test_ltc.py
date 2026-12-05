#!/usr/bin/env python3
"""Test the LTC decoder directly."""
import sys
import os

# Add the program directory to path
sys.path.insert(0, r'C:\program')

# Import the decoder
try:
    from timeline import ltc_decoder
    print("Imported ltc_decoder OK")
except Exception as e:
    print(f"Import failed: {e}")
    import traceback
    traceback.print_exc()
    sys.exit(1)

# Create decoder
try:
    d = ltc_decoder.Decoder(sample_rate=44100, fps=30)
    print(f"Decoder created: {d}")
    print(f"  _dll: {d._dll}")
    print(f"  _decoder: {d._decoder}")
    print(f"  _apv: {d._apv}")
    print(f"  sample_rate: {d.sample_rate}")
    print(f"  fps: {d.fps}")
except Exception as e:
    print(f"Decoder creation failed: {e}")
    import traceback
    traceback.print_exc()
    sys.exit(1)

# Test with some audio data
import numpy as np

# Generate a simple test signal (not real LTC, just to test the API)
test_sig = np.random.randn(4096).astype(np.float32) * 0.1
print(f"\nTest signal: shape={test_sig.shape}, dtype={test_sig.dtype}")

try:
    result = d.process(test_sig)
    print(f"Process result: {result}")
    if result:
        print(f"  TC: {result.hh:02}:{result.mm:02}:{result.ss:02}:{result.ff:02}")
        print(f"  Confidence: {result.confidence}")
except Exception as e:
    print(f"Process failed: {e}")
    import traceback
    traceback.print_exc()

# Check app_output.txt for debug messages
print("\n--- Last 20 lines of app_output.txt ---")
try:
    with open('app_output.txt', 'r') as f:
        lines = f.readlines()
        for line in lines[-20:]:
            print(line.rstrip())
except Exception as e:
    print(f"Could not read app_output.txt: {e}")
