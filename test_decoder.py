#!/usr/bin/env python
"""Test the LTC decoder."""
import sys
import traceback

try:
    from timeline.ltc_decoder import Decoder
    print("Import OK")
    
    dec = Decoder(sample_rate=48000, fps=30.0)
    print("Decoder created:", dec._decoder is not None)
    print("DLL loaded:", dec._dll is not None)
    print("APV:", dec._apv)
    
    if dec._decoder:
        import numpy as np
        # Generate test samples
        samples = np.random.randn(4800).astype(np.float32) * 0.1
        result = dec.process(samples)
        print("Process returned:", result)
    
except Exception as e:
    print(f"Error: {e}")
    traceback.print_exc()
    sys.exit(1)
