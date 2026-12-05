#!/usr/bin/env python
"""
Test SMPTE listener with and without preprocessing to diagnose signal loss.
"""
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import tkinter as tk
import time
from timeline.gui import TimelineEditorGUI

def test_smpte_with_preprocess_toggle():
    """Test SMPTE with preprocessing ON and OFF."""
    root = tk.Tk()
    root.geometry("800x600")
    
    print("[TEST] Creating GUI instance...")
    app = TimelineEditorGUI(root)
    
    # Test 1: WITH preprocessing (default)
    print("\n" + "="*60)
    print("TEST 1: SMPTE with PREPROCESSING enabled (100 Hz HPF)")
    print("="*60)
    
    try:
        app.settings['smpte_preprocess'] = True
        print("[TEST] Starting listener (preprocess=ON)...")
        app._start_smpte_listener(device_index=None)
        print("[TEST] Listener started, recording for 5 seconds...")
        time.sleep(5)
        app._stop_smpte_listener()
        print("[TEST] Listener stopped")
    except Exception as e:
        print(f"[TEST] Error: {e}")
    
    time.sleep(1)
    
    # Test 2: WITHOUT preprocessing
    print("\n" + "="*60)
    print("TEST 2: SMPTE with PREPROCESSING disabled (raw signal)")
    print("="*60)
    
    try:
        app.settings['smpte_preprocess'] = False
        print("[TEST] Starting listener (preprocess=OFF)...")
        app._start_smpte_listener(device_index=None)
        print("[TEST] Listener started, recording for 5 seconds...")
        time.sleep(5)
        app._stop_smpte_listener()
        print("[TEST] Listener stopped")
    except Exception as e:
        print(f"[TEST] Error: {e}")
    
    time.sleep(1)
    
    # Test 3: Try RIGHT channel instead of LEFT
    print("\n" + "="*60)
    print("TEST 3: SMPTE on RIGHT channel (preprocess=OFF)")
    print("="*60)
    
    try:
        app.settings['smpte_preprocess'] = False
        app.settings['smpte_decode_channel'] = 'right'
        print("[TEST] Starting listener (channel=RIGHT, preprocess=OFF)...")
        app._start_smpte_listener(device_index=None)
        print("[TEST] Listener started, recording for 5 seconds...")
        time.sleep(5)
        app._stop_smpte_listener()
        print("[TEST] Listener stopped")
    except Exception as e:
        print(f"[TEST] Error: {e}")
    
    try:
        root.destroy()
    except Exception:
        pass
    
    print("\n[TEST] All tests completed - check app_output.txt for signal levels")
    return True

if __name__ == '__main__':
    try:
        success = test_smpte_with_preprocess_toggle()
        sys.exit(0 if success else 1)
    except Exception as e:
        print(f"[TEST] FATAL: {e}")
        import traceback
        traceback.print_exc()
        sys.exit(1)
