#!/usr/bin/env python
"""
Test that SMPTE listener starts/stops without hanging (no pylibltc).
"""
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import tkinter as tk
from timeline.gui import TimelineEditorGUI
import time
import threading

def test_smpte_startup():
    """Test that app starts and SMPTE tab can be opened without freeze."""
    root = tk.Tk()
    root.geometry("800x600")
    
    print("[TEST] Creating GUI instance...", flush=True)
    app = TimelineEditorGUI(root)
    
    print("[TEST] GUI created. Now testing SMPTE tab access...", flush=True)
    
    # Try to access SMPTE tab settings to trigger any lazy initialization
    try:
        device = app.settings.get('smpte_input_device', 'Auto')
        sr = app.settings.get('smpte_sample_rate', 48000)
        print(f"[TEST] SMPTE device={device}, sr={sr}", flush=True)
    except Exception as e:
        print(f"[TEST] Error accessing SMPTE settings: {e}", flush=True)
        return False
    
    # Test that we can start the SMPTE listener without hanging
    print("[TEST] Attempting to start SMPTE listener...", flush=True)
    try:
        # Call _start_smpte_listener directly
        app._start_smpte_listener(device_index=None)
        print("[TEST] SMPTE listener started successfully", flush=True)
    except Exception as e:
        print(f"[TEST] Error starting SMPTE listener: {e}", flush=True)
        import traceback
        traceback.print_exc()
        return False
    
    # Wait a bit for worker thread to initialize
    time.sleep(2)
    
    # Check listener status
    is_running = getattr(app, '_smpte_listener_running', False)
    print(f"[TEST] Listener running: {is_running}", flush=True)
    
    # Try to stop it
    print("[TEST] Stopping SMPTE listener...", flush=True)
    try:
        app._stop_smpte_listener()
        print("[TEST] SMPTE listener stopped successfully", flush=True)
    except Exception as e:
        print(f"[TEST] Error stopping listener: {e}", flush=True)
        return False
    
    time.sleep(1)
    is_running_after_stop = getattr(app, '_smpte_listener_running', False)
    print(f"[TEST] Listener running after stop: {is_running_after_stop}", flush=True)
    
    # Cleanup
    try:
        root.destroy()
    except Exception:
        pass
    
    print("[TEST] Test completed successfully!", flush=True)
    return True

if __name__ == '__main__':
    try:
        success = test_smpte_startup()
        sys.exit(0 if success else 1)
    except Exception as e:
        print(f"[TEST] FATAL: {e}", flush=True)
        import traceback
        traceback.print_exc()
        sys.exit(1)
