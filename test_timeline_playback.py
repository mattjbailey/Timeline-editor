#!/usr/bin/env python3
"""Test Timeline playback to verify effect execution path and DMX output."""

import sys
import os
import time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from timeline.gui import TimelineEditorGUI, debug_log
import tkinter as tk

def test_timeline_playback():
    """Load timeline and test playback."""
    root = tk.Tk()
    root.withdraw()  # Hide window
    
    # Create GUI
    app = TimelineEditorGUI(root)
    debug_log(f"[TEST] Timeline GUI created")
    
    # Load timeline file
    timeline_file = "c:\\app\\testa.timeline"
    if app._load_timeline_path(timeline_file, show_error=False, remember=False):
        debug_log(f"[TEST] Timeline loaded: {timeline_file}")
        debug_log(f"[TEST] Lighting effects count: {len(getattr(app, 'lighting_effects', []))}")
        debug_log(f"[TEST] Effect executor available: {hasattr(app, 'effect_executor') and bool(app.effect_executor)}")
        
        # Get effect time
        effects = getattr(app, 'lighting_effects', [])
        if effects:
            effect_start = effects[0].get('t', 0)
            effect_end = effect_start + effects[0].get('duration', 5)
            debug_log(f"[TEST] Effect time: {effect_start} to {effect_end}")
        else:
            debug_log(f"[TEST] No effects found!")
            root.destroy()
            return
        
        # Start playback
        app.is_playing = True
        app.playhead_pos = effect_start - 0.1
        debug_log(f"[TEST] Playback started at position {app.playhead_pos}")
        
        # Run playback loop for a few frames to see which path is taken
        for i in range(12):
            app.playhead_pos += 0.1
            
            # Call the update function
            app._update_lighting_effects(app.playhead_pos)
            
            debug_log(f"[TEST] Frame {i}: playhead={app.playhead_pos:.1f}")
            time.sleep(0.05)
        
        app.is_playing = False
        debug_log(f"[TEST] Playback stopped")
    else:
        debug_log(f"[TEST] Failed to load timeline")
    
    root.destroy()

if __name__ == "__main__":
    test_timeline_playback()
