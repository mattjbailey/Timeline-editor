#!/usr/bin/env python3
"""Test script to load timeline and play it back"""

import sys
import os
import time
import tkinter as tk
from timeline.gui import TimelineEditorGUI

# Create root window
root = tk.Tk()
root.withdraw()  # Hide the window

# Create GUI instance
gui = TimelineEditorGUI(root)

# Attempt to load the test timeline
timeline_file = 'test_simple.timeline'
if os.path.exists(timeline_file):
    print(f"Loading {timeline_file}...")
    try:
        gui._load_timeline_path(timeline_file)
        print(f"Loaded timeline with {len(gui.timeline_data)} Art-Net events")
        
        # Print some info about Art-Net events
        artnet_events = [e for e in gui.timeline_data if e.get('opcode') == 80]
        print(f"Art-Net events: {len(artnet_events)}")
        if artnet_events:
            print(f"First Art-Net event: t={artnet_events[0].get('t', 0)}, universe={artnet_events[0].get('universe')}")
            print(f"Last Art-Net event: t={artnet_events[-1].get('t', 0)}, universe={artnet_events[-1].get('universe')}")
        
        # Start playback
        print("Starting playback for 5 seconds...")
        gui._play()
        time.sleep(5)
        
        # Stop playback
        print("Stopping playback...")
        gui._stop_audio()
        gui.is_playing = False
        
        print("Done!")
        
    except Exception as e:
        print(f"Error: {e}")
        import traceback
        traceback.print_exc()
else:
    print(f"Timeline file not found: {timeline_file}")

# Cleanup
root.destroy()
