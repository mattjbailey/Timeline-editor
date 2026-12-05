#!/usr/bin/env python3
"""
Test MIDI fader mapping to effects
"""

import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from lighting_designer.gui import LightingDesignerGUI
import tkinter as tk

class TestMIDIMapping:
    def __init__(self):
        self.root = tk.Tk()
        self.root.withdraw()
        
    def test_mapping(self):
        gui = LightingDesignerGUI(self.root)
        gui.load_project('ClubMateo.lighting')
        
        # Check MIDI manager
        midi_mgr = gui.get_midi_manager()
        if midi_mgr:
            print("=== MIDI MAPPINGS ===")
            print(f"Mappings: {midi_mgr._mappings}")
            print(f"Preset callbacks: {list(midi_mgr._preset_callbacks.keys())}")
            
            # Check if any fader keys are mapped
            fader_keys = [k for k in midi_mgr._mappings.keys() if 'pb:' in k or 'cc:' in k]
            print(f"Fader mappings: {fader_keys}")
            
            for key in fader_keys:
                presets = midi_mgr._mappings[key]
                print(f"  {key} -> {presets}")
                for preset_id in presets:
                    if preset_id in midi_mgr._preset_callbacks:
                        print(f"    ✓ Has callback for {preset_id}")
                    else:
                        print(f"    ✗ No callback for {preset_id}")
        else:
            print("❌ No MIDI manager")
        
        # Check app settings for fader assignments
        print("\n=== FADER ASSIGNMENTS ===")
        exec_assignments = gui.app_settings.get('fader_execution_assignments', {})
        print(f"Execute assignments: {exec_assignments}")
        
        self.root.destroy()

if __name__ == '__main__':
    test = TestMIDIMapping()
    test.test_mapping()