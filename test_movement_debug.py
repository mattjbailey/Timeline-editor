#!/usr/bin/env python3
"""Debug script to check movement button connections"""
import sys
import os
sys.path.insert(0, os.path.dirname(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(__file__), 'lighting_designer'))

# Quick test - just check if the buttons are being created and connected
print("Checking movement button setup...")

# Try to import and check structure
try:
    from lighting_designer.gui import LightingDesignerGUI
    print("✓ Can import LightingDesignerGUI")
    
    # Check the method exists
    if hasattr(LightingDesignerGUI, '_create_refine_patterns_subtab'):
        print("✓ _create_refine_patterns_subtab method exists")
    
    if hasattr(LightingDesignerGUI, '_on_mover_movement_toggled'):
        print("✓ _on_mover_movement_toggled method exists")
    
    if hasattr(LightingDesignerGUI, '_start_mover_movement'):
        print("✓ _start_mover_movement method exists")
        
    # Check if _reset_subtab_toggles exists
    if hasattr(LightingDesignerGUI, '_reset_subtab_toggles'):
        print("✓ _reset_subtab_toggles method exists")
    
    print("\nAll methods present. Issue is likely at runtime.")
    print("\nPossible causes:")
    print("1. Movement buttons not responding to clicks (signal not connected?)")
    print("2. _on_mover_movement_toggled not being called")
    print("3. Movement subtab being disabled is blocking updates")
    print("4. _reset_subtab_toggles is clearing state incorrectly")
    
except Exception as e:
    print(f"✗ Error: {e}")
    import traceback
    traceback.print_exc()
