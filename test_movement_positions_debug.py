#!/usr/bin/env python3
"""
Test movement positions effect execution with detailed logging
"""

import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from lighting_designer.gui import LightingDesignerGUI
import tkinter as tk
import json

# Mock test that creates the GUI and triggers the effect
class MovementPositionsTest:
    def __init__(self):
        self.root = tk.Tk()
        self.root.withdraw()  # Hide main window
        
    def test_movement_positions(self):
        # Create GUI instance
        gui = LightingDesignerGUI(self.root)
        
        # Load the project
        try:
            gui.load_project('ClubMateo.lighting')
            print("✓ Project loaded successfully")
        except Exception as e:
            print(f"❌ Failed to load project: {e}")
            return
        
        # Find Movement Positions preset
        movement_preset = None
        for preset in gui.presets:
            if preset.name.lower() == 'movement posistions':
                movement_preset = preset
                break
        
        if not movement_preset:
            print("❌ Movement Positions preset not found")
            return
        
        print(f"✓ Found Movement Positions preset")
        print(f"  Target Groups: {movement_preset.target_groups}")
        print(f"  Effect Type: {movement_preset.effect_type}")
        print(f"  Color: {movement_preset.color}")
        print(f"  Intensity: {movement_preset.intensity}")
        print(f"  Position Cycle: {movement_preset.position_cycle_enabled}")
        
        # Test fixture resolution
        if gui.effect_engine:
            print("\n=== Testing fixture resolution ===")
            
            # Create effect parameters
            from lighting_designer.effect_engine import EffectParameters
            effect_params = EffectParameters(
                effect_type=movement_preset.effect_type,
                target_groups=movement_preset.target_groups,
                target_fixtures=[],
                color=movement_preset.color,
                intensity=movement_preset.intensity,
                position_cycle_enabled=movement_preset.position_cycle_enabled,
                position_cycle_presets=movement_preset.position_cycle_presets,
                position_cycle_speed=128
            )
            
            # Test get_target_fixtures
            fixtures = gui.effect_engine.get_target_fixtures(effect_params)
            print(f"Resolved {len(fixtures)} fixtures:")
            for i, fixture in enumerate(fixtures[:5]):
                profile_name = 'NONE'
                if hasattr(fixture, 'profile') and fixture.profile:
                    profile_name = getattr(fixture.profile, 'name', 'NO_NAME')
                print(f"  {i+1}. {getattr(fixture, 'label', 'unnamed')} - Profile: {profile_name}")
            if len(fixtures) > 5:
                print(f"  ... and {len(fixtures)-5} more")
            
            if len(fixtures) == 0:
                print("❌ NO FIXTURES RESOLVED! This is the problem.")
                
                # Debug group matching
                print("\n=== Debugging group matching ===")
                print(f"Looking for groups matching: {movement_preset.target_groups}")
                
                for group in gui.groups:
                    print(f"  Available group: '{group.name}' ({len(getattr(group, 'fixture_ids', []))} fixtures)")
                
                # Test the 'all' matching logic
                target_groups_lower = [g.lower() for g in movement_preset.target_groups]
                print(f"Target groups (lowercase): {target_groups_lower}")
                if 'all' in target_groups_lower:
                    print("✓ 'all' found in target groups - should select all fixtures")
                    all_fixtures = list(gui.project.fixtures) if hasattr(gui, 'project') else []
                    print(f"All project fixtures: {len(all_fixtures)}")
                else:
                    print("❌ 'all' not found in target groups")
                    
                return
            
            # Test button execution
            print("\n=== Testing button execution (reference) ===")
            gui.effect_engine._fader_level = 1.0  # Full intensity
            gui.effect_engine.start_effect(effect_params)
            print("✓ Button execution completed")
            
            # Test fader execution with different levels
            print("\n=== Testing fader execution ===")
            for fader_level in [0.1, 0.5, 1.0]:
                print(f"\nTesting fader level: {fader_level}")
                gui.effect_engine._fader_level = fader_level
                gui.effect_engine.start_effect(effect_params)
                print(f"✓ Fader execution at {fader_level} completed")
        
        # Check groups
        print(f"\n=== Available groups ===")
        for group in gui.groups[:10]:
            name = getattr(group, 'name', 'unnamed')
            fixture_count = len(getattr(group, 'fixture_ids', []))
            print(f"  {name}: {fixture_count} fixtures")
        
        self.root.destroy()

if __name__ == '__main__':
    test = MovementPositionsTest()
    test.test_movement_positions()