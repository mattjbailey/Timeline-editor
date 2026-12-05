#!/usr/bin/env python3
"""Test position preset button click behavior."""

import sys
import os

# Add parent directory to path so we can import lighting_designer
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from PyQt6.QtWidgets import QApplication
from PyQt6.QtCore import QTimer

def main():
    app = QApplication(sys.argv)
    
    # Import after QApplication is created
    from gui import LightingDesignerWindow
    
    win = LightingDesignerWindow()
    win.show()
    
    # Schedule test actions after window is shown
    def run_test():
        print("\n=== RUNNING POSITION PRESET TEST ===")
        
        # Navigate to Positions tab
        positions_tab_idx = None
        for i in range(win.tabs.count()):
            if win.tabs.tabText(i) == "POSITIONS":
                positions_tab_idx = i
                break
        
        if positions_tab_idx is not None:
            print(f"[Test] Found POSITIONS tab at index {positions_tab_idx}")
            win.tabs.setCurrentIndex(positions_tab_idx)
        else:
            print("[Test] ERROR: POSITIONS tab not found!")
            return
        
        # Check what presets are available
        print(f"[Test] Position presets count: {len(win.project.position_presets)}")
        for preset in win.project.position_presets:
            print(f"  - {preset.name} (id={preset.id[:8]}...)")
        
        print(f"[Test] Position preset buttons: {list(win.position_preset_buttons.keys())}")
        print(f"[Test] Position fixture sliders: {list(win.position_fixture_sliders.keys())}")
        
        # If we have presets, click the first one
        if win.project.position_presets:
            preset = win.project.position_presets[0]
            print(f"\n[Test] Clicking on preset: {preset.name}")
            
            if preset.id in win.position_preset_buttons:
                btn = win.position_preset_buttons[preset.id]
                print(f"[Test] Button found: {btn.text()}")
                print(f"[Test] Button style before click (first 100 chars): {btn.styleSheet()[:100]}...")
                
                # Simulate click
                btn.click()
                
                # Check button style after
                has_orange_bg = "#c97a50" in btn.styleSheet()
                print(f"[Test] Button style after click - has selected bg color (#c97a50): {has_orange_bg}")
                print(f"[Test] Button 'selected' property: {btn.property('selected')}")
                
                # Check slider values
                print(f"\n[Test] Checking slider values after preset load:")
                for fixture_id, sliders in win.position_fixture_sliders.items():
                    if 'pan' in sliders:
                        print(f"  [Test] {fixture_id}: pan={sliders['pan'].value()}")
                    if 'tilt' in sliders:
                        print(f"  [Test] {fixture_id}: tilt={sliders['tilt'].value()}")
            else:
                print(f"[Test] ERROR: Button not found for preset {preset.id}")
        
        # If we have more presets, click a second one
        if len(win.project.position_presets) > 1:
            preset = win.project.position_presets[1]
            print(f"\n[Test] Clicking on second preset: {preset.name}")
            
            if preset.id in win.position_preset_buttons:
                btn = win.position_preset_buttons[preset.id]
                btn.click()
                
                # Check that first button is no longer selected
                first_preset = win.project.position_presets[0]
                first_btn = win.position_preset_buttons[first_preset.id]
                print(f"[Test] First button 'selected' property: {first_btn.property('selected')}")
                print(f"[Test] Second button 'selected' property: {btn.property('selected')}")
                
                # Check styles - look for orange background
                first_has_orange = "#c97a50" in first_btn.styleSheet() and "background-color: #c97a50" in first_btn.styleSheet()
                second_has_orange = "#c97a50" in btn.styleSheet() and "background-color: #c97a50" in btn.styleSheet()
                print(f"[Test] First button has orange background: {first_has_orange}")
                print(f"[Test] Second button has orange background: {second_has_orange}")
        
        print("\n=== TEST COMPLETE - Close window to exit ===")
    
    # Run test after 1 second
    QTimer.singleShot(1000, run_test)
    
    return app.exec()


if __name__ == "__main__":
    sys.exit(main())
