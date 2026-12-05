#!/usr/bin/env python3
"""
Debug fader vs button behavior
"""

import sys
import os
import json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

print("=== FADER vs BUTTON DEBUG ===")

# Check if there are presets with "lava" effect
project_file = "ClubMateo.lighting"
with open(project_file, 'r') as f:
    project_data = json.load(f)

presets = project_data.get('presets', [])

print(f"\nSearching through {len(presets)} presets for 'lava':")

lava_presets = []
for i, preset in enumerate(presets):
    name = preset.get('name', '').lower()
    effect_type = preset.get('effect_type', '').lower()
    if 'lava' in name or 'lava' in effect_type:
        lava_presets.append(preset)
        print(f"\nFound LAVA preset:")
        print(f"  Name: {preset.get('name', 'N/A')}")
        print(f"  Effect Type: {preset.get('effect_type', 'N/A')}")
        print(f"  Color: {preset.get('color', 'N/A')}")
        print(f"  Intensity: {preset.get('intensity', 'N/A')}")
        print(f"  Speed BPM: {preset.get('speed_bpm', 'N/A')}")
        print(f"  Target Groups: {preset.get('target_groups', 'N/A')}")
        print(f"  Movement Pattern: {preset.get('movement_pattern', 'N/A')}")

if not lava_presets:
    print("❌ No 'lava' presets found!")
    print("\nShowing first 10 presets instead:")
    for i, preset in enumerate(presets[:10]):
        print(f"{i+1}. {preset.get('name', 'Unnamed')} - {preset.get('effect_type', 'Unknown')}")

print(f"\n=== FADER THRESHOLD ANALYSIS ===")

# Look at the current fader implementation to see what thresholds are used
gui_file = "lighting_designer/gui.py"
print(f"Checking fader thresholds in {gui_file}...")

try:
    with open(gui_file, 'r') as f:
        content = f.read()
    
    # Find fader threshold values
    threshold_lines = []
    for line_num, line in enumerate(content.splitlines(), 1):
        if 'threshold' in line.lower() and ('value' in line or 'fader' in line):
            threshold_lines.append(f"Line {line_num}: {line.strip()}")
    
    if threshold_lines:
        print("Found threshold settings:")
        for line in threshold_lines[:10]:  # Show first 10
            print(f"  {line}")
    else:
        print("❌ No threshold lines found")
        
except Exception as e:
    print(f"❌ Error reading {gui_file}: {e}")

print(f"\n=== EFFECT ENGINE FADER LEVEL CHECK ===")

# Check if _fader_level is properly initialized
engine_file = "lighting_designer/effect_engine.py"
try:
    with open(engine_file, 'r') as f:
        content = f.read()
    
    if '_fader_level = 1.0' in content:
        print("✅ _fader_level initialization found")
    else:
        print("❌ _fader_level initialization missing")
    
    if 'self._fader_level' in content:
        fader_level_count = content.count('self._fader_level')
        print(f"✅ _fader_level referenced {fader_level_count} times")
    else:
        print("❌ No _fader_level references found")
        
except Exception as e:
    print(f"❌ Error reading {engine_file}: {e}")

print("\n=== DEBUGGING RECOMMENDATIONS ===")
print("1. Check if 'lava' effect is using chase/strobe/pulse (dynamic effects)")
print("2. Verify fader threshold values (should be 5% for execute, 2% for intensity)")
print("3. Test with logging enabled to see actual DMX values")
print("4. Check if _fader_level is being set correctly when fader moves")
print("5. Verify that stop_effect() properly blackouts when faders go to 0")