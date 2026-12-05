#!/usr/bin/env python3
"""
Check for position/movement presets in the project
"""

import json

with open('ClubMateo.lighting', 'r') as f:
    data = json.load(f)

presets = data.get('presets', [])

print("=== SEARCHING FOR POSITION/MOVEMENT PRESETS ===")

# Look for presets with position-related names or features
position_presets = []
for p in presets:
    name = p.get('name', '').lower()
    has_position_preset = bool(p.get('position_preset', ''))
    has_position_cycling = p.get('position_cycle_enabled', False)
    
    if ('position' in name or 'movement' in name or 'move' in name or 
        has_position_preset or has_position_cycling):
        position_presets.append(p)

if position_presets:
    print(f"Found {len(position_presets)} position/movement presets:")
    for i, p in enumerate(position_presets):
        print(f"\n{i+1}. {p.get('name', 'N/A')}")
        print(f"   Effect Type: {p.get('effect_type', 'N/A')}")
        print(f"   Intensity: {p.get('intensity', 'N/A')}")
        print(f"   Color: {p.get('color', 'N/A')}")
        print(f"   Position Preset: {p.get('position_preset', 'N/A')}")
        print(f"   Position Cycling: {p.get('position_cycle_enabled', False)}")
        if p.get('position_cycle_presets'):
            print(f"   Cycle Presets: {p.get('position_cycle_presets', [])}")
else:
    print("No position/movement presets found.")
    print("\nAll preset names:")
    for i, p in enumerate(presets):
        print(f"  {i+1}. {p.get('name', 'N/A')} - {p.get('effect_type', 'N/A')}")