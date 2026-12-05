#!/usr/bin/env python3
"""
Debug the Movement Positions effect to see exactly what's happening
"""

import json
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

print("=== MOVEMENT POSITIONS DEBUG ===")

# Load project and examine fixture details
with open('ClubMateo.lighting', 'r') as f:
    project_data = json.load(f)

fixtures = project_data.get('fixtures', [])

# Find a moving head fixture (has pan/tilt)
print("Looking for moving head fixtures:")
moving_heads = []
for i, fixture in enumerate(fixtures):
    profile = fixture.get('profile', {})
    modes = profile.get('modes', [])
    mode_name = fixture.get('mode_name', '')
    
    # Find the current mode
    current_mode = None
    for mode in modes:
        if mode.get('name', '') == mode_name:
            current_mode = mode
            break
    
    if current_mode:
        channels = current_mode.get('channels', [])
        has_pan = any(ch.get('type', '').lower() == 'pan' for ch in channels)
        has_tilt = any(ch.get('type', '').lower() == 'tilt' for ch in channels)
        
        if has_pan and has_tilt:
            moving_heads.append(fixture)
            print(f"  {fixture.get('label', 'N/A')} - {len(channels)} channels")
            
            # Show channel layout for first moving head
            if len(moving_heads) == 1:
                print(f"\n    Channel layout for {fixture.get('label', 'N/A')}:")
                for idx, ch in enumerate(channels[:10]):  # Show first 10 channels
                    ch_name = ch.get('name', f'Ch{idx+1}')
                    ch_type = ch.get('type', 'Unknown')
                    print(f"      {idx+1:2}. {ch_name:15} ({ch_type.lower()})")
                if len(channels) > 10:
                    print(f"      ... and {len(channels)-10} more channels")

if not moving_heads:
    print("  No moving head fixtures found!")
else:
    print(f"\nFound {len(moving_heads)} moving head fixtures")

# Find Movement Positions preset
presets = project_data.get('presets', [])
movement_preset = None
for preset in presets:
    if preset.get('name', '').lower() == 'movement posistions':
        movement_preset = preset
        break

if movement_preset:
    print(f"\nMovement Positions preset details:")
    print(f"  Name: {movement_preset.get('name')}")
    print(f"  Effect Type: {movement_preset.get('effect_type')}")
    print(f"  Color: {movement_preset.get('color')}")
    print(f"  Intensity: {movement_preset.get('intensity')}")
    print(f"  Target Groups: {movement_preset.get('target_groups')}")
    print(f"  Position Cycle Enabled: {movement_preset.get('position_cycle_enabled')}")
    print(f"  Position Cycle Presets: {movement_preset.get('position_cycle_presets')}")
else:
    print("\n❌ Movement Positions preset not found!")
    print("Available presets:")
    for preset in presets[:10]:
        print(f"  - {preset.get('name', 'N/A')}")

# Check position presets
position_presets = project_data.get('position_presets', [])
print(f"\nPosition presets ({len(position_presets)} total):")
for i, pos_preset in enumerate(position_presets[:3]):
    print(f"  {i+1}. {pos_preset.get('name', 'N/A')} (ID: {pos_preset.get('id', 'N/A')[:8]}...)")
    
    # Show fixture positions for first preset
    if i == 0:
        fixture_positions = pos_preset.get('fixture_positions', {})
        print(f"     Fixture positions ({len(fixture_positions)} fixtures):")
        for fid, pos in list(fixture_positions.items())[:3]:
            print(f"       {fid[:8]}... = Pan:{pos.get('pan', 'N/A')} Tilt:{pos.get('tilt', 'N/A')}")
        if len(fixture_positions) > 3:
            print(f"       ... and {len(fixture_positions)-3} more")

print("\n=== DEBUGGING RECOMMENDATIONS ===")
print("1. Enable logging in the app and trigger Movement Positions from button vs fader")
print("2. Check if the static effect is actually being applied (look for apply_static calls)")
print("3. Verify that fader level is set correctly before start_effect is called")
print("4. Check if position cycling thread overwrites the lighting")