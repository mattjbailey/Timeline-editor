#!/usr/bin/env python3
"""
Show detailed fixture profile information
"""

import sys
import os
import json

# Setup path
sys.path.insert(0, os.path.join(os.path.dirname(__file__), 'lighting_designer'))

print("="*70)
print("DETAILED FIXTURE PROFILE ANALYSIS")
print("="*70)

project_file = "ClubMateo.lighting"

with open(project_file, 'r') as f:
    project_data = json.load(f)

fixtures = project_data.get('fixtures', [])
profiles = project_data.get('profiles', {})

print(f"\nAnalyzing all {len(fixtures)} fixtures:")
print(f"Profiles available: {len(profiles)}\n")

for i, fixture in enumerate(fixtures, 1):
    print(f"\n{i}. {fixture.get('label', 'Unnamed')}")
    print(f"   Mode: {fixture.get('mode_name', 'Unknown')}")
    
    # Try embedded profile first, then look up by profile_id
    profile = fixture.get('profile', {})
    if not profile or not profile.get('modes'):
        profile_id = fixture.get('profile_id', '')
        if profile_id and profile_id in profiles:
            profile = profiles[profile_id]
    
    print(f"   Profile: {profile.get('name', 'N/A')} (Manufacturer: {profile.get('manufacturer', 'N/A')})")
    
    # Find the current mode
    if 'modes' in profile:
        modes = profile['modes']
        mode_name = fixture.get('mode_name', '')
        
        # Find matching mode
        current_mode = None
        for mode in modes:
            if mode.get('name', '') == mode_name:
                current_mode = mode
                break
        
        if current_mode:
            channels = current_mode.get('channels', [])
            print(f"   Channels ({len(channels)} total):")
            
            # Show all channel types with details
            for idx, ch in enumerate(channels):
                ch_name = ch.get('name', f'Ch{idx+1}')
                ch_type = ch.get('type', 'Unknown')
                print(f"     {idx+1:2}. {ch_name:15} ({ch_type.lower()})")
            
            # Show summary
            chan_types = {}
            for ch in channels:
                ch_type = ch.get('type', 'Unknown').lower()
                chan_types[ch_type] = chan_types.get(ch_type, 0) + 1
            
            print(f"   Summary:")
            for ch_type, count in sorted(chan_types.items()):
                if count > 1:
                    print(f"     - {ch_type}: {count}x")
                else:
                    print(f"     - {ch_type}")
            
            # Check for dimmer vs RGB
            has_dimmer = 'dimmer' in chan_types or 'intensity' in chan_types or 'master' in chan_types
            has_rgb = 'red' in chan_types and 'green' in chan_types and 'blue' in chan_types
            
            if has_dimmer and has_rgb:
                print(f"   ✓ DIMMER + RGB fixture (dimmer controls brightness)")
            elif has_dimmer:
                print(f"   ✓ DIMMER fixture (dimmer controls brightness)")
            elif has_rgb:
                print(f"   ⚠️  RGB-ONLY fixture (RGB values control brightness)")
            else:
                print(f"   ❌ NO BRIGHTNESS CONTROL (no dimmer or RGB channels)")
            
            # Check for pan/tilt
            has_pan = 'pan' in chan_types
            has_tilt = 'tilt' in chan_types
            
            if has_pan and has_tilt:
                print(f"   ✓ CAN MOVE (has pan and tilt)")
            else:
                if not has_pan:
                    print(f"   ✗ No PAN channel (cannot move horizontally)")
                if not has_tilt:
                    print(f"   ✗ No TILT channel (cannot move vertically)")
        else:
            print(f"   ❌ Mode '{mode_name}' not found in profile!")

