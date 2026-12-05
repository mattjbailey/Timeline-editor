#!/usr/bin/env python3
"""
Load ClubMateo project and check fixtures for pan/tilt
"""

import sys
import os
import json

# Setup path
sys.path.insert(0, os.path.join(os.path.dirname(__file__), 'lighting_designer'))

print("="*70)
print("PROJECT FIXTURE ANALYSIS")
print("="*70)

# Load project file directly
project_file = "ClubMateo.lighting"

if not os.path.exists(project_file):
    print(f"\n✗ Project file not found: {project_file}")
    print("Looking for project files...")
    for f in os.listdir():
        if f.endswith('.lighting'):
            print(f"  Found: {f}")
    sys.exit(1)

print(f"\nLoading project: {project_file}")

try:
    with open(project_file, 'r') as f:
        project_data = json.load(f)
        
    print(f"✓ Project loaded successfully")
    
    # Check fixtures
    if 'fixtures' in project_data:
        fixtures = project_data['fixtures']
        print(f"\nProject contains {len(fixtures)} fixtures:")
        print("-"*70)
        
        for i, fixture in enumerate(fixtures[:10], 1):  # Show first 10
            print(f"\n{i}. {fixture.get('label', 'Unnamed')} ({fixture.get('profile', {}).get('name', 'Unknown')})")
            print(f"   Profile: {fixture.get('profile', {}).get('name', 'N/A')}")
            print(f"   Mode: {fixture.get('mode_name', 'N/A')}")
            
            # Check profile for modes
            profile = fixture.get('profile', {})
            if 'modes' in profile:
                print(f"   Available modes:")
                for mode in profile['modes'][:3]:  # Show first 3 modes
                    print(f"     - {mode.get('name', 'Unknown')}:")
                    channels = mode.get('channels', [])
                    chan_types = [ch.get('type', 'Unknown').lower() for ch in channels]
                    has_pan = 'pan' in chan_types
                    has_tilt = 'tilt' in chan_types
                    pan_tilt_str = f"PAN={has_pan}, TILT={has_tilt}"
                    print(f"       {len(channels)} channels: {pan_tilt_str}")
                    if has_pan or has_tilt:
                        print(f"       ✓ This fixture can move!")
                        
    # Count fixtures with pan/tilt capability
    print("\n" + "="*70)
    print("PAN/TILT ANALYSIS")
    print("-"*70)
    
    movers_count = 0
    static_count = 0
    
    for fixture in fixtures:
        profile = fixture.get('profile', {})
        mode_name = fixture.get('mode_name', '')
        
        # Find the mode
        has_pan_tilt = False
        if 'modes' in profile:
            for mode in profile['modes']:
                if mode.get('name', '') == mode_name:
                    channels = mode.get('channels', [])
                    chan_types = [ch.get('type', 'Unknown').lower() for ch in channels]
                    has_pan = 'pan' in chan_types
                    has_tilt = 'tilt' in chan_types
                    has_pan_tilt = has_pan and has_tilt
                    break
        
        if has_pan_tilt:
            movers_count += 1
        else:
            static_count += 1
    
    print(f"Fixtures with pan/tilt (movers): {movers_count}")
    print(f"Fixtures without pan/tilt (static): {static_count}")
    print(f"Total fixtures: {len(fixtures)}")
    
    if movers_count == 0:
        print("\n✗ WARNING: NO MOVING HEAD FIXTURES DETECTED!")
        print("This explains why movement patterns don't work!")
        print("\nThe project needs fixtures with pan/tilt channels.")
    else:
        print(f"\n✓ Found {movers_count} moving head fixtures")
        print("Movement patterns should work with these fixtures")
        
except Exception as e:
    print(f"✗ Error loading project: {e}")
    import traceback
    traceback.print_exc()

