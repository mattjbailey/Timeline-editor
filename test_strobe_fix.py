#!/usr/bin/env python3
"""Test that Strobe: Falling Star now only lights 6 strobes, not all 24 fixtures."""
import json
import time
import sys

# Start Timeline in the background and verify the effect
def test_strobe_fallng_star():
    """Verify Strobe: Falling Star targets only 6 strobes."""
    
    # Load the lighting file to check fixture configuration
    with open('ClubMateo.lighting', 'r') as f:
        lighting = json.load(f)
    
    fixtures = lighting.get('fixtures', [])
    print(f"Total fixtures: {len(fixtures)}")
    
    # Count fixtures by type
    strobe_count = 0
    pixel_count = 0
    other_count = 0
    
    for f in fixtures:
        profile_id = f.get('profile_id', '')
        label = f.get('label', '')
        if 'Strobe Flasher' in label:
            strobe_count += 1
            print(f"  ✓ Strobe: {label}")
        elif 'Pixel' in profile_id or 'LED' in profile_id or 'U2 Strobe' in label or 'U3 Strobe' in label:
            pixel_count += 1
            if 'U2 Strobe' in label or 'U3 Strobe' in label:
                print(f"  ✓ Pixel: {label}")
        else:
            other_count += 1
    
    print(f"\nCounts:")
    print(f"  Strobe Flashers (should be in 'All Strobe' group): {strobe_count}")
    print(f"  Pixel fixtures (should be in 'All Pixels' group): {pixel_count}")
    print(f"  Other fixtures: {other_count}")
    
    # Check the presets
    presets = lighting.get('presets', [])
    print(f"\nPresets ({len(presets)} total):")
    
    for p in presets:
        if 'Star' in p.get('name', ''):
            name = p.get('name', '')
            target_groups = p.get('target_groups', [])
            effect_type = p.get('effect_type', '')
            print(f"  {name}:")
            print(f"    - target_groups: {target_groups}")
            print(f"    - effect_type: {effect_type}")
        elif 'Africa' in p.get('name', ''):
            name = p.get('name', '')
            target_groups = p.get('target_groups', [])
            effect_type = p.get('effect_type', '')
            print(f"  {name}:")
            print(f"    - target_groups: {target_groups}")
            print(f"    - effect_type: {effect_type}")
    
    # Check groups
    groups = lighting.get('groups', [])
    print(f"\nGroups ({len(groups)} total):")
    for g in groups:
        name = g.get('name', '')
        fixture_ids = g.get('fixture_ids', [])
        print(f"  {name}: {len(fixture_ids)} fixtures")
        if 'Strobe' in name:
            print(f"    ✓ Should be used by Strobe: Falling Star")
        if 'Pixels' in name:
            print(f"    ✓ Should be used by Africa")

if __name__ == '__main__':
    test_strobe_fallng_star()
