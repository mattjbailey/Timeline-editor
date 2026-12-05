#!/usr/bin/env python3
"""
Fix fixture profiles by copying existing profile dictionaries into fixtures
"""

import json
import sys
import os

with open('ClubMateo.lighting', 'r') as f:
    project_data = json.load(f)

profiles_section = project_data.get('profiles', {})
print(f"=== FIXING FIXTURE PROFILES ===")
print(f"Found {len(profiles_section)} profile definitions")

# The profiles are already dictionaries, not strings!
profile_map = profiles_section

# Show what profiles are available
for profile_id, profile in profile_map.items():
    name = profile.get('name', 'N/A')
    modes = profile.get('modes', [])
    print(f"✓ {profile_id}: {name} ({len(modes)} modes)")

# Now fix the fixtures
fixtures = project_data.get('fixtures', [])
print(f"\n=== FIXING {len(fixtures)} FIXTURES ===")

fixed_count = 0
for fixture in fixtures:
    label = fixture.get('label', 'N/A')
    profile_id = fixture.get('profile_id')
    
    if profile_id and profile_id in profile_map:
        # Copy the profile data into the fixture
        fixture['profile'] = profile_map[profile_id].copy()
        profile_name = profile_map[profile_id].get('name', 'N/A')
        modes = profile_map[profile_id].get('modes', [])
        print(f"✓ {label} -> {profile_name} ({len(modes)} modes)")
        fixed_count += 1
    else:
        print(f"❌ {label} -> profile '{profile_id}' not found")

print(f"\n=== RESULTS ===")
print(f"Fixed {fixed_count} out of {len(fixtures)} fixtures")

if fixed_count > 0:
    # Save the fixed project
    with open('ClubMateo.lighting', 'w') as f:
        json.dump(project_data, f, indent=2)
    print("✓ Saved fixed project")
    
    print("\n=== SAMPLE CHANNEL LAYOUTS ===")
    
    # Show sample channel layouts for different fixture types
    fixture_samples = {}
    for fixture in fixtures[:6]:
        profile_id = fixture.get('profile_id', '')
        if profile_id not in fixture_samples and fixture.get('profile'):
            fixture_samples[profile_id] = fixture
    
    for profile_id, sample_fixture in fixture_samples.items():
        profile = sample_fixture['profile']
        mode_name = sample_fixture.get('mode_name', '')
        
        # Find the mode
        for mode in profile.get('modes', []):
            if mode.get('name') == mode_name:
                channels = mode.get('channels', [])
                print(f"\n{sample_fixture.get('label')} ({profile.get('name')}, {mode_name}):")
                
                # Identify key channels
                dimmer_chs = []
                rgb_chs = []
                pan_tilt_chs = []
                
                for i, ch in enumerate(channels):
                    ch_type = ch.get('type', '').lower()
                    ch_name = ch.get('name', f'Ch{i+1}')
                    
                    if ch_type in ['dimmer', 'intensity', 'master']:
                        dimmer_chs.append(f"{i+1}({ch_name})")
                    elif ch_type in ['red', 'green', 'blue']:
                        rgb_chs.append(f"{i+1}({ch_type.upper()})")
                    elif ch_type in ['pan', 'tilt']:
                        pan_tilt_chs.append(f"{i+1}({ch_type.upper()})")
                        
                print(f"  Dimmer: {' '.join(dimmer_chs) if dimmer_chs else 'NONE'}")
                print(f"  RGB: {' '.join(rgb_chs) if rgb_chs else 'NONE'}")  
                print(f"  Pan/Tilt: {' '.join(pan_tilt_chs) if pan_tilt_chs else 'NONE'}")
                break
    
    print(f"\n🎉 FIXTURE PROFILES FIXED!")
    print("The lighting engine can now properly control:")
    print("- Dimmer channels for brightness")
    print("- RGB channels for color")  
    print("- Pan/Tilt channels for movement")
    print("\nMovement Positions should now work from faders!")
    
else:
    print("❌ No fixtures were fixed - lighting effects won't work properly")