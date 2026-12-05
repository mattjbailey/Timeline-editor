#!/usr/bin/env python3
"""Debug fixture channel analysis"""
import json

with open('ClubMateo.lighting', 'r') as f:
    d = json.load(f)

# Profiles is a dict keyed by profile_id
profiles = d.get('profiles', {})
print(f"Found {len(profiles)} profiles")

for fixture in d['fixtures']:
    profile_id = fixture.get('profile_id', '')
    mode_name = fixture.get('mode_name', '')
    
    # Find profile
    p = profiles.get(profile_id)
    
    print(f"\nFixture: {fixture.get('label', 'Unknown')}")
    print(f"Profile ID: {profile_id}")
    print(f"Mode: {mode_name}")
    
    if p:
        print(f"Profile: {p.get('name', 'Unknown')}")
        
        # Find the mode
        for m in p.get('modes', []):
            if m['name'] == mode_name:
                print(f"\nChannels ({len(m['channels'])} total):")
                for i, ch in enumerate(m['channels']):
                    ch_type = ch.get('type', 'UNKNOWN')
                    ch_name = ch.get('name', 'UNNAMED')
                    print(f"  {i+1}. Type={ch_type:20} Name={ch_name}")
                break
    else:
        print("Profile not found!")
    print("="*60)
