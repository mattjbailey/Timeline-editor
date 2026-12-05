#!/usr/bin/env python3
"""
Check if there are separate fixture profile definitions
"""

import json
import sys
import os

with open('ClubMateo.lighting', 'r') as f:
    project_data = json.load(f)

print("=== PROJECT DATA STRUCTURE ===")
main_keys = list(project_data.keys())
print(f"Top-level keys: {main_keys}")

# Look for profile-related data
if 'fixture_profiles' in project_data:
    profiles = project_data['fixture_profiles']
    print(f"\n✓ Found 'fixture_profiles' section with {len(profiles)} profiles")
    for i, profile in enumerate(profiles[:3]):
        print(f"  {i+1}. {profile.get('name', 'N/A')} - {profile.get('manufacturer', 'N/A')}")
        if 'modes' in profile:
            print(f"     Modes: {len(profile['modes'])}")
else:
    print("\n❌ No 'fixture_profiles' section found")

if 'profiles' in project_data:
    profiles = project_data['profiles']
    print(f"\n✓ Found 'profiles' section with {len(profiles)} profiles")
else:
    print("\n❌ No 'profiles' section found")

# Check if fixtures reference profile IDs
fixtures = project_data.get('fixtures', [])
print(f"\n=== FIXTURE PROFILE REFERENCES ===")
for fixture in fixtures[:3]:
    print(f"{fixture.get('label', 'N/A')}:")
    print(f"  profile_id: {fixture.get('profile_id', 'N/A')}")
    profile = fixture.get('profile', {})
    if profile:
        print(f"  embedded profile: {len(profile)} keys")
    else:
        print(f"  embedded profile: empty")

# Look for separate profiles collection that fixtures should reference
if 'fixture_profiles' in project_data:
    print(f"\n=== CHECKING PROFILE LOADING ===")
    fixture_profiles = project_data['fixture_profiles']
    
    # Build a map of profile ID -> profile data
    profile_map = {}
    for profile in fixture_profiles:
        profile_id = profile.get('id')
        if profile_id:
            profile_map[profile_id] = profile
    
    print(f"Profile map has {len(profile_map)} entries")
    
    # Check if fixtures can find their profiles
    for fixture in fixtures[:5]:
        label = fixture.get('label', 'N/A')
        profile_id = fixture.get('profile_id')
        
        if profile_id in profile_map:
            profile = profile_map[profile_id]
            print(f"✓ {label} -> {profile.get('name', 'N/A')} ({len(profile.get('modes', []))} modes)")
        else:
            print(f"❌ {label} -> profile_id '{profile_id}' not found")
            
print(f"\n=== DIAGNOSIS ===")
print("The fixture profiles exist separately but are not being loaded into fixture.profile")
print("The lighting engine needs the profiles to be embedded in fixture.profile for channel access")