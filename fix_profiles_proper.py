#!/usr/bin/env python3
"""
Properly examine the profiles section structure
"""

import json
import sys
import os

with open('ClubMateo.lighting', 'r') as f:
    project_data = json.load(f)

profiles_section = project_data.get('profiles', {})
print(f"=== PROFILES SECTION ===")
print(f"Type: {type(profiles_section)}")

if isinstance(profiles_section, dict):
    print(f"Dictionary with {len(profiles_section)} keys:")
    for key, value in profiles_section.items():
        print(f"  {key}: {type(value)} = {value}")
        
        # If it's a JSON string, try to parse it
        if isinstance(value, str):
            try:
                parsed = json.loads(value)
                print(f"    -> Parsed: {parsed.get('name', 'N/A')} ({len(parsed.get('modes', []))} modes)")
            except:
                print(f"    -> Not JSON")

# Try to create a proper profile map and fix fixtures
print(f"\n=== CREATING PROFILE MAP ===")

profile_map = {}
if isinstance(profiles_section, dict):
    for profile_id, profile_data in profiles_section.items():
        if isinstance(profile_data, str):
            try:
                parsed_profile = json.loads(profile_data)
                profile_map[profile_id] = parsed_profile
                print(f"✓ Loaded {profile_id}: {parsed_profile.get('name', 'N/A')}")
            except:
                print(f"❌ Failed to parse {profile_id}")

print(f"\nProfile map has {len(profile_map)} entries")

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
    
    # Show sample channel layout
    if fixtures and fixtures[0].get('profile'):
        sample_fixture = fixtures[0]
        profile = sample_fixture['profile']
        mode_name = sample_fixture.get('mode_name', '')
        
        # Find the mode
        for mode in profile.get('modes', []):
            if mode.get('name') == mode_name:
                channels = mode.get('channels', [])
                print(f"\nSample channel layout ({sample_fixture.get('label')}, {mode_name}):")
                for i, ch in enumerate(channels[:8]):
                    print(f"  {i+1:2}. {ch.get('name', 'N/A'):15} ({ch.get('type', 'unknown')})")
                if len(channels) > 8:
                    print(f"  ... and {len(channels)-8} more")
                break
else:
    print("❌ No fixtures were fixed - lighting effects won't work properly")