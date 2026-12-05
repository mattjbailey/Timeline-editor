#!/usr/bin/env python3
"""
Fix fixture profiles by copying them into fixtures
"""

import json
import sys
import os

with open('ClubMateo.lighting', 'r') as f:
    project_data = json.load(f)

profiles_section = project_data.get('profiles', [])
print(f"=== AVAILABLE PROFILES ({len(profiles_section)} total) ===")

# Build profile map
profile_map = {}
for profile in profiles_section:
    profile_id = profile.get('id')
    name = profile.get('name', 'N/A')
    modes = profile.get('modes', [])
    print(f"  {profile_id}: {name} ({len(modes)} modes)")
    if profile_id:
        profile_map[profile_id] = profile

fixtures = project_data.get('fixtures', [])
print(f"\n=== FIXING FIXTURE PROFILES ===")

fixed_count = 0
for fixture in fixtures:
    label = fixture.get('label', 'N/A')
    profile_id = fixture.get('profile_id')
    
    if profile_id and profile_id in profile_map:
        # Copy the profile data into the fixture
        fixture['profile'] = profile_map[profile_id].copy()
        print(f"✓ Fixed {label} -> {profile_map[profile_id].get('name', 'N/A')}")
        fixed_count += 1
    else:
        print(f"❌ {label} -> profile_id '{profile_id}' not found")

print(f"\n✓ Fixed {fixed_count} fixtures")

# Save the fixed project
with open('ClubMateo.lighting', 'w') as f:
    json.dump(project_data, f, indent=2)

print("✓ Saved fixed project to ClubMateo.lighting")
print("\nNow the lighting engine should be able to control fixture channels properly!")