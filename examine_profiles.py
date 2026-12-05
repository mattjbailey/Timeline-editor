#!/usr/bin/env python3
"""
Examine the exact structure of the profiles section
"""

import json
import sys
import os

with open('ClubMateo.lighting', 'r') as f:
    project_data = json.load(f)

profiles_section = project_data.get('profiles', [])
print(f"=== PROFILES SECTION STRUCTURE ===")
print(f"Type: {type(profiles_section)}")
print(f"Length: {len(profiles_section)}")

for i, profile in enumerate(profiles_section):
    print(f"\nProfile {i+1}:")
    print(f"  Type: {type(profile)}")
    print(f"  Value: {profile[:100]}..." if len(str(profile)) > 100 else f"  Value: {profile}")

# Check if it's JSON strings that need to be parsed
if profiles_section and isinstance(profiles_section[0], str):
    print("\n=== PARSING STRING PROFILES ===")
    try:
        parsed_profiles = []
        for profile_str in profiles_section:
            parsed = json.loads(profile_str)
            parsed_profiles.append(parsed)
            print(f"✓ Parsed profile: {parsed.get('name', 'N/A')} (ID: {parsed.get('id', 'N/A')})")
            modes = parsed.get('modes', [])
            print(f"  Modes: {len(modes)}")
            if modes:
                channels = modes[0].get('channels', []) if modes else []
                print(f"  First mode channels: {len(channels)}")
        
        print(f"\n=== FIXING FIXTURES WITH PARSED PROFILES ===")
        
        # Build profile map from parsed profiles
        profile_map = {}
        for profile in parsed_profiles:
            profile_id = profile.get('id')
            if profile_id:
                profile_map[profile_id] = profile
        
        fixtures = project_data.get('fixtures', [])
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
        
        if fixed_count > 0:
            # Save the fixed project
            with open('ClubMateo.lighting', 'w') as f:
                json.dump(project_data, f, indent=2)
            print(f"\n✓ Fixed {fixed_count} fixtures and saved project")
        else:
            print(f"\n❌ No fixtures were fixed")
            
    except json.JSONDecodeError as e:
        print(f"❌ Failed to parse profile strings: {e}")
else:
    print("\n❌ Profiles are not JSON strings - unexpected format")