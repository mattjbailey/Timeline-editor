#!/usr/bin/env python3
"""
Check group structure and fixture profile issues
"""

import json
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

with open('ClubMateo.lighting', 'r') as f:
    project_data = json.load(f)

print("=== GROUP ANALYSIS ===")
groups = project_data.get('groups', [])
print(f"Total groups: {len(groups)}")

for group in groups:
    name = group.get('name', 'N/A')
    fixture_ids = group.get('fixture_ids', [])
    print(f"  {name}: {len(fixture_ids)} fixtures")

# Check if there's a similar group name
print("\nLooking for 'all' or similar group names...")
for group in groups:
    name = group.get('name', '').lower()
    if 'all' in name or name == '':
        fixture_ids = group.get('fixture_ids', [])
        print(f"  Found: '{group.get('name', 'N/A')}' with {len(fixture_ids)} fixtures")

print("\n=== PROFILE LOADING ISSUE ===")
fixtures = project_data.get('fixtures', [])

# Check fixture profile data structure
sample_fixture = fixtures[0] if fixtures else None
if sample_fixture:
    profile = sample_fixture.get('profile', {})
    print(f"Sample fixture profile keys: {list(profile.keys())}")
    print(f"Sample fixture all keys: {list(sample_fixture.keys())}")
    
    # Check if profile is empty or missing data
    if not profile or not profile.get('modes'):
        print("❌ Profiles are empty or missing mode data")
        
        # Maybe the channels are defined directly on the fixture?
        channels = sample_fixture.get('channels', [])
        if channels:
            print(f"✓ Found {len(channels)} channels defined directly on fixture")
            for i, ch in enumerate(channels[:5]):
                print(f"    {i+1}. {ch}")
        else:
            print("❌ No channels found directly on fixture either")
    
print("\n=== POTENTIAL FIXES ===")
print("1. Create an 'all' group containing all fixture IDs")
print("2. Either fix the profile loading or define channels directly on fixtures")
print("3. Test if Movement Positions works with a working group")

# Show what would need to be in an 'all' group
all_fixture_ids = [f.get('id') for f in fixtures if f.get('id')]
print(f"\nAn 'all' group should contain these {len(all_fixture_ids)} fixture IDs:")
for fid in all_fixture_ids[:3]:
    print(f"  {fid}")
if len(all_fixture_ids) > 3:
    print(f"  ... and {len(all_fixture_ids) - 3} more")