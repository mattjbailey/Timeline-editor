#!/usr/bin/env python3
"""
Fix Movement Positions by creating the missing 'all' group
"""

import json
import sys
import os

# Load project
with open('ClubMateo.lighting', 'r') as f:
    project_data = json.load(f)

# Get all fixture IDs
fixtures = project_data.get('fixtures', [])
all_fixture_ids = [f.get('id') for f in fixtures if f.get('id')]

print(f"Found {len(all_fixture_ids)} fixtures")
print(f"First few IDs: {all_fixture_ids[:3]}")

# Check if 'all' group already exists
groups = project_data.get('groups', [])
all_group_exists = False
for group in groups:
    if group.get('name', '').lower() == 'all':
        all_group_exists = True
        print(f"✓ Found existing group: '{group.get('name')}'")
        break

if not all_group_exists:
    print("Creating 'all' group...")
    
    # Generate a unique ID for the new group
    import uuid
    new_group = {
        "id": str(uuid.uuid4()),
        "name": "all",
        "fixture_ids": all_fixture_ids
    }
    
    # Add to groups list
    if 'groups' not in project_data:
        project_data['groups'] = []
    
    project_data['groups'].append(new_group)
    
    # Save the modified project
    with open('ClubMateo_fixed.lighting', 'w') as f:
        json.dump(project_data, f, indent=2)
    
    print(f"✓ Created 'all' group with {len(all_fixture_ids)} fixtures")
    print("✓ Saved as ClubMateo_fixed.lighting")
    
    # Also save the original with the fix
    with open('ClubMateo.lighting', 'w') as f:
        json.dump(project_data, f, indent=2)
    
    print("✓ Updated original ClubMateo.lighting")
else:
    print("❌ 'all' group already exists")

print("\nThe Movement Positions effect should now work from faders!")