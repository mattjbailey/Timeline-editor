#!/usr/bin/env python3
"""
Examine fixture structure in detail
"""

import json
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

with open('ClubMateo.lighting', 'r') as f:
    project_data = json.load(f)

fixtures = project_data.get('fixtures', [])

print(f"=== FIXTURE ANALYSIS ({len(fixtures)} total) ===")

for i, fixture in enumerate(fixtures):
    print(f"\nFixture {i+1}: {fixture.get('label', 'N/A')}")
    print(f"  Universe: {fixture.get('universe', 'N/A')}")
    print(f"  Address: {fixture.get('address', 'N/A')}")
    print(f"  Mode: {fixture.get('mode_name', 'N/A')}")
    
    # Examine profile structure
    profile = fixture.get('profile', {})
    print(f"  Profile manufacturer: {profile.get('manufacturer', 'N/A')}")
    print(f"  Profile model: {profile.get('model', 'N/A')}")
    
    modes = profile.get('modes', [])
    print(f"  Available modes: {len(modes)}")
    
    # Find current mode
    mode_name = fixture.get('mode_name', '')
    current_mode = None
    for mode in modes:
        if mode.get('name', '') == mode_name:
            current_mode = mode
            break
    
    if current_mode:
        channels = current_mode.get('channels', [])
        print(f"  Current mode '{mode_name}': {len(channels)} channels")
        
        # Show all channels for first few fixtures
        if i < 3:
            print(f"    Channel layout:")
            for ch_idx, channel in enumerate(channels):
                ch_name = channel.get('name', f'Ch{ch_idx+1}')
                ch_type = channel.get('type', 'Unknown')
                print(f"      {ch_idx+1:2}. {ch_name:20} ({ch_type})")
    else:
        print(f"  ❌ Current mode '{mode_name}' not found in profile!")
        if modes:
            print(f"    Available modes: {[m.get('name', 'N/A') for m in modes[:3]]}")
    
    # Show fixture groups this fixture belongs to  
    groups = project_data.get('groups', [])
    fixture_groups = []
    for group in groups:
        if fixture.get('id') in group.get('fixture_ids', []):
            fixture_groups.append(group.get('name'))
    
    if fixture_groups:
        print(f"  Groups: {fixture_groups}")
    
    if i >= 5:  # Show first 5 fixtures in detail
        print(f"\n... and {len(fixtures) - 6} more fixtures")
        break

# Now specifically examine the Movement Positions effect targeting
print("\n=== MOVEMENT POSITIONS TARGETING ===")

movement_preset = None
presets = project_data.get('presets', [])
for preset in presets:
    if preset.get('name', '').lower() == 'movement posistions':
        movement_preset = preset
        break

if movement_preset:
    target_groups = movement_preset.get('target_groups', [])
    print(f"Target groups: {target_groups}")
    
    # Find which fixtures are in the 'all' group
    all_group = None
    groups = project_data.get('groups', [])
    for group in groups:
        if group.get('name', '').lower() == 'all':
            all_group = group
            break
    
    if all_group:
        fixture_ids = all_group.get('fixture_ids', [])
        print(f"'all' group contains {len(fixture_ids)} fixtures")
        
        # Show fixture types in this group
        fixture_types = {}
        for fid in fixture_ids:
            # Find this fixture
            for fixture in fixtures:
                if fixture.get('id') == fid:
                    profile = fixture.get('profile', {})
                    model = profile.get('model', 'Unknown')
                    if model in fixture_types:
                        fixture_types[model] += 1
                    else:
                        fixture_types[model] = 1
                    break
        
        print(f"Fixture types in 'all' group:")
        for model, count in fixture_types.items():
            print(f"  - {model}: {count} fixtures")
            
    else:
        print("❌ 'all' group not found!")

print("\n=== POSITION PRESET ANALYSIS ===")
position_presets = project_data.get('position_presets', [])

# Check the position presets used by Movement Positions
used_preset_ids = movement_preset.get('position_cycle_presets', []) if movement_preset else []
print(f"Movement Positions uses {len(used_preset_ids)} position presets")

for preset_id in used_preset_ids:
    # Find this position preset
    pos_preset = None
    for pp in position_presets:
        if pp.get('id') == preset_id:
            pos_preset = pp
            break
    
    if pos_preset:
        name = pos_preset.get('name', 'N/A')
        fixture_positions = pos_preset.get('fixture_positions', {})
        print(f"  {name}: {len(fixture_positions)} fixtures positioned")
        
        # Check first few positions
        sample_positions = list(fixture_positions.items())[:2]
        for fid, pos in sample_positions:
            pan = pos.get('pan', None)
            tilt = pos.get('tilt', None)
            print(f"    Fixture {fid[:8]}...: pan={pan}, tilt={tilt}")
    else:
        print(f"  ❌ Position preset {preset_id} not found!")