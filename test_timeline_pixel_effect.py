"""
Diagnostic script to check pixel-mapped fixture handling in Timeline.
"""
import json
import os

# Find a .timeline file to test
timeline_files = [f for f in os.listdir('.') if f.endswith('.timeline')]
if not timeline_files:
    print("No .timeline files found in current directory")
    exit(1)

timeline_file = timeline_files[0]
meta_file = timeline_file + '.meta'

print(f"Testing: {timeline_file}")
print(f"Meta file: {meta_file}")

# Load meta file
if os.path.exists(meta_file):
    with open(meta_file, 'r') as f:
        meta = json.load(f)
    
    # Check for lighting project data
    lighting_data = meta.get('lighting_project_data', {})
    if not lighting_data:
        print("ERROR: No lighting_project_data in meta file!")
        exit(1)
    
    print(f"\nLighting project data found!")
    
    # Check fixtures
    fixtures = lighting_data.get('fixtures', [])
    print(f"Total fixtures: {len(fixtures)}")
    
    # Look for pixel-mapped fixtures
    for fx in fixtures:
        is_pixel = fx.get('is_pixel_mapped', False)
        label = fx.get('label', 'unnamed')
        universe = fx.get('universe', 1)
        address = fx.get('address', 1)
        
        if is_pixel or 'spot 3' in label.lower() or 'pixel' in label.lower():
            print(f"\n--- Fixture: {label} ---")
            print(f"  Universe: {universe}, Address: {address}")
            print(f"  is_pixel_mapped: {is_pixel}")
            print(f"  pixel_rows: {fx.get('pixel_rows', 'N/A')}")
            print(f"  pixel_columns: {fx.get('pixel_columns', 'N/A')}")
            print(f"  channels_per_pixel: {fx.get('channels_per_pixel', 'N/A')}")
            print(f"  pixel_channel_table: {fx.get('pixel_channel_table', [])[:3]}...")
            
            # Check profile
            profile = fx.get('profile', {})
            print(f"  Profile pixel_fixture: {profile.get('is_pixel_fixture', 'N/A')}")
            print(f"  Profile pixel_table: {len(profile.get('pixel_channel_table', []))} entries")
    
    # Check presets for sparkle effect
    presets = lighting_data.get('presets', [])
    print(f"\n\nTotal presets: {len(presets)}")
    for preset in presets:
        name = preset.get('name', '')
        if 'sparkle' in name.lower() or 'blue' in name.lower() or 'pink' in name.lower():
            print(f"\n--- Preset: {name} ---")
            print(f"  effect_type: {preset.get('effect_type')}")
            print(f"  target_groups: {preset.get('target_groups')}")
            print(f"  target_fixtures: {preset.get('target_fixtures')}")
            print(f"  color: {preset.get('color')}")
            print(f"  color_palette: {preset.get('color_palette')}")
            print(f"  intensity: {preset.get('intensity')}")
    
    # Try to load as LightingProject
    print("\n\nTrying to load as LightingProject...")
    try:
        from lighting_designer.models import LightingProject
        project = LightingProject.from_dict(lighting_data)
        print(f"Loaded {len(project.fixtures)} fixtures")
        
        for fx in project.fixtures:
            if fx.profile.is_pixel_fixture or 'spot 3' in fx.label.lower():
                print(f"\n--- Loaded Fixture: {fx.label} ---")
                print(f"  Universe: {fx.universe}, Address: {fx.address}")
                print(f"  is_pixel_mapped attr: {getattr(fx, 'is_pixel_mapped', 'N/A')}")
                print(f"  profile.is_pixel_fixture: {fx.profile.is_pixel_fixture}")
                print(f"  profile.pixel_channel_table: {len(fx.profile.pixel_channel_table) if fx.profile.pixel_channel_table else 0} entries")
                
                if fx.profile.pixel_channel_table:
                    print(f"  First 3 pixels: {fx.profile.pixel_channel_table[:3]}")
    except Exception as e:
        print(f"ERROR loading as LightingProject: {e}")
        import traceback
        traceback.print_exc()
else:
    print(f"ERROR: Meta file not found: {meta_file}")
