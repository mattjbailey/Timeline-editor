"""
Check the .lighting file for Spot 3's pixel mapping.
"""
import json
import os

# Check all .lighting files
for fname in os.listdir('.'):
    if fname.endswith('.lighting'):
        print(f"\n=== {fname} ===")
        with open(fname) as f:
            d = json.load(f)
        
        for fx in d.get('fixtures', []):
            label = fx.get('label', '')
            if 'spot 3' in label.lower() or 'strobe' in label.lower():
                print(f"\nFixture: {label}")
                print(f"  Universe: {fx.get('universe')}")
                print(f"  Address: {fx.get('address')}")
                print(f"  is_pixel_mapped: {fx.get('is_pixel_mapped')}")
                print(f"  pixel_rows: {fx.get('pixel_rows')}")
                print(f"  pixel_columns: {fx.get('pixel_columns')}")
                print(f"  pixel_channel_table: {fx.get('pixel_channel_table', [])[:3]}")
                
                profile = fx.get('profile', {})
                print(f"  profile.is_pixel_fixture: {profile.get('is_pixel_fixture')}")
                print(f"  profile.pixel_channel_table: {len(profile.get('pixel_channel_table', []))} entries")
