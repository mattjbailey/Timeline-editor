"""
Check the .lighting file for profiles section.
"""
import json

with open('ClubMateo.lighting') as f:
    d = json.load(f)

print("Top-level keys:", list(d.keys()))

# Check profiles section
profiles = d.get('profiles', {})
print(f"\nProfiles: {len(profiles) if isinstance(profiles, dict) else profiles}")

if isinstance(profiles, dict):
    for pid, profile in profiles.items():
        if 'spot' in pid.lower() or 'Spots' in pid:
            print(f"\n=== Profile: {pid} ===")
            print(f"  is_pixel_fixture: {profile.get('is_pixel_fixture')}")
            print(f"  pixel_rows: {profile.get('pixel_rows')}")
            print(f"  pixel_columns: {profile.get('pixel_columns')}")
            print(f"  pixel_channel_table: {len(profile.get('pixel_channel_table', []))} entries")
            
            if profile.get('pixel_channel_table'):
                print(f"  First 3 pixels: {profile.get('pixel_channel_table')[:3]}")
            
            for mode in profile.get('modes', []):
                print(f"\n  Mode: {mode.get('name')}")
                print(f"  Channels: {len(mode.get('channels', []))}")
