import json

data = json.load(open('ClubMateo.lighting'))
profiles = data.get('profiles', {})  # It might be a dict, not list

print(f"Found {len(profiles)} profiles, type={type(profiles)}\n")

if isinstance(profiles, dict):
    profile_list = list(profiles.values())
else:
    profile_list = profiles

for p in profile_list:
    name = p.get('name', '?')
    is_pixel = p.get('is_pixel_fixture', False)
    pixel_table = p.get('pixel_channel_table', [])
    ch_per_pixel = p.get('channels_per_pixel', 0)
    
    print(f"Profile: {name}")
    print(f"  is_pixel_fixture: {is_pixel}")
    print(f"  channels_per_pixel: {ch_per_pixel}")
    print(f"  pixel_channel_table: {len(pixel_table)} entries")
    
    if pixel_table and len(pixel_table) > 0:
        print(f"  First entry: {pixel_table[0]}")
        if len(pixel_table) > 1:
            print(f"  Second entry: {pixel_table[1]}")
    print()
