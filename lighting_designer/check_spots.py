import json
with open('../ClubMateo.lighting', 'r') as f:
    data = json.load(f)

profiles = data.get('profiles', {})
spots_profile = profiles.get('ClubMateo:Spots')
if spots_profile:
    print("Spots Profile Channels:")
    for mode in spots_profile.get('modes', []):
        print(f"  Mode: {mode.get('name')}")
        for i, ch in enumerate(mode.get('channels', [])):
            print(f"    Ch{i+1}: {ch.get('name')} - type={ch.get('type')}")
