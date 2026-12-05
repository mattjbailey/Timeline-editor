"""
Check the Timeline's embedded data for pixel profiles.
"""
import json

with open('Music New.timeline.meta') as f:
    meta = json.load(f)

lighting_data = meta.get('lighting_project_data', {})
profiles = lighting_data.get('profiles', {})

print("=== Profiles in Timeline embedded data ===")
for pid, profile in profiles.items():
    is_pixel = profile.get('is_pixel_fixture', False)
    pct_len = len(profile.get('pixel_channel_table', []))
    print(f"  {pid}: is_pixel={is_pixel}, pixel_table={pct_len} entries")

print("\n=== Fixtures in Timeline embedded data by Universe ===")
fixtures = lighting_data.get('fixtures', [])
by_universe = {}
for fx in fixtures:
    u = fx.get('universe', 1)
    if u not in by_universe:
        by_universe[u] = []
    by_universe[u].append(fx)

for u in sorted(by_universe.keys()):
    print(f"\n--- Universe {u} ---")
    for fx in by_universe[u]:
        label = fx.get('label', 'unnamed')
        addr = fx.get('address', 1)
        profile_id = fx.get('profile_id', '')
        
        # Check embedded profile in fixture
        profile = fx.get('profile', {})
        is_pixel = profile.get('is_pixel_fixture', False)
        pct_len = len(profile.get('pixel_channel_table', []))
        
        print(f"  {addr}: {label}")
        print(f"       profile_id: {profile_id}")
        print(f"       embedded is_pixel: {is_pixel}, pixel_table: {pct_len}")
