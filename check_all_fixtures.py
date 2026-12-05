"""
Check all fixtures, especially universe 2.
"""
import json

with open('ClubMateo.lighting') as f:
    d = json.load(f)

fixtures = d.get('fixtures', [])
profiles = d.get('profiles', {})

print("=== All Fixtures by Universe ===")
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
        profile = profiles.get(profile_id, {})
        is_pixel = profile.get('is_pixel_fixture', False)
        print(f"  {addr}: {label} (profile: {profile_id}, pixel={is_pixel})")
