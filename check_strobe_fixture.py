import json

meta_path = r"c:\app\testa.timeline.meta"
data = json.load(open(meta_path, 'r'))
proj = data.get('lighting_project_data', {})
fixtures = proj.get('fixtures', [])
profiles = proj.get('profiles', {})

# Find fixtures whose label or profile name suggests Strobe Flashers
candidates = []
for f in fixtures:
    label = f.get('label', '')
    profile_id = f.get('profile_id', '')
    if 'strobe' in label.lower() or 'strobe' in profile_id.lower():
        candidates.append(f)

print(f"Found {len(candidates)} strobe-like fixtures")
for f in candidates:
    print(f"\nFixture: {f.get('label')} (id={f.get('id')})")
    print(f"  profile_id: {f.get('profile_id')}")
    print(f"  mode_name: {f.get('mode_name')}")
    prof = profiles.get(f.get('profile_id'), {})
    # Try by name match too
    if not prof:
        for pid, p in profiles.items():
            if p.get('name') == f.get('profile_id'):
                prof = p
                break
    modes = prof.get('modes', [])
    mode = next((m for m in modes if m.get('name') == f.get('mode_name')), None)
    if not mode:
        print("  mode not found")
        continue
    channels = mode.get('channels', [])
    print(f"  channels ({len(channels)}):")
    for idx, ch in enumerate(channels):
        print(f"    {idx+1:02d}: {ch.get('name','')} type={ch.get('type','')}")

# Also list group membership for All Strobe
print("\nGroups:")
for g in proj.get('groups', []):
    if 'strobe' in g.get('name','').lower():
        print(f"  {g.get('name')}: {len(g.get('fixture_ids', []))} fixtures")
        print(f"    fixture_ids: {g.get('fixture_ids', [])}")
