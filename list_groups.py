import json
meta_path = r"c:\app\testa.timeline.meta"
proj = json.load(open(meta_path, 'r')).get('lighting_project_data', {})
fixtures = {f.get('id'): f.get('label') for f in proj.get('fixtures', [])}

for g in proj.get('groups', []):
    name = g.get('name')
    ids = g.get('fixture_ids', [])
    labels = [fixtures.get(fid, fid) for fid in ids]
    print(f"{name} ({len(ids)}): {labels}")
