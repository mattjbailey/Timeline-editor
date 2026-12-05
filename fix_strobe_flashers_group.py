import json
from pathlib import Path

def update_project(data, label="(project)"):
    proj = data
    fixtures = proj.get('fixtures', [])
    # Identify strobe flasher fixtures
    flasher_ids = []
    for f in fixtures:
        label_txt = (f.get('label') or '').lower()
        profile_id = (f.get('profile_id') or '').lower()
        if 'strobe flasher' in label_txt or 'strobe flashers' in profile_id:
            flasher_ids.append(f.get('id'))
    flasher_ids = [fid for fid in flasher_ids if fid]

    # Ensure group exists
    groups = proj.setdefault('groups', [])
    group = next((g for g in groups if g.get('name') == 'Strobe Flashers'), None)
    if not group:
        group = {'id': 'strobe-flashers', 'name': 'Strobe Flashers', 'fixture_ids': []}
        groups.append(group)
    group['fixture_ids'] = flasher_ids

    # Update presets
    presets = proj.get('effect_presets', [])
    for p in presets:
        if p.get('name') in ('Falling Star', 'Strobe: Falling Star'):
            p['target_groups'] = ['Strobe Flashers']

    return flasher_ids

# Update ClubMateo.lighting
lighting_path = Path('c:/app/ClubMateo.lighting')
lighting = json.loads(lighting_path.read_text(encoding='utf-8'))
flasher_ids = update_project(lighting, label='ClubMateo.lighting')
lighting_path.write_text(json.dumps(lighting, indent=2), encoding='utf-8')
print(f"Updated ClubMateo.lighting. Strobe flashers: {len(flasher_ids)}")

# Update embedded lighting data + timeline effect_data in meta
meta_path = Path('c:/app/testa.timeline.meta')
meta = json.loads(meta_path.read_text(encoding='utf-8'))
proj = meta.get('lighting_project_data')
if proj:
    update_project(proj, label='meta project')

for eff in meta.get('lighting_effects', []):
    if eff.get('name') in ('Falling Star', 'Strobe: Falling Star'):
        ed = eff.get('effect_data', {})
        ed['target_groups'] = ['Strobe Flashers']

meta_path.write_text(json.dumps(meta, indent=2), encoding='utf-8')
print("Updated testa.timeline.meta")
