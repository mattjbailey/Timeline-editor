import json
from pathlib import Path

names = {'Falling Star', 'Strobe: Falling Star'}

def fix_presets(path):
    data = json.loads(Path(path).read_text(encoding='utf-8'))
    for p in data.get('effect_presets', []):
        if p.get('name') in names:
            p['effect_type'] = 'strobe'
    Path(path).write_text(json.dumps(data, indent=2), encoding='utf-8')

fix_presets('c:/app/ClubMateo.lighting')

meta_path = Path('c:/app/testa.timeline.meta')
meta = json.loads(meta_path.read_text(encoding='utf-8'))
proj = meta.get('lighting_project_data')
if proj:
    for p in proj.get('effect_presets', []):
        if p.get('name') in names:
            p['effect_type'] = 'strobe'

for eff in meta.get('lighting_effects', []):
    if eff.get('name') in names:
        eff.get('effect_data', {})['effect_type'] = 'strobe'

meta_path.write_text(json.dumps(meta, indent=2), encoding='utf-8')
print('Updated effect_type to strobe for Falling Star presets/effects')
