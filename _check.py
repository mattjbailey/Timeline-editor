import json
d = json.load(open('ClubMateo.lighting'))
presets = d.get('presets', [])
print(f'Total presets: {len(presets)}')
for i, p in enumerate(presets):
    pid = p.get('id', '?')[:8]
    name = p.get('name', '(no name)')
    layers = p.get('layers', [])
    print(f'  {i}: id={pid}... name="{name}" layers={len(layers)}')

print()
execute_pages = d.get('execute_pages', [])
preset_by_id = {p.get('id'): p for p in presets if p.get('id')}
shown_ids = set()
for page in execute_pages:
    page_name = page.get('name', 'Page')
    page_preset_ids = page.get('preset_ids', [])
    valid = [pid for pid in page_preset_ids if pid in preset_by_id]
    missing = [pid for pid in page_preset_ids if pid not in preset_by_id]
    shown_ids.update(valid)
    print(f'Execute page "{page_name}": {len(valid)} valid, {len(missing)} missing/orphan')

remaining = [p for p in presets if p.get('id') not in shown_ids]
print(f'Not on any execute page: {len(remaining)} presets')
for p in remaining:
    print(f'  "{p.get("name")}" id={p.get("id","?")[:8]}...')
