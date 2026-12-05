import json
data = json.load(open('c:\\app\\testa.timeline.meta'))
proj = data.get('lighting_project_data', {})
print(f'Fixtures: {len(proj.get("fixtures", []))}')
print(f'Groups: {len(proj.get("groups", []))}')
print(f'Presets: {len(proj.get("effect_presets", []))}')

# Check if Strobe preset is in effect data of loaded effects
lighting_effects = data.get('lighting_effects', [])
if lighting_effects:
    effect = lighting_effects[0]
    effect_data = effect.get('effect_data', {})
    print(f'\nFirst effect name: {effect.get("name")}')
    print(f'Effect type in timeline: {effect_data.get("effect_type")}')
    print(f'Effect intensity_override: {effect.get("intensity_override")}')
