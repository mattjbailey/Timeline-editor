import json

data = json.load(open('c:\\app\\testa.timeline.meta'))
lighting_effects = data.get('lighting_effects', [])

for effect in lighting_effects:
    name = effect.get('name')
    effect_data = effect.get('effect_data', {})
    print(f"Effect: {name}")
    print(f"  effect_type: {effect_data.get('effect_type')}")
    print(f"  target_groups: {effect_data.get('target_groups')}")
    print(f"  intensity_override: {effect.get('intensity_override')}")
    print()
