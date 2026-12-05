"""Fix the Strobe: Falling Star effect in testa.timeline.meta"""
import json

# Load the meta file
meta_path = 'c:\\app\\testa.timeline.meta'
with open(meta_path, 'r') as f:
    data = json.load(f)

# Fix lighting effects
lighting_effects = data.get('lighting_effects', [])
for effect in lighting_effects:
    effect_data = effect.get('effect_data', {})
    name = effect.get('name', '')
    
    print(f"Effect: {name}")
    print(f"  Before: effect_type={effect_data.get('effect_type')}")
    
    if 'Strobe' in name and effect_data.get('effect_type') == 'strobe_chase':
        effect_data['effect_type'] = 'strobe'
        print(f"  After: effect_type={effect_data.get('effect_type')}")
        
        # Also set intensity_override to 100% if it's at 50
        if effect.get('intensity_override', 100) == 50:
            effect['intensity_override'] = 100
            print(f"  intensity_override updated to 100")

# Save back
with open(meta_path, 'w') as f:
    json.dump(data, f, indent=2)

print(f"\nSaved {meta_path}")
