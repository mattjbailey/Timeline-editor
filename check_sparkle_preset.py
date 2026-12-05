"""
Check what the Blue and Pink Sparkle effect targets.
"""
import json

with open('ClubMateo.lighting') as f:
    d = json.load(f)

presets = d.get('presets', [])
for preset in presets:
    if 'sparkle' in preset.get('name', '').lower():
        print(f"=== Preset: {preset.get('name')} ===")
        print(json.dumps(preset, indent=2))
