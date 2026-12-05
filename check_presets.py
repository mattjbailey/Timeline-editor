import json

d = json.load(open('ClubMateo.lighting'))
presets = d.get('presets', [])

print("All presets:")
for i, p in enumerate(presets):
    name = p.get('name', 'Unknown')
    effect_type = p.get('effect_type', 'static')
    print(f"{i}: {name} - type={effect_type}")

# Find rainbow wave preset and show full details
for p in presets:
    if 'rainbow' in p.get('name', '').lower() or 'wave' in p.get('name', '').lower():
        print(f"\n\nFull details of '{p.get('name')}':")
        import pprint
        pprint.pprint(p)
