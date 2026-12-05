import json

d = json.load(open('ClubMateo.lighting'))
fixtures = d['fixtures']

for f in fixtures:
    if 'Spot' in f.get('label', ''):
        profile = f.get('profile', {})
        mode_name = f.get('mode_name', '')
        for mode in profile.get('modes', []):
            if mode.get('name') == mode_name:
                for ch in mode.get('channels', []):
                    if ch.get('type', '').lower() == 'color_wheel':
                        print(f"{f.get('label')} color wheel colors:")
                        for c in ch.get('color_wheel_colors', []):
                            print(f"  {c.get('name')}: value={c.get('value')}, color={c.get('color')}")
        break  # All spots have same profile
