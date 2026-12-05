#!/usr/bin/env python3
import json

d = json.load(open('ClubMateo.lighting'))
profile = d['profiles']['ClubMateo:Movable Wash Light']
print('Movable Wash Light profile:')
print(f'  Name: {profile.get("name")}')
print(f'  Manufacturer: {profile.get("manufacturer")}')
print(f'  Modes:')
for mode in profile.get('modes', []):
    print(f'    - {mode.get("name")}:')
    channels = mode.get('channels', [])
    chan_types = [ch.get('type', '?').lower() for ch in channels]
    unique_types = {}
    for t in chan_types:
        unique_types[t] = unique_types.get(t, 0) + 1
    for t in sorted(unique_types.keys()):
        print(f'        {t}: {unique_types[t]}x')
