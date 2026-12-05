#!/usr/bin/env python3
"""Check LED Bar fixture channels"""
import json

with open('ClubMateo.lighting', 'r') as f:
    project_data = json.load(f)

# Get profiles dict
profiles = project_data.get('profiles', {})

# Find LED Bars profile
profile = profiles.get('ClubMateo:LED Bars')
if not profile:
    print("LED Bars profile not found!")
    exit(1)

print(f"Profile: {profile.get('name')} by {profile.get('manufacturer')}")

# Find 24ch mode
modes = profile.get('modes', [])
for mode in modes:
    if mode.get('name') == '24ch':
        print(f"\nMode: {mode.get('name')}")
        channels = mode.get('channels', [])
        print(f"Channels ({len(channels)}):")
        for i, ch in enumerate(channels):
            ch_name = ch.get('name', '')
            ch_type = ch.get('type', '')
            print(f"  Ch {i+1:2}: {ch_name:30} type=\"{ch_type}\"")
        break

