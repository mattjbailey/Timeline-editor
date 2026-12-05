"""
Debug script to check Timeline effect engine state.
Run this while Timeline is open to see what fixtures the effect engine has.
"""
import json
import sys
import os

# Check the current .lighting file for the sparkle preset speed
print("=== Checking .lighting file preset speed ===")
with open('ClubMateo.lighting') as f:
    d = json.load(f)

for preset in d.get('presets', []):
    if 'sparkle' in preset.get('name', '').lower():
        print(f"Preset: {preset.get('name')}")
        print(f"  speed_bpm: {preset.get('speed_bpm')}")
        print(f"  effect_type: {preset.get('effect_type')}")

# Check what's in the timeline meta file
print("\n=== Checking Timeline embedded effect data ===")
meta_file = 'Music New.timeline.meta'
if os.path.exists(meta_file):
    with open(meta_file) as f:
        meta = json.load(f)
    
    # Check lighting effects on timeline
    lighting_effects = meta.get('lighting_effects', [])
    print(f"Timeline has {len(lighting_effects)} lighting effects")
    
    for eff in lighting_effects:
        if 'sparkle' in eff.get('name', '').lower():
            print(f"\nEffect on timeline: {eff.get('name')}")
            print(f"  speed_multiplier: {eff.get('speed_multiplier', 'NOT SET')}")
            effect_data = eff.get('effect_data', {})
            print(f"  effect_data.speed_bpm: {effect_data.get('speed_bpm', 'NOT SET')}")
            print(f"  effect_data.effect_type: {effect_data.get('effect_type', 'NOT SET')}")

# Check profiles in embedded data
print("\n=== Checking embedded profiles for pixel fixtures ===")
lighting_data = meta.get('lighting_project_data', {})
profiles = lighting_data.get('profiles', {})
print(f"Embedded profiles: {list(profiles.keys())}")

for pid, profile in profiles.items():
    is_pixel = profile.get('is_pixel_fixture', False)
    if is_pixel:
        print(f"  PIXEL PROFILE: {pid}")
        print(f"    pixel_rows: {profile.get('pixel_rows')}")
        print(f"    pixel_columns: {profile.get('pixel_columns')}")
        print(f"    pixel_channel_table entries: {len(profile.get('pixel_channel_table', []))}")

# Check embedded fixtures by universe
print("\n=== Embedded fixtures by universe ===")
fixtures = lighting_data.get('fixtures', [])
by_universe = {}
for fx in fixtures:
    u = fx.get('universe', 1)
    if u not in by_universe:
        by_universe[u] = []
    by_universe[u].append(fx)

for u in sorted(by_universe.keys()):
    print(f"Universe {u}: {len(by_universe[u])} fixtures")
    for fx in by_universe[u]:
        label = fx.get('label', '')
        if 'strobe' in label.lower():
            print(f"  - {label} @ addr {fx.get('address')}")
