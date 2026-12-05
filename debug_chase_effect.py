#!/usr/bin/env python3
"""Debug chase effect calculations"""

import json
import math
import time

# Load the lighting file
with open('ClubMateo.lighting', 'r') as f:
    project_data = json.load(f)

fixtures = project_data.get('fixtures', [])
presets = project_data.get('presets', [])

# Find Rainbow Wave preset
rainbow_wave = None
for preset in presets:
    if preset.get('name') == 'Rainbow Wave':
        rainbow_wave = preset
        break

if not rainbow_wave:
    print("ERROR: Rainbow Wave preset not found")
    print("Available presets:", [p.get('name') for p in presets])
    exit(1)

print("=== RAINBOW WAVE PRESET ===")
print(json.dumps(rainbow_wave, indent=2))

# Extract effect parameters
effect_type = rainbow_wave.get('effect_type', 'static')
color_hex = rainbow_wave.get('color', '#ffffff')
color_palette = rainbow_wave.get('color_palette', [])
base_intensity = rainbow_wave.get('intensity', 100)
intensity_min = rainbow_wave.get('intensity_min', 0)
intensity_max = rainbow_wave.get('intensity_max', 100)
speed_bpm = rainbow_wave.get('speed_bpm', 60)
direction = rainbow_wave.get('direction', 'forward')
target_groups = rainbow_wave.get('target_groups', [])

print(f"\n=== EFFECT PARAMETERS ===")
print(f"effect_type: {effect_type}")
print(f"color: {color_hex}")
print(f"color_palette: {color_palette}")
print(f"base_intensity: {base_intensity}")
print(f"intensity_min: {intensity_min}")
print(f"intensity_max: {intensity_max}")
print(f"speed_bpm: {speed_bpm}")
print(f"direction: {direction}")
print(f"target_groups: {target_groups}")

# Get matching fixtures
matching_fixtures = []
for idx, fixture in enumerate(fixtures):
    fixture_id = fixture.get('id', '')
    fixture_label = fixture.get('label', '')
    fixture_groups = fixture.get('groups', [])
    
    matches = False
    if 'all' in target_groups:
        matches = True
    elif not target_groups:
        matches = True  # No targets = all
    elif any(g in target_groups for g in fixture_groups):
        matches = True
    
    if matches:
        matching_fixtures.append((idx, fixture))

print(f"\n=== MATCHING FIXTURES: {len(matching_fixtures)} ===")
for idx, fixture in matching_fixtures[:5]:
    print(f"  [{idx}] {fixture.get('label')} - location_x: {fixture.get('location_x', 'NOT SET')}")

# Simulate chase effect at different phases
print("\n=== CHASE EFFECT SIMULATION ===")
print(f"Cycle duration: {60.0 / max(1, speed_bpm):.2f} seconds")

intensity_override = 1.0
master_scale = (base_intensity / 100.0) * intensity_override
eff_intensity_max = intensity_max * master_scale
eff_intensity_min = intensity_min * master_scale

print(f"master_scale: {master_scale}")
print(f"eff_intensity_min: {eff_intensity_min}")
print(f"eff_intensity_max: {eff_intensity_max}")

# Simulate at different phases
for phase in [0.0, 0.25, 0.5, 0.75, 1.0]:
    print(f"\n--- Phase {phase} ---")
    wave_width = 0.35
    wave_pos = phase * (1.0 + wave_width * 2) - wave_width
    print(f"  wave_pos: {wave_pos:.3f}")
    
    for idx, fixture in matching_fixtures[:4]:  # Just first 4 fixtures
        # Get fixture position
        fixture_pos_x = fixture.get('location_x', idx / max(len(matching_fixtures), 1))
        pos = fixture_pos_x
        if direction == 'reverse':
            pos = 1.0 - pos
        
        # Distance from wave center
        distance = abs(pos - wave_pos)
        
        # Intensity based on distance
        if distance < wave_width:
            brightness = 1.0 - (distance / wave_width)
            fixture_intensity = eff_intensity_min + (eff_intensity_max - eff_intensity_min) * brightness
        else:
            fixture_intensity = eff_intensity_min
        
        # Color from palette
        if color_palette and len(color_palette) > 0:
            color_offset = int(phase * len(matching_fixtures))
            color_index = (idx + color_offset) % len(color_palette)
            fixture_color = color_palette[color_index]
        else:
            fixture_color = color_hex
        
        print(f"  [{idx}] {fixture.get('label', 'unknown')[:15]:15s} pos={pos:.2f} dist={distance:.2f} "
              f"intensity={fixture_intensity:.1f}% color={fixture_color}")

# Check fixture channel types
print("\n=== FIXTURE CHANNEL TYPES ===")
for idx, fixture in matching_fixtures[:4]:
    profile = fixture.get('profile', {})
    mode_name = fixture.get('mode_name', '')
    
    for mode in profile.get('modes', []):
        if mode.get('name') == mode_name:
            channels = mode.get('channels', [])
            ch_types = [ch.get('type', 'unknown') for ch in channels]
            print(f"  [{idx}] {fixture.get('label')}: {ch_types}")
            break
