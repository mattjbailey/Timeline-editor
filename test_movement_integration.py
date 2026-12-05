#!/usr/bin/env python3
"""
Integration test: Load project, create moving head effect with position cycling enabled
"""

import sys
import os
import json
import time

sys.path.insert(0, 'c:\\app\\lighting_designer')
sys.path.insert(0, 'c:\\app')

from effect_engine import EffectParameters, EffectEngine
from project_manager import Project
from artnet_interface import ArtNetInterface

print("="*70)
print("INTEGRATION TEST: Movement + Position Cycling")
print("="*70)

# Load project
print("\n1. Loading project...")
try:
    with open("ClubMateo.lighting", 'r') as f:
        project_data = json.load(f)
    project = Project()
    project.load_from_dict(project_data)
    print(f"   ✓ Loaded {len(project.fixtures)} fixtures")
except Exception as e:
    print(f"   ✗ Error: {e}")
    sys.exit(1)

# Create Art-Net interface
print("\n2. Creating Art-Net interface...")
artnet = ArtNetInterface(universe_count=4)

# Create effect engine
print("\n3. Creating effect engine...")
engine = EffectEngine(artnet, project)

# Find moving head fixtures
print("\n4. Finding moving head fixtures...")
moving_heads = []
for fixture in project.fixtures:
    if fixture.profile and 'pan' in [c.type.lower() for c in fixture.profile.get_mode(fixture.mode_name).channels if hasattr(c, 'type')]:
        moving_heads.append(fixture)

print(f"   Found {len(moving_heads)} moving heads")
if moving_heads:
    for i, mh in enumerate(moving_heads[:3], 1):
        print(f"   {i}. {mh.label}")

if not moving_heads:
    print("   ✗ No moving heads found, test cannot continue")
    sys.exit(1)

# Select first moving head
target_group = moving_heads[0].group_name if moving_heads[0].group_name else "all"

# Create effect with position cycling enabled but NO movement yet
print(f"\n5. Creating static effect with position cycling enabled (NO movement yet)...")
effect = EffectParameters()
effect.effect_type = "static"
effect.color = (255, 0, 0)  # Red
effect.intensity = 255
effect.speed_bpm = 60
effect.movement_pattern = "none"  # ← NO MOVEMENT
effect.position_cycle_enabled = True  # ← POSITION CYCLING ENABLED
effect.position_cycle_presets = [p.id for p in project.position_presets[:1]]  # Use first preset
effect.target_groups = [target_group]

print(f"   Effect: {effect.effect_type}")
print(f"   Color: {effect.color}")
print(f"   Movement: {effect.movement_pattern}")
print(f"   Position cycling: {effect.position_cycle_enabled}")
print(f"   Target: {target_group}")

print("\n6. Starting effect...")
engine.start_effect(effect)
print("   ✓ Effect started")

if engine._thread and engine._thread.is_alive():
    print("   ✓ Animation thread is running")
else:
    print("   ✗ Animation thread is NOT running (BROKEN!)")

# Let it run for a moment
print("\n7. Running for 0.5 seconds...")
time.sleep(0.5)

# Now enable movement pattern (simulating user clicking Circle button)
print(f"\n8. Enabling movement pattern 'circle' (simulating user clicking button)...")
effect.movement_pattern = "circle"
# Simulate _update_live_effect calling update_effect
print("   Calling: effect_engine.update_effect(effect)")
engine.update_effect(effect)

print(f"   Movement pattern updated to: {effect.movement_pattern}")

if engine._thread and engine._thread.is_alive():
    print("   ✓ Animation thread still running")
else:
    print("   ✗ Animation thread stopped (BROKEN!)")

# Let it run for a moment
print("\n9. Running for 1 second to see if movement works...")
time.sleep(1)

# Check Art-Net values
print("\n10. Checking Art-Net DMX values...")
uni = artnet.get_universe(moving_heads[0].universe)
if uni:
    # Look for pan channel
    mode = moving_heads[0].profile.get_mode(moving_heads[0].mode_name)
    for i, ch in enumerate(mode.channels):
        if hasattr(ch, 'type') and ch.type.lower() == 'pan':
            addr = moving_heads[0].address + i
            val = uni.channels.get(addr, 0)
            print(f"    Pan (channel {addr}): {val}")
            if val > 0:
                print(f"    ✓ Pan/tilt value changed (movement working!)")
            else:
                print(f"    ✗ Pan/tilt value is 0 (movement NOT working!)")
            break

print("\n11. Stopping effect...")
engine.stop_effect()
print("   ✓ Effect stopped")

print("\n" + "="*70)
print("TEST COMPLETE")
print("="*70)
