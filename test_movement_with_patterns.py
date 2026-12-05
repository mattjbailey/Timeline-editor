#!/usr/bin/env python3
"""
Test movement patterns with position cycling enabled
This simulates exactly what the user is experiencing:
1. Create a static effect with movement pattern
2. Enable position cycling
3. Verify movement still works
"""

import sys
sys.path.insert(0, 'c:\\app')

from lighting_designer.effect_engine import EffectParameters, EffectEngine
from unittest.mock import MagicMock, Mock
import time

print("="*70)
print("TESTING MOVEMENT PATTERNS WITH POSITION CYCLING")
print("="*70)

# Create mock fixtures (moving heads with pan/tilt)
class MockChannel:
    def __init__(self, name, type_):
        self.name = name
        self.type = type_

class MockMode:
    def __init__(self):
        self.channels = [
            MockChannel("intensity", "intensity"),
            MockChannel("pan", "pan"),
            MockChannel("pan_fine", "pan_fine"),
            MockChannel("tilt", "tilt"),
            MockChannel("tilt_fine", "tilt_fine"),
        ]

class MockProfile:
    def __init__(self, name):
        self.name = name
    
    def get_mode(self, mode_name):
        return MockMode()

class MockFixture:
    def __init__(self, fixture_id, label):
        self.id = fixture_id
        self.label = label
        self.universe = 1
        self.address = 1
        self.mode_name = "default"
        self.profile = MockProfile("Moving Head")

# Create mock Art-Net
class MockUniverse:
    def __init__(self):
        self.channels = {}
    
    def set_channel(self, addr, value):
        self.channels[addr] = value

class MockArtNet:
    def __init__(self):
        self.universes = {1: MockUniverse()}
    
    def get_universe(self, universe_id):
        return self.universes.get(universe_id)
    
    def send(self):
        pass

# Create mock Project
class MockProject:
    def __init__(self):
        self.position_presets = []

# Create effect engine
artnet = MockArtNet()
project = MockProject()
engine = EffectEngine(artnet, project)

# Create fixtures
fixtures = [
    MockFixture(1, "Head 1"),
    MockFixture(2, "Head 2"),
]

print("\n1. Create static effect WITH movement pattern (circle)...")
effect = EffectParameters()
effect.effect_type = "static"
effect.color = (255, 0, 0)  # Red
effect.intensity = 255
effect.movement_pattern = "circle"  # ← Movement enabled
effect.speed_bpm = 60
effect.pan_min = 0
effect.pan_max = 270
effect.tilt_min = 60
effect.tilt_max = 90
effect.position_cycle_enabled = False
effect.position_cycle_presets = []

print(f"   Effect: type={effect.effect_type}, movement={effect.movement_pattern}")
print(f"   Position cycling: DISABLED")

print("\n2. Start effect WITHOUT position cycling...")
engine.start_effect(effect, fixtures)
time.sleep(0.1)  # Let it run briefly

print("\n3. Check if animation thread started...")
if engine._thread and engine._thread.is_alive():
    print("   ✓ Animation thread is RUNNING")
else:
    print("   ✗ Animation thread is DEAD")

print("\n4. Stop effect and enable position cycling...")
engine.stop_effect()
time.sleep(0.1)

effect.position_cycle_enabled = True
effect.position_cycle_presets = []

print(f"   Position cycling: ENABLED")

print("\n5. Start effect WITH position cycling AND movement pattern...")
engine.start_effect(effect, fixtures)
time.sleep(0.1)

print("\n6. Check if animation thread started...")
if engine._thread and engine._thread.is_alive():
    print("   ✓ Animation thread is RUNNING")
else:
    print("   ✗ Animation thread is DEAD")

print("\n7. Let animation run for 0.5 seconds and check for pan/tilt changes...")
engine.stop_event.clear()
time.sleep(0.5)

# Get pan/tilt values from Art-Net universe
uni = artnet.get_universe(1)
pan_vals = [uni.channels.get(2, 0), uni.channels.get(6, 0)]  # Channels 2 and 6 for pan
print(f"   Pan channel values: {pan_vals}")

if pan_vals[0] > 0 or pan_vals[1] > 0:
    print("   ✓ Pan/tilt VALUES ARE CHANGING (movement working!)")
else:
    print("   ✗ Pan/tilt VALUES ARE NOT CHANGING (movement broken!)")

print("\n8. Stop effect...")
engine.stop_effect()

print("\n" + "="*70)
print("TEST COMPLETE")
print("="*70)
