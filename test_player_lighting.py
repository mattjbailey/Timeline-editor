#!/usr/bin/env python3
"""Test player lighting effect loading"""
import json

print("="*60)
print("Testing Player Lighting Effect Loading")
print("="*60)

# Test imports
print("\n1. Testing imports...")
try:
    from lighting_designer.effect_engine import create_effect_engine, EffectParameters
    from lighting_designer.models import LightingProject
    from lighting_designer.artnet import get_artnet_output
    print("   All imports successful!")
    HAS_LIGHTING_ENGINE = True
except ImportError as e:
    print(f"   Import error: {e}")
    HAS_LIGHTING_ENGINE = False

if not HAS_LIGHTING_ENGINE:
    print("Cannot continue without lighting engine")
    exit(1)

# Load meta file
print("\n2. Loading timeline meta file...")
meta = json.load(open('Music New.timeline.meta'))
lighting_data = meta.get('lighting_project_data')
print(f"   Keys: {list(lighting_data.keys())}")
print(f"   Fixtures: {len(lighting_data.get('fixtures', []))}")
print(f"   Groups: {len(lighting_data.get('groups', []))}")
print(f"   Profiles: {len(lighting_data.get('profiles', {}))}")

# Create project
print("\n3. Creating LightingProject from embedded data...")
if 'name' not in lighting_data:
    lighting_data['name'] = 'Embedded'
project = LightingProject.from_dict(lighting_data)
print(f"   Project: {len(project.fixtures)} fixtures, {len(project.groups)} groups")

# Create effect engine
print("\n4. Creating effect engine...")
artnet = get_artnet_output()
print(f"   ArtNet output: {artnet}")
effect_engine = create_effect_engine(artnet, project)
print(f"   Effect engine: {effect_engine}")

# Check lighting effects
print("\n5. Checking lighting effects...")
effects = meta.get('lighting_effects', [])
print(f"   Total effects: {len(effects)}")

if effects:
    for i, e in enumerate(effects[:3]):
        name = e.get('name', 'unnamed')
        t = e.get('t', 0)
        duration = e.get('duration', 0)
        effect_data = e.get('effect_data', {})
        print(f"\n   Effect {i+1}: '{name}'")
        print(f"     Time: {t}s, Duration: {duration}s")
        print(f"     effect_data keys: {list(effect_data.keys())}")
        if effect_data:
            print(f"     effect_type: {effect_data.get('effect_type', 'N/A')}")
            print(f"     target_groups: {effect_data.get('target_groups', [])}")
            print(f"     target_fixtures: {effect_data.get('target_fixtures', [])}")

# Try starting an effect
print("\n6. Testing effect start...")
if effects:
    e = effects[0]
    effect_data = e.get('effect_data', {})
    effect_id = e.get('preset_id', '') or e.get('id', '')
    
    print(f"   Starting effect: {e.get('name')}")
    
    try:
        params = EffectParameters(
            target_groups=effect_data.get('target_groups', []),
            target_fixtures=effect_data.get('target_fixtures', []),
            color=effect_data.get('color', '#ffffff'),
            effect_type=effect_data.get('effect_type', 'static'),
            intensity=effect_data.get('intensity', 100),
        )
        print(f"   EffectParameters created: effect_type={params.effect_type}")
        
        effect_engine.start_effect_htp(effect_id, params, fader_level=1.0)
        print("   Effect started successfully!")
        
        import time
        time.sleep(0.5)
        
        effect_engine.stop_effect_htp(effect_id)
        print("   Effect stopped successfully!")
        
    except Exception as ex:
        print(f"   Error: {ex}")
        import traceback
        traceback.print_exc()

print("\n" + "="*60)
print("Test complete!")
print("="*60)
