"""
Check the .lighting file more thoroughly for pixel mapping.
"""
import json
import os

# Check all .lighting files
for fname in ['ClubMateo.lighting']:
    print(f"\n=== {fname} ===")
    with open(fname) as f:
        d = json.load(f)
    
    for fx in d.get('fixtures', []):
        label = fx.get('label', '')
        if 'spot 3' in label.lower():
            print(f"\nFixture: {label}")
            print(f"Full data: {json.dumps(fx, indent=2)}")
            
            # Check all keys
            print(f"\n  All keys: {list(fx.keys())}")
            
            profile = fx.get('profile', {})
            print(f"\n  Profile keys: {list(profile.keys())}")
            print(f"  Profile modes: {len(profile.get('modes', []))}")
            
            for mode in profile.get('modes', []):
                print(f"\n  Mode: {mode.get('name')}")
                print(f"  Channels: {len(mode.get('channels', []))}")
                for i, ch in enumerate(mode.get('channels', [])[:10]):
                    print(f"    {i}: {ch.get('type')} - {ch.get('name', '')}")
                if len(mode.get('channels', [])) > 10:
                    print(f"    ... and {len(mode.get('channels', [])) - 10} more channels")
