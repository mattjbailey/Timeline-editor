#!/usr/bin/env python3
"""Test if pixel mapping data is loaded correctly in Timeline."""

import json
import sys

# Load meta file
print("=" * 80)
print("PIXEL MAPPING DATA LOADING TEST")
print("=" * 80)

with open("testa.timeline.meta", "r") as f:
    meta_data = json.load(f)

# Get lighting project data
project_data = meta_data.get("lighting_project_data", {})

# Check profiles
print("\n[1] Checking profiles in meta file...")
profiles = project_data.get("profiles", {})
led_bar_key = "ClubMateo:LED Bars (Pixel Mode 53 Channels)"
if led_bar_key in profiles:
    led_profile = profiles[led_bar_key]
    print(f"✓ Found LED Bar profile")
    print(f"  - is_pixel_fixture: {led_profile.get('is_pixel_fixture')}")
    print(f"  - pixel_rows: {led_profile.get('pixel_rows')}")
    print(f"  - pixel_columns: {led_profile.get('pixel_columns')}")
    pct = led_profile.get('pixel_channel_table', [])
    print(f"  - pixel_channel_table entries: {len(pct)}")
    if pct:
        first_pixel = pct[0]
        print(f"  - First pixel: {first_pixel}")
else:
    print(f"✗ LED Bar profile NOT found!")
    print(f"  Available profiles: {list(profiles.keys())[:3]}...")

# Check fixtures
print("\n[2] Checking fixtures in meta file...")
fixtures = project_data.get("fixtures", [])
led_bar_fixtures = [f for f in fixtures if "LED Bar" in f.get("label", "")]
print(f"Found {len(led_bar_fixtures)} LED Bar fixtures")

if led_bar_fixtures:
    fixture = led_bar_fixtures[0]
    print(f"\n✓ First LED Bar: {fixture.get('label')}")
    print(f"  - profile_id: {fixture.get('profile_id')}")
    print(f"  - location_x: {fixture.get('location_x')}")
    print(f"  - location_y: {fixture.get('location_y')}")
    print(f"  - visual_width: {fixture.get('visual_width')}")
    print(f"  - visual_height: {fixture.get('visual_height')}")

# Now test if LightingProject.from_dict() loads it correctly
print("\n[3] Testing LightingProject.from_dict() loading...")
try:
    from lighting_designer.models import LightingProject
    
    project_data['name'] = 'Test'
    project = LightingProject.from_dict(project_data)
    
    print(f"✓ LightingProject loaded successfully")
    print(f"  - Fixtures: {len(project.fixtures)}")
    print(f"  - Groups: {len(project.groups)}")
    
    # Find LED Bar fixture
    led_bar_fix = None
    for fix in project.fixtures:
        if "LED Bar" in fix.label:
            led_bar_fix = fix
            break
    
    if led_bar_fix:
        print(f"\n✓ LED Bar fixture loaded: {led_bar_fix.label}")
        print(f"  - profile.name: {led_bar_fix.profile.name}")
        print(f"  - profile.is_pixel_fixture: {led_bar_fix.profile.is_pixel_fixture}")
        print(f"  - profile.pixel_rows: {led_bar_fix.profile.pixel_rows}")
        print(f"  - profile.pixel_columns: {led_bar_fix.profile.pixel_columns}")
        print(f"  - profile.pixel_channel_table length: {len(led_bar_fix.profile.pixel_channel_table)}")
        print(f"  - fixture.visual_width: {led_bar_fix.visual_width}")
        print(f"  - fixture.visual_height: {led_bar_fix.visual_height}")
        
        # Test get_pixel_canvas_positions
        from lighting_designer.effect_engine import get_pixel_canvas_positions
        pixels = get_pixel_canvas_positions(led_bar_fix)
        print(f"\n✓ get_pixel_canvas_positions() returned {len(pixels)} pixels")
        if pixels:
            first_p = pixels[0]
            last_p = pixels[-1]
            print(f"  - First pixel: col={first_p.get('col')}, row={first_p.get('row')}, canvas_x={first_p.get('canvas_x'):.3f}, canvas_y={first_p.get('canvas_y'):.3f}")
            print(f"  - Last pixel: col={last_p.get('col')}, row={last_p.get('row')}, canvas_x={last_p.get('canvas_x'):.3f}, canvas_y={last_p.get('canvas_y'):.3f}")
            
            # Calculate spread
            x_spread = max(p['canvas_x'] for p in pixels) - min(p['canvas_x'] for p in pixels)
            y_spread = max(p['canvas_y'] for p in pixels) - min(p['canvas_y'] for p in pixels)
            print(f"  - X spread: {x_spread:.3f}")
            print(f"  - Y spread: {y_spread:.3f}")
    else:
        print(f"✗ LED Bar fixture NOT loaded from project!")
        print(f"  Fixtures: {[f.label for f in project.fixtures[:5]]}")
        
except Exception as e:
    print(f"✗ Error: {e}")
    import traceback
    traceback.print_exc()

print("\n" + "=" * 80)
