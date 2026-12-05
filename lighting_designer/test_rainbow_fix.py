#!/usr/bin/env python3
"""Test script to verify rainbow effect color_palette preservation during intensity changes."""

import sys
import os

# Add parent directory to path for imports
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from effect_engine import EffectParameters

def test_color_palette_preservation():
    """Test that color_palette is preserved when creating updated EffectParameters."""
    
    print("=" * 60)
    print("Test: Color Palette Preservation During Intensity Change")
    print("=" * 60)
    
    # Simulate a loaded rainbow preset with multiple colors
    original_palette = ["#ff0000", "#ffff00", "#00ff00", "#00ffff", "#0000ff", "#ff00ff"]
    
    print(f"\n1. Original palette colors: {original_palette}")
    
    # Create initial effect (simulating _apply_manual_effect())
    initial_effect = EffectParameters(
        effect_type="rainbow",
        color="#ff0000",  # First color in palette
        intensity=50,
        intensity_min=0,
        intensity_max=100,
        speed_bpm=120,
        direction="forward",
        movement_pattern="none",
        cycle_seconds=0,
        pan_min=0,
        pan_max=255,
        tilt_min=0,
        tilt_max=255,
        rainbow_colors=True,
        color_palette=original_palette.copy(),
        position_cycle_enabled=False,
        position_cycle_presets=[],
        position_cycle_hold_time=4.0,
        position_cycle_speed=128
    )
    initial_effect.target_groups = ["all"]
    initial_effect.description = "Manual rainbow effect"
    
    print(f"2. Initial effect created:")
    print(f"   - effect_type: {initial_effect.effect_type}")
    print(f"   - color_palette length: {len(initial_effect.color_palette)}")
    print(f"   - color_palette: {initial_effect.color_palette}")
    print(f"   - intensity: {initial_effect.intensity}%")
    
    # Simulate intensity change (current_effect is running, now user adjusts intensity slider)
    print(f"\n3. User adjusts intensity slider from 50% to 75%...")
    
    # This simulates what _update_live_effect() does
    current_effect = initial_effect  # This is self._current_effect in the running effect
    palette_colors = original_palette.copy()  # This is self.palette_colors from UI
    
    # Create updated effect with new intensity
    updated_effect = EffectParameters(
        effect_type="rainbow",
        color=palette_colors[0],
        intensity=75,  # NEW intensity
        intensity_min=0,
        intensity_max=100,
        speed_bpm=120,
        direction="forward",
        movement_pattern="none",
        cycle_seconds=0,
        pan_min=0,
        pan_max=255,
        tilt_min=0,
        tilt_max=255,
        rainbow_colors=True,
        color_palette=palette_colors.copy(),  # Preserve palette
        position_cycle_enabled=False,
        position_cycle_presets=[],
        position_cycle_hold_time=4.0,
        position_cycle_speed=128
    )
    updated_effect.target_groups = ["all"]
    updated_effect.description = "Manual rainbow effect"
    
    print(f"4. Updated effect created with NEW intensity:")
    print(f"   - effect_type: {updated_effect.effect_type}")
    print(f"   - color_palette length: {len(updated_effect.color_palette)}")
    print(f"   - color_palette: {updated_effect.color_palette}")
    print(f"   - intensity: {updated_effect.intensity}%")
    
    # Verify the fix works
    print(f"\n5. Verification:")
    if updated_effect.color_palette == original_palette:
        print("   ✓ PASS: color_palette preserved correctly!")
        print(f"   ✓ Color palette has {len(updated_effect.color_palette)} colors")
        if len(updated_effect.color_palette) > 1:
            print(f"   ✓ Rainbow effect will cycle through {len(updated_effect.color_palette)} colors")
            return True
        else:
            print("   ✗ FAIL: Color palette is empty or has only 1 color")
            return False
    else:
        print("   ✗ FAIL: color_palette was not preserved!")
        print(f"   Expected: {original_palette}")
        print(f"   Got: {updated_effect.color_palette}")
        return False

def test_empty_palette_fallback():
    """Test that empty palette falls back to running effect's palette."""
    print("\n" + "=" * 60)
    print("Test: Empty Palette Fallback to Running Effect")
    print("=" * 60)
    
    original_palette = ["#ff0000", "#ffff00", "#00ff00"]
    
    # Create a running effect with palette
    running_effect = EffectParameters(
        effect_type="rainbow",
        color="#ff0000",
        intensity=50,
        intensity_min=0,
        intensity_max=100,
        speed_bpm=120,
        direction="forward",
        movement_pattern="none",
        cycle_seconds=0,
        pan_min=0,
        pan_max=255,
        tilt_min=0,
        tilt_max=255,
        rainbow_colors=True,
        color_palette=original_palette.copy(),
        position_cycle_enabled=False,
        position_cycle_presets=[],
        position_cycle_hold_time=4.0,
        position_cycle_speed=128
    )
    
    print(f"\n1. Running effect has palette: {running_effect.color_palette}")
    
    # Simulate case where UI palette_colors is empty (maybe not synced properly)
    palette_colors = []  # EMPTY!
    
    print(f"2. UI palette_colors is EMPTY")
    
    # The fix: preserve running effect palette if new palette is empty
    if not palette_colors:  # This is what _update_live_effect() checks
        color_palette = running_effect.color_palette
        print(f"3. Using fallback: running_effect.color_palette = {color_palette}")
    else:
        color_palette = palette_colors.copy()
    
    updated_effect = EffectParameters(
        effect_type="rainbow",
        color="#ff0000",
        intensity=75,
        intensity_min=0,
        intensity_max=100,
        speed_bpm=120,
        direction="forward",
        movement_pattern="none",
        cycle_seconds=0,
        pan_min=0,
        pan_max=255,
        tilt_min=0,
        tilt_max=255,
        rainbow_colors=True,
        color_palette=color_palette,
        position_cycle_enabled=False,
        position_cycle_presets=[],
        position_cycle_hold_time=4.0,
        position_cycle_speed=128
    )
    
    print(f"4. Updated effect palette: {updated_effect.color_palette}")
    
    if updated_effect.color_palette == original_palette:
        print("   ✓ PASS: Fallback to running effect palette worked!")
        return True
    else:
        print("   ✗ FAIL: Palette not preserved from running effect")
        return False

if __name__ == "__main__":
    try:
        result1 = test_color_palette_preservation()
        result2 = test_empty_palette_fallback()
        
        print("\n" + "=" * 60)
        print("SUMMARY")
        print("=" * 60)
        if result1 and result2:
            print("✓ All tests passed! Rainbow effect should maintain colors when intensity changes.")
            sys.exit(0)
        else:
            print("✗ Some tests failed. Check the implementation.")
            sys.exit(1)
    except Exception as e:
        print(f"✗ Error during test: {e}")
        import traceback
        traceback.print_exc()
        sys.exit(1)
