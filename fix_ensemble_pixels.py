#!/usr/bin/env python3
"""Replace ensemble pixel calls to use all fixtures."""

with open('lighting_designer/effect_engine.py', 'r', encoding='utf-8') as f:
    content = f.read()

# Replace the pattern
old_pattern = "_get_unified_pixel_canvas(cats['pixels'])"
new_pattern = '_get_all_ensemble_pixels(fixtures)'

count = content.count(old_pattern)
print(f'Found {count} instances to replace')

new_content = content.replace(old_pattern, new_pattern)

with open('lighting_designer/effect_engine.py', 'w', encoding='utf-8') as f:
    f.write(new_content)

print('Done!')
