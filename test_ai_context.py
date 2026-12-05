import json
import sys
sys.path.insert(0, 'c:/app/lighting_designer')
from models import LightingProject

proj = LightingProject.load('c:/app/ClubMateo.lighting')
context = proj.get_ai_context()

print('=== AI Context for Moving Heads ===')
for cat, data in context['categories'].items():
    if 'Moving' in cat:
        print(f'Category: {cat}')
        for f in data['fixtures'][:1]:
            print(f'  Fixture: {f["name"]}')
            for ch in f.get('channels', []):
                if 'colors' in ch:
                    print(f'  Color wheel colors: {ch["colors"]}')
