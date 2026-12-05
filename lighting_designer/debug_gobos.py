"""Debug script to check gobo channels in loaded project."""
import sys
sys.path.insert(0, '.')

from PyQt6.QtWidgets import QApplication
from models import LightingProject as Project

app = QApplication(sys.argv)

# Try to load project
project = Project(name="debug")
# Find any json files
import os
for f in os.listdir('.'):
    if f.endswith('.json') and 'project' in f.lower():
        print(f"Found project file: {f}")

# Check what's in the project
print(f"Project has {len(project.groups)} groups")

# If empty, let's look for recent files in settings
import json
settings_path = os.path.expanduser("~/.lighting_designer_settings.json")
if os.path.exists(settings_path):
    with open(settings_path, 'r') as f:
        settings = json.load(f)
    print(f"Recent files: {settings.get('recent_files', [])}")
    recent = settings.get('recent_files', [])
    if recent:
        # Try loading first recent file
        recent_file = recent[0]
        if os.path.exists(recent_file):
            print(f"\nLoading: {recent_file}")
            project.load_from_file(recent_file)
            print(f"Loaded {len(project.groups)} groups")
            
            for group in project.groups:
                print(f"\nGroup: {group.name}")
                for fixture in group.fixtures:
                    print(f"  Fixture: {fixture.label} mode_name={fixture.mode_name}")
                    mode = fixture.mode
                    print(f"    fixture.mode = {mode}")
                    if mode:
                        print(f"    Mode has {len(mode.channels)} channels:")
                        for ch in mode.channels:
                            print(f"      - {ch.name}: type={ch.type} gobo_slots={ch.gobo_slots}")
                            if ch.type == "gobo":
                                print(f"        *** FOUND GOBO CHANNEL ***")
                    else:
                        # Check profile directly
                        print(f"    No mode found. profile={fixture.profile}")
                        if fixture.profile:
                            print(f"    Profile modes: {[m.name for m in fixture.profile.modes]}")
