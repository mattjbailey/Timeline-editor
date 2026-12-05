"""Quick test: verify preset survives to_dict -> from_dict round-trip."""
import sys, os
sys.path.insert(0, os.path.dirname(__file__))
from lighting_designer.models import LightingProject, EffectPreset

proj = LightingProject(name='Test')
p = EffectPreset(id='test-1', name='TestPreset', effect_type='static', color='#ff0000')
proj.presets.append(p)
print(f"Before delete: {len(proj.presets)} presets, id={p.id}")

# Simulate the undo flow
snap = proj.to_dict()
num_in_snap = len(snap.get('presets', []))
print(f"Snapshot has {num_in_snap} presets")

# Delete
proj.presets.pop(0)
print(f"After delete: {len(proj.presets)} presets")

# Restore from snapshot (simulating _undo -> _restore_project_snapshot)
proj2 = LightingProject.from_dict(snap)
print(f"After restore: {len(proj2.presets)} presets")
if proj2.presets:
    print(f"  Restored preset name: {proj2.presets[0].name}")
    print("ROUND-TRIP OK")
else:
    print("ROUND-TRIP FAILED - no presets after restore!")
