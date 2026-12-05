"""Test: verify execute page preset_ids are properly copied in snapshot."""
import sys, os
sys.path.insert(0, os.path.dirname(__file__))
from lighting_designer.models import LightingProject, EffectPreset, ExecutePage

proj = LightingProject(name='Test')
p = EffectPreset(id='test-1', name='TestPreset', effect_type='static')
proj.presets.append(p)
page = ExecutePage(id='page-1', name='Page 1', preset_ids=[p.id])
proj.execute_pages.append(page)

# Take snapshot BEFORE delete
snap = proj.to_dict()
snap_ids = snap["execute_pages"][0]["preset_ids"]
print(f"Snapshot page preset_ids: {snap_ids}")

# Now delete (simulating _delete_execute_preset)
proj.presets.remove(p)
for pg in proj.execute_pages:
    if p.id in pg.preset_ids:
        pg.preset_ids.remove(p.id)

print(f"After delete, page preset_ids: {proj.execute_pages[0].preset_ids}")
print(f"Snapshot page preset_ids after mutation: {snap_ids}")

# Restore
proj2 = LightingProject.from_dict(snap)
restored_ids = proj2.execute_pages[0].preset_ids
print(f"Restored presets: {len(proj2.presets)}, page ids: {restored_ids}")

if proj2.presets and restored_ids:
    print("FIX WORKS!")
else:
    print("STILL BROKEN")
