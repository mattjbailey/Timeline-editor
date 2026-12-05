"""Test prog fader override feature compiles and methods exist."""
import sys, os
os.environ['QT_QPA_PLATFORM'] = 'offscreen'
sys.argv = ['main']

from PyQt6.QtWidgets import QApplication
app = QApplication(sys.argv)

from lighting_designer.gui import LightingDesignerWindow

for m in ['_toggle_prog_fader_override',
          '_resolve_fader_preset_fixture_ids',
          '_update_prog_fader_override_indicator',
          '_toggle_group_fader_override',
          '_update_group_fader_override_indicator']:
    assert hasattr(LightingDesignerWindow, m), f'Missing: {m}'
    print(f'  {m}: OK')

print('\nAll prog fader override methods present!')
