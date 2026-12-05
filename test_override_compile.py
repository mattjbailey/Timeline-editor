"""Quick compile + method existence check for override fader feature."""
import sys, os
os.environ['QT_QPA_PLATFORM'] = 'offscreen'
sys.argv = ['main']

from PyQt6.QtWidgets import QApplication
app = QApplication(sys.argv)

from lighting_designer.effect_engine import EffectEngine
print('EffectEngine imported OK')

for m in ['set_override_fixtures', 'release_override_fixtures',
          'is_fixture_overridden', 'get_non_overridden_fixtures',
          'clear_all_overrides']:
    assert hasattr(EffectEngine, m), f'Missing: {m}'
    print(f'  {m}: OK')

from lighting_designer.gui import LightingDesignerWindow
print('LightingDesignerWindow imported OK')

for m in ['_toggle_group_fader_override',
          '_update_group_fader_override_indicator']:
    assert hasattr(LightingDesignerWindow, m), f'Missing: {m}'
    print(f'  {m}: OK')

print('\nAll imports and method checks passed!')
