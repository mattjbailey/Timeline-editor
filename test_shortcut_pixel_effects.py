"""Offline regression tests for shortcut pages and spatial pixel looks."""

import os
import unittest
from types import SimpleNamespace
from unittest.mock import Mock, patch

os.environ.setdefault('QT_QPA_PLATFORM', 'offscreen')

from PyQt6.QtWidgets import QApplication, QMainWindow, QPushButton, QTabWidget, QWidget
from PyQt6.QtCore import Qt
from lighting_designer.effect_engine import ActiveEffect, EffectEngine, EffectParameters
from lighting_designer.gui import LightingDesignerWindow
from lighting_designer.models import EffectLayer, LightingProject
from lighting_designer.visualizer_engine import VisualizerEngine
from lighting_designer.visualizer_effects import VisualEffectParams
from PyQt6.QtGui import QImage
from lighting_designer.pixel_show_effects import PIXEL_SHOW_EFFECTS, sample_pixel_show
from lighting_designer.song_timeline import SongTimelineClip, _TimelineCanvas, _PresetListWidget, _clip_blend_mode, _fire_clip, _stop_clip


class ShortcutPixelTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.app = QApplication.instance() or QApplication([])

    def test_page_replacement_and_off(self):
        engine = SimpleNamespace(_running=False, _active_effects={}, _execute_mode=False,
                                 start_effect_htp=Mock(), stop_effect_htp=Mock())
        gui = SimpleNamespace(effect_engine=engine,
                              _stop_default_look_if_active=Mock(),
                              _release_overlay_claims_for_effect=Mock(),
                              _build_effect_from_preset=lambda preset: EffectParameters(),
                              _update_execute_button_selection=Mock(),
                      _start_gui_blink=Mock(), _sync_refine_controls_from_effect=Mock(),
                      _stop_create_preview_for_shortcut=Mock())
        gui._stop_shortcut_page = lambda page: LightingDesignerWindow._stop_shortcut_page(gui, page)
        for page, preset_id in [('left', 'one'), ('right', 'two'), ('left', 'three')]:
            preset = SimpleNamespace(id=preset_id, layers=[])
            LightingDesignerWindow._play_shortcut_page(gui, preset, page)
        self.assertEqual(gui._shortcut_page_states['right']['preset_id'], 'two')
        self.assertEqual(gui._shortcut_page_states['left']['preset_id'], 'three')
        engine.stop_effect_htp.assert_called_once_with('shortcut:left:preset', skip_blackout=True)
        gui._stop_shortcut_page('left')
        self.assertEqual(list(gui._shortcut_page_states), ['right'])
        self.assertTrue(engine._execute_mode)

    def test_shortcut_releases_create_preview_but_preserves_other_tabs(self):
        engine = SimpleNamespace(_running=True, _fader_level=0.7,
                                 _active_effects={'preview': object(), 'shortcut:other:preset': object()},
                                 _thread=SimpleNamespace(is_alive=lambda: True))
        stopped = []
        def stop_layer(effect_id, **kwargs):
            stopped.append(effect_id)
            engine._active_effects.pop(effect_id)
        engine.stop_effect_htp = stop_layer
        engine.stop_effect = Mock()
        timer = Mock()
        gui = SimpleNamespace(effect_engine=engine, _layer_preview_timer=timer,
                              _effect_layers=[SimpleNamespace(id='preview')])
        LightingDesignerWindow._stop_create_preview_for_shortcut(gui)
        self.assertEqual(stopped, ['preview'])
        self.assertIn('shortcut:other:preset', engine._active_effects)
        engine.stop_effect.assert_called_once_with(blackout=False, send_home=False)
        timer.stop.assert_called_once()
        self.assertFalse(gui._shortcut_page_stopping)

    def test_preset_switch_reaches_mixer_without_off(self):
        writes = {}
        engine = EffectEngine.__new__(EffectEngine)
        engine.artnet = SimpleNamespace(get_universe=lambda uni: SimpleNamespace(
            set_channel=lambda address, value: writes.update({(uni, address): value})))
        engine.project = SimpleNamespace(fixtures=[])
        engine._override_dmx_values = {}
        engine._override_fixtures = {}
        engine._group_intensities = {}
        engine._fixture_type_caps = {}
        engine._check_overlay_channel = lambda uni, address: False
        engine._stop_merge_loop = Mock()
        engine._on_effect_state_change = None
        engine._running = True
        engine._thread = None
        preview_params = EffectParameters(color='#ff0000', stack_order=0)
        preview = ActiveEffect('preview', preview_params)
        preview.dmx_buffer = {(1, 1): (255, 'red'), (1, 2): (0, 'green')}
        previous = ActiveEffect('shortcut:left:preset', EffectParameters())
        previous.dmx_buffer = {(1, 1): (0, 'red'), (1, 2): (255, 'green')}
        other = ActiveEffect('shortcut:right:preset', EffectParameters())
        other.dmx_buffer = {(2, 1): (200, 'white')}
        engine._active_effects = {active.preset_id: active for active in (preview, previous, other)}
        engine._merge_and_output()
        self.assertEqual(writes[(1, 1)], 255)
        def start(effect_id, params):
            active = ActiveEffect(effect_id, params)
            active.dmx_buffer = {(1, 1): (0, 'red'), (1, 2): (255, 'green')}
            engine._active_effects[effect_id] = active
        engine.start_effect_htp = start
        gui = SimpleNamespace(effect_engine=engine, _effect_layers=[SimpleNamespace(id='preview')],
                              _shortcut_page_states={
                                  'left': {'preset_id': 'old', 'effect_ids': ['shortcut:left:preset']},
                                  'right': {'preset_id': 'other', 'effect_ids': ['shortcut:right:preset']}},
                              _stop_default_look_if_active=Mock(), _release_overlay_claims_for_effect=Mock(),
                              _build_effect_from_preset=lambda preset: EffectParameters(color='#00ff00'),
                              _update_execute_button_selection=Mock(), _start_gui_blink=Mock(),
                              _sync_refine_controls_from_effect=Mock())
        gui._stop_create_preview_for_shortcut = lambda: LightingDesignerWindow._stop_create_preview_for_shortcut(gui)
        gui._stop_shortcut_page = lambda page: LightingDesignerWindow._stop_shortcut_page(gui, page)
        LightingDesignerWindow._play_shortcut_page(gui, SimpleNamespace(id='new', layers=[]), 'left')
        engine._merge_and_output()
        self.assertEqual(writes[(1, 1)], 0)
        self.assertEqual(writes[(1, 2)], 255)
        self.assertEqual(writes[(2, 1)], 200)
        self.assertNotIn('preview', engine._active_effects)

    def test_refine_update_does_not_start_competing_legacy_renderer(self):
        engine = EffectEngine.__new__(EffectEngine)
        original = EffectParameters(effect_type='static', target_groups=['old'],
                                    layer_type='color', stack_order=2, phase_offset=90)
        active = ActiveEffect('shortcut:left:preset', original)
        engine._active_effects = {active.preset_id: active}
        engine._running = True
        engine._current_effect = original
        engine._thread = None
        callback = Mock()
        engine._on_effect_state_change = callback
        engine.start_effect = Mock()
        engine.stop_effect_htp = Mock()
        engine.start_effect_htp = Mock()
        updated = EffectParameters(effect_type='pulse', target_groups=['new'])
        engine.update_effect(updated)
        engine.start_effect.assert_not_called()
        engine.stop_effect_htp.assert_called_once_with(active.preset_id, skip_blackout=True)
        engine.start_effect_htp.assert_called_once()
        self.assertIs(engine._on_effect_state_change, callback)
        self.assertEqual((updated.layer_type, updated.stack_order, updated.phase_offset), ('color', 2, 90))

    def test_static_refine_update_writes_only_mixer_buffer(self):
        engine = EffectEngine.__new__(EffectEngine)
        original = EffectParameters(effect_type='static', color='#ff0000')
        active = ActiveEffect('shortcut:left:preset', original)
        engine._active_effects = {active.preset_id: active}
        engine._current_effect = original
        engine._running = True
        engine.apply_static = Mock()
        engine.get_target_fixtures = Mock(return_value=[])
        engine._apply_effect_to_buffer = Mock()
        updated = EffectParameters(effect_type='static', color='#00ff00')
        engine.update_effect(updated)
        engine.apply_static.assert_not_called()
        engine._apply_effect_to_buffer.assert_called_once_with(active, [])
        self.assertIs(active.effect, updated)

    def test_saved_stack_keeps_priority_and_intensity_animation(self):
        engine = SimpleNamespace(_running=False, _active_effects={}, start_effect_htp=Mock())
        gui = SimpleNamespace(effect_engine=engine, _stop_create_preview_for_shortcut=Mock(),
                              _stop_default_look_if_active=Mock(), _release_overlay_claims_for_effect=Mock(),
                              _stop_shortcut_page=Mock(), _update_execute_button_selection=Mock(),
                              _start_gui_blink=Mock(), _sync_refine_controls_from_effect=Mock())
        layers = [EffectLayer('color', layer_type='color'),
                  EffectLayer('intensity', layer_type='intensity', intensity_min=20, intensity_max=80)]
        preset = SimpleNamespace(id='stack', layers=[layer.to_dict() for layer in layers])
        LightingDesignerWindow._play_shortcut_page(gui, preset, 'left')
        params = [call.args[1] for call in engine.start_effect_htp.call_args_list]
        self.assertEqual([effect.stack_order for effect in params], [0, 1])
        self.assertEqual(params[1].effect_type, 'pulse')

    def test_layer_timing_round_trip_and_legacy_defaults(self):
        layer = EffectLayer('timing', cycle_seconds=3.5, phase_offset=180)
        restored = EffectLayer.from_dict(layer.to_dict())
        params = EffectParameters.from_dict(vars(restored.to_effect_params()))
        self.assertEqual(params.cycle_seconds, 3.5)
        self.assertEqual(params.phase_offset, 180)
        legacy = EffectLayer.from_dict({'id': 'legacy'})
        self.assertEqual(legacy.phase_offset, 0)
        self.assertEqual(legacy.cycle_seconds, 0)

    def test_layer_editor_displays_saved_timing_without_persistence(self):
        class IsolatedWindow(LightingDesignerWindow):
            def __init__(self):
                QMainWindow.__init__(self)
                self.project = LightingProject('UI smoke')
                self.app_settings = {}

            def closeEvent(self, event):
                event.accept()

            def _save_app_settings(self):
                raise AssertionError('UI tests must not write application settings')

        window = IsolatedWindow()
        widget = window._create_layer_stack_tab()
        layer = EffectLayer(id='timing', cycle_seconds=2.5, phase_offset=90)
        window._effect_layers = [layer]
        window._layer_list.addItem('Timing')
        window._layer_list.setCurrentRow(0)
        widget.resize(900, 700)
        widget.show()
        self.app.processEvents()
        self.assertEqual(window._layer_cycle_spin.value(), 2.5)
        self.assertEqual(window._layer_phase_spin.value(), 90)
        self.assertTrue(window._layer_cycle_spin.isVisible())
        self.assertTrue(window._layer_phase_spin.isVisible())
        widget.close()
        window.close()

    def test_htp_cycle_duration_and_phase_offset(self):
        for cycle, offset, expected in [(5, 0, 0.05), (20, 0, 0.0125),
                                        (5, 90, 0.3), (0, 0, 0.025)]:
            with self.subTest(cycle=cycle, offset=offset):
                engine = EffectEngine.__new__(EffectEngine)
                engine._paused = False
                engine._global_speed_multiplier = 1.0
                engine._fixture_has_pan_tilt = lambda fixture: False
                engine._capture_current_pan_tilt = lambda fixtures: {}
                engine._apply_effect_to_buffer = Mock()
                active = ActiveEffect('timing', EffectParameters(
                    effect_type='static', movement_pattern='circle', speed_bpm=60,
                    cycle_seconds=cycle, phase_offset=offset))
                active.stop_event = Mock()
                active.stop_event.is_set.side_effect = [False, True]
                with patch('lighting_designer.effect_engine.time.time', side_effect=[1000, 1000, 1000.25]), \
                        patch('lighting_designer.effect_engine.time.sleep'):
                    engine._run_htp_effect_loop(active, [])
                self.assertAlmostEqual(engine._apply_effect_to_buffer.call_args.args[2], expected)

    def test_strobe_uses_custom_layer_timing(self):
        mode = SimpleNamespace(channels=[SimpleNamespace(type='white')])
        fixture = SimpleNamespace(profile=SimpleNamespace(get_mode=lambda name: mode),
                                  mode_name='white', universe=1, address=1)
        engine = EffectEngine.__new__(EffectEngine)
        engine._global_speed_multiplier = 1.0
        engine._fader_level = 1.0
        for cycle, offset, expected in [(0, 0, 0), (2, 0, 255), (0, 180, 255)]:
            buffer = {}
            effect = EffectParameters(effect_type='strobe', speed_bpm=60,
                                      cycle_seconds=cycle, phase_offset=offset)
            with patch('lighting_designer.effect_engine.time.time', return_value=1000.8):
                engine._buffer_strobe(buffer, [fixture], effect, 0.2, 1000)
            self.assertEqual(buffer[(1, 1)][0], expected)

    def test_ndi_creation_preserves_runtime_and_retries_failed_binding(self):
        from lighting_designer import ndi_sender
        dll = SimpleNamespace(NDIlib_initialize=Mock(return_value=True), NDIlib_destroy=Mock(),
                              NDIlib_send_create_v2=Mock(side_effect=[None, 123]),
                              NDIlib_send_send_video_v2=Mock(), NDIlib_send_destroy=Mock())
        with patch.object(ndi_sender, '_ndi_dll', dll), \
                patch.object(ndi_sender, 'NDI_AVAILABLE', True), patch.dict(os.environ):
            sender = ndi_sender.NDISender(source_name='Test', bind_ip='192.0.2.50')
            self.assertTrue(sender.is_active)
            self.assertEqual(sender._bind_ip, '')
            self.assertNotIn('NDILIB_BIND_IP', os.environ)
            self.assertEqual(dll.NDIlib_send_create_v2.call_count, 2)
            dll.NDIlib_destroy.assert_not_called()
            sender.destroy()
            dll.NDIlib_send_destroy.assert_called_once_with(123)
            dll.NDIlib_destroy.assert_not_called()

    def test_off_only_clears_orphaned_channels(self):
        writes = {}
        engine = EffectEngine.__new__(EffectEngine)
        engine.artnet = SimpleNamespace(get_universe=lambda uni: SimpleNamespace(
            set_channel=lambda address, value: writes.update({(uni, address): value})))
        engine.project = SimpleNamespace(fixtures=[])
        engine._check_overlay_channel = lambda uni, address: False
        engine._stop_merge_loop = Mock()
        engine._on_effect_state_change = None
        engine._send_to_home_positions = Mock()
        engine._merge_and_output = Mock()
        first = ActiveEffect('left', EffectParameters())
        first.dmx_buffer = {(1, 1): (255, 'white'), (1, 2): (255, 'white')}
        second = ActiveEffect('right', EffectParameters())
        second.dmx_buffer = {(1, 2): (128, 'white'), (2, 1): (255, 'white')}
        engine._active_effects = {'left': first, 'right': second}
        engine.stop_effect_htp('left', skip_blackout=True)
        self.assertEqual(writes, {(1, 1): 0})
        self.assertIn('right', engine._active_effects)
        engine.stop_effect_htp('right', skip_blackout=True)
        self.assertEqual(writes, {(1, 1): 0, (1, 2): 0, (2, 1): 0})
        engine._send_to_home_positions.assert_not_called()

    def test_timeline_color_blending_preserves_internal_layer_priority(self):
        for mode, expected in [('replace', 150), ('max', 150), ('add', 250)]:
            with self.subTest(mode=mode):
                writes = {}
                engine = EffectEngine.__new__(EffectEngine)
                engine._override_dmx_values = {}
                engine._override_fixtures = {}
                engine._group_intensities = {}
                engine._fixture_type_caps = {}
                engine._check_overlay_channel = lambda uni, address: False
                engine.artnet = SimpleNamespace(get_universe=lambda uni: SimpleNamespace(
                    set_channel=lambda address, value: writes.update({(uni, address): value})))
                top = ActiveEffect('top', EffectParameters(blend_group='clip-a', stack_order=0))
                bottom = ActiveEffect('bottom', EffectParameters(blend_group='clip-a', stack_order=1))
                second = ActiveEffect('second', EffectParameters(blend_group='clip-b', blend_mode=mode))
                top.start_time, bottom.start_time, second.start_time = 1, 1, 2
                top.dmx_buffer = {(1, 1): (150, 'red'), (1, 2): (80, 'pan')}
                bottom.dmx_buffer = {(1, 1): (255, 'red')}
                second.dmx_buffer = {(1, 1): (100, 'red'), (1, 2): (200, 'pan')}
                engine._active_effects = {active.preset_id: active for active in (top, bottom, second)}
                engine._merge_and_output()
                self.assertEqual(writes[(1, 1)], expected)
                self.assertEqual(writes[(1, 2)], 80)

    def test_timeline_blend_editor_updates_active_clip_and_respects_locks(self):
        window = QMainWindow()
        clip = SongTimelineClip.from_dict({'id': 'edit', 'preset_id': 'preset'})
        active = ActiveEffect('stl_prev_edit', EffectParameters(blend_group='stl_prev_edit'))
        window.gui = SimpleNamespace(effect_engine=SimpleNamespace(_active_effects={active.preset_id: active}))
        canvas = _TimelineCanvas(window)
        canvas.clips = [clip]
        canvas._selected_ids = {clip.id}
        canvas._selected_id = clip.id
        changed = Mock()
        canvas.changed.connect(changed)
        canvas._set_selected_blend('add')
        self.assertEqual(_clip_blend_mode(clip), 'add')
        self.assertEqual(active.effect.blend_mode, 'add')
        changed.assert_called_once()
        canvas._lane_states[0]['lock'] = True
        canvas._set_selected_blend('replace')
        self.assertEqual(_clip_blend_mode(clip), 'add')
        self.assertEqual(changed.call_count, 1)
        window.close()

    def test_timeline_add_blending_clamps_output(self):
        writes = {}
        engine = EffectEngine.__new__(EffectEngine)
        engine._override_dmx_values = {}
        engine._override_fixtures = {}
        engine._group_intensities = {}
        engine._fixture_type_caps = {}
        engine._check_overlay_channel = lambda uni, address: False
        engine.artnet = SimpleNamespace(get_universe=lambda uni: SimpleNamespace(
            set_channel=lambda address, value: writes.update({(uni, address): value})))
        first = ActiveEffect('first', EffectParameters(blend_mode='add', blend_group='a'))
        second = ActiveEffect('second', EffectParameters(blend_mode='add', blend_group='b'))
        first.dmx_buffer = {(1, 1): (200, 'red'), (1, 2): (0, 'blue')}
        second.dmx_buffer = {(1, 1): (200, 'red'), (1, 2): (100, 'blue')}
        engine._active_effects = {'first': first, 'second': second}
        engine._merge_and_output()
        self.assertEqual(writes[(1, 1)], 255)
        self.assertEqual(writes[(1, 2)], 100)

    def test_timeline_blend_defaults_round_trip_without_changing_old_clips(self):
        new_clip = SongTimelineClip.make('preset', 'New', 0)
        self.assertEqual(_clip_blend_mode(new_clip), 'max')
        self.assertEqual(_clip_blend_mode(SongTimelineClip.from_dict(new_clip.to_dict())), 'max')
        old_clip = SongTimelineClip.from_dict({'id': 'old', 'preset_id': 'preset'})
        self.assertEqual(_clip_blend_mode(old_clip), 'replace')

    def test_timeline_visual_effect_does_not_restart_song_audio(self):
        audio = Mock()
        song = SimpleNamespace(id='song')
        engine = SimpleNamespace(_timeline_visual_effects={}, _timeline_visual_only=False,
                                 _playing=True, _audio_player=audio, _active_item=song,
                                 _start_time=123.0, _render_timer=Mock())
        visual = SimpleNamespace(effect_type='plasma')
        with patch('lighting_designer.visualizer_engine.create_effect', return_value=Mock()):
            VisualizerEngine.start_timeline_visual_effect(engine, 'clip-a', visual)
        self.assertIs(engine._audio_player, audio)
        self.assertIs(engine._active_item, song)
        self.assertEqual(engine._start_time, 123.0)
        VisualizerEngine.stop_timeline_visual_effect(engine, 'clip-a')
        self.assertTrue(engine._playing)
        self.assertEqual(audio.mock_calls, [])
        engine._render_timer.stop.assert_not_called()

    def test_visual_timeline_clip_dispatch_and_seek_preserve_music(self):
        visual_engine = SimpleNamespace(start_timeline_visual_effect=Mock(),
                                        stop_timeline_visual_effect=Mock(), play=Mock(), stop=Mock())
        gui = SimpleNamespace(_viz_engine=visual_engine, effect_engine=Mock())
        clip = SongTimelineClip.make('visual_effect:plasma', 'Plasma', 4, length=8)
        _fire_clip(gui, clip, position=7)
        call = visual_engine.start_timeline_visual_effect.call_args
        self.assertEqual(call.args[0], f'stl_{clip.id}')
        self.assertEqual(call.args[1].effect_type, 'plasma')
        self.assertEqual(call.kwargs['offset'], 3)
        _stop_clip(gui, clip)
        visual_engine.stop_timeline_visual_effect.assert_called_once_with(f'stl_{clip.id}')
        visual_engine.play.assert_not_called()
        visual_engine.stop.assert_not_called()
        self.assertEqual(gui.effect_engine.mock_calls, [])

    def test_visual_effect_overlap_restores_previous_without_touching_audio(self):
        engine = SimpleNamespace(_timeline_visual_effects={}, _timeline_visual_only=False,
                                 _playing=True, _audio_player=Mock())
        first = SimpleNamespace(effect_type='plasma')
        second = SimpleNamespace(effect_type='gradient_sweep')
        with patch('lighting_designer.visualizer_engine.create_effect', return_value=Mock()):
            VisualizerEngine.start_timeline_visual_effect(engine, 'first', first)
            VisualizerEngine.start_timeline_visual_effect(engine, 'second', second)
        self.assertIs(next(reversed(engine._timeline_visual_effects.values()))[0], second)
        VisualizerEngine.stop_timeline_visual_effect(engine, 'second')
        self.assertIs(next(reversed(engine._timeline_visual_effects.values()))[0], first)
        self.assertEqual(engine._audio_player.mock_calls, [])

    def test_timeline_visual_effect_renders_real_frame(self):
        from lighting_designer.visualizer_engine import VisualizerItem
        engine = SimpleNamespace(_timeline_visual_effects={}, _timeline_visual_only=False,
                                 _playing=True, _active_effect=None, _effect_overlay_item=None,
                                 _active_item=None, _render_width=320, _render_height=180,
                                 spatial_mapper=SimpleNamespace(_fixtures=[]), _project_fixtures=[],
                                 _gpu_renderer=None, _EFFECT_CPU_MAX_W=1920, _EFFECT_CPU_MAX_H=1080)
        item = VisualizerItem(source_type='effect', effect_type='gradient_sweep',
                              effect_params=VisualEffectParams(colors=['#ff0000', '#00ff00']))
        engine._visual_effect_clocks = {}
        engine._effect_speed_multiplier = 1.0
        engine._fader_speed_multiplier = 1.0
        engine._visual_effect_time = lambda effect, elapsed: VisualizerEngine._visual_effect_time(engine, effect, elapsed)
        VisualizerEngine.start_timeline_visual_effect(engine, 'clip', item, offset=1)
        frame = VisualizerEngine._render_effect(engine, 0)
        self.assertFalse(frame.isNull())
        self.assertEqual((frame.width(), frame.height()), (320, 180))
        self.assertTrue(any(frame.pixelColor(x, 90).red() > 0 or frame.pixelColor(x, 90).green() > 0
                            for x in (20, 100, 200, 300)))

    def test_generated_visual_speed_changes_preserve_phase(self):
        engine = SimpleNamespace(_visual_effect_clocks={}, _effect_speed_multiplier=1.0,
                                 _fader_speed_multiplier=1.0)
        effect = object()
        clock = lambda elapsed: VisualizerEngine._visual_effect_time(engine, effect, elapsed)
        self.assertEqual(clock(10), 10)
        engine._effect_speed_multiplier = 2.0
        self.assertEqual(clock(10), 10)
        self.assertEqual(clock(11), 12)
        engine._fader_speed_multiplier = 0.5
        self.assertEqual(clock(12), 13)

    def test_timeline_preset_lists_use_execute_page_membership(self):
        first = SimpleNamespace(id='preset-a', name='Red Chase', color='#ff0000')
        second = SimpleNamespace(id='preset-b', name='Blue Pulse', color='#0000ff')
        project = SimpleNamespace(
            presets=[first, second],
            execute_pages=[SimpleNamespace(id='page-a', name='Warm Page', preset_ids=['preset-a']),
                           SimpleNamespace(id='page-b', name='Cool Page', preset_ids=['preset-b'])],
            fixture_sequences=[], shortcut_pages=[])
        gui = SimpleNamespace(project=project)
        page_a = _PresetListWidget(gui)
        page_a.refresh('', 'page-a')
        ids_a = [page_a.item(i).data(Qt.ItemDataRole.UserRole) for i in range(page_a.count())]
        self.assertIn('preset-a', ids_a)
        self.assertNotIn('preset-b', ids_a)
        page_b = _PresetListWidget(gui)
        page_b.refresh('', 'page-b')
        ids_b = [page_b.item(i).data(Qt.ItemDataRole.UserRole) for i in range(page_b.count())]
        self.assertIn('preset-b', ids_b)
        self.assertNotIn('preset-a', ids_b)
        video = _PresetListWidget(gui)
        video.refresh('', '__video_effects__')
        video_ids = [video.item(i).data(Qt.ItemDataRole.UserRole) for i in range(video.count())]
        self.assertTrue(any(str(pid).startswith('visual_effect:') for pid in video_ids))
        self.assertFalse(any(pid in ('preset-a', 'preset-b') for pid in video_ids))
        page_a.close(); page_b.close(); video.close()

    def test_timeline_editor_builds_one_tab_per_execute_page(self):
        project = SimpleNamespace(
            presets=[SimpleNamespace(id='preset-a', name='Red Chase', color='#ff0000')],
            execute_pages=[SimpleNamespace(id='page-a', name='Warm Page', preset_ids=['preset-a']),
                           SimpleNamespace(id='page-b', name='Cool Page', preset_ids=[])],
            fixture_sequences=[], shortcut_pages=[])
        gui = SimpleNamespace(project=project)
        parent = QWidget()
        gui._get_active_window = lambda: parent
        item = SimpleNamespace(name='Test Song', id='test-song', duration=60,
                               video_path='', source_type='audio', volume=100,
                               loop=False, trim_start=0, trim_end=0)
        from lighting_designer.song_timeline import SongTimelineEditor
        with patch.object(SongTimelineEditor, '_load_waveform_async', return_value=None):
            editor = SongTimelineEditor(gui, item, parent=parent)
        tab_names = [editor.page_tabs.tabText(i) for i in range(editor.page_tabs.count())]
        self.assertIn('Warm Page', tab_names)
        self.assertIn('Cool Page', tab_names)
        self.assertIn('Video Effects', tab_names)
        self.assertIn('Triggers', tab_names)
        self.assertIn('All', tab_names)
        editor.close()

    def test_video_effect_library_is_draggable_and_round_trips(self):
        library = _PresetListWidget(SimpleNamespace(project=LightingProject('Library')))
        entries = [library.item(index) for index in range(library.count())]
        visuals = [entry for entry in entries if str(entry.data(Qt.ItemDataRole.UserRole)).startswith('visual_effect:')]
        self.assertGreater(len(visuals), 20)
        self.assertTrue(all(entry.flags() & Qt.ItemFlag.ItemIsDragEnabled for entry in visuals))
        entry = visuals[0]
        clip = SongTimelineClip.make(entry.data(Qt.ItemDataRole.UserRole), entry.data(Qt.ItemDataRole.UserRole + 1), 4)
        restored = SongTimelineClip.from_dict(clip.to_dict())
        self.assertEqual(restored.preset_id, clip.preset_id)
        library.close()

    def test_youtube_format_selection_split_and_combined_streams(self):
        from lighting_designer.visualizer_tab import _youtube_download_options
        try:
            from yt_dlp import YoutubeDL
        except ImportError:
            self.skipTest('yt-dlp is not installed')
        options = _youtube_download_options('downloads', Mock())
        self.assertTrue(os.path.isfile(options['ffmpeg_location']))
        self.assertTrue(options['noplaylist'])
        cases = [
            ([{'format_id': '137', 'ext': 'mp4', 'height': 1080, 'vcodec': 'avc1', 'acodec': 'none'},
              {'format_id': '140', 'ext': 'm4a', 'vcodec': 'none', 'acodec': 'mp4a'}], 2),
            ([{'format_id': '248', 'ext': 'webm', 'height': 1080, 'vcodec': 'vp9', 'acodec': 'none'},
              {'format_id': '251', 'ext': 'webm', 'vcodec': 'none', 'acodec': 'opus'}], 2),
            ([{'format_id': '18', 'ext': 'mp4', 'height': 360, 'vcodec': 'avc1', 'acodec': 'mp4a'}], 0),
        ]
        with YoutubeDL(options) as downloader:
            selector = downloader.build_format_selector(options['format'])
            for formats, expected_streams in cases:
                with self.subTest(formats=[item['format_id'] for item in formats]):
                    for item in formats:
                        item['url'] = 'https://example.invalid/media'
                    selected = downloader._select_formats(formats, selector)
                    self.assertEqual(len(selected), 1)
                    self.assertEqual(len(selected[0].get('requested_formats', [])), expected_streams)

    def test_youtube_uses_existing_javascript_runtime(self):
        from lighting_designer.visualizer_tab import _youtube_download_options
        with patch('shutil.which', side_effect=lambda name: 'C:/node/node.exe' if name == 'node' else None):
            options = _youtube_download_options('downloads', Mock())
        self.assertEqual(options['js_runtimes'], {'node': {'path': 'C:/node/node.exe'}})
        with patch('shutil.which', return_value=None):
            options = _youtube_download_options('downloads', Mock())
        self.assertNotIn('js_runtimes', options)

    def test_editor_visual_only_rendering_stops_cleanly(self):
        engine = SimpleNamespace(_timeline_visual_effects={}, _timeline_visual_only=False,
                                 _playing=False, _render_timer=Mock(), _ndi_keepalive_timer=Mock(),
                                 _target_fps=30, _render_width=320, _render_height=180,
                                 _distribute_frame=Mock(), ndi_active=False, _audio_player=Mock())
        with patch('lighting_designer.visualizer_engine.create_effect', return_value=Mock()):
            VisualizerEngine.start_timeline_visual_effect(engine, 'clip', SimpleNamespace(effect_type='plasma'))
        self.assertTrue(engine._playing)
        engine._render_timer.start.assert_called_once()
        VisualizerEngine.stop_timeline_visual_effect(engine, 'clip')
        self.assertFalse(engine._playing)
        engine._render_timer.stop.assert_called_once()
        self.assertEqual(engine._audio_player.mock_calls, [])

    def test_audio_song_finishes_with_timeline_visual_overlay(self):
        engine = SimpleNamespace(_active_item=SimpleNamespace(source_type='audio', loop=False, id='song'),
                                 _start_time=1000, _rt_last_t=None, _target_fps=30,
                                 _pos_emit_counter=0, _timeline_visual_effects={'clip': object()},
                                 get_duration=lambda: 2, stop=Mock(), playback_finished=Mock())
        with patch('lighting_designer.visualizer_engine.time.time', return_value=1003), \
                patch('lighting_designer.visualizer_engine.QTimer.singleShot', side_effect=lambda delay, fn: fn()):
            VisualizerEngine._do_render_tick(engine)
        engine.stop.assert_called_once()
        engine.playback_finished.emit.assert_called_once_with('song')

    def test_overlapping_timeline_clips_start_separate_effects(self):
        engine = SimpleNamespace(start_effect_htp=Mock(), stop_effect_htp=Mock(), _active_effects={})
        preset = SimpleNamespace(id='preset', layers=[])
        gui = SimpleNamespace(effect_engine=engine)
        first = SongTimelineClip.make('preset', 'First', 0, length=8)
        second = SongTimelineClip.make('preset', 'Second', 2, length=8)
        with patch('lighting_designer.song_timeline._find_preset', return_value=preset), \
                patch('lighting_designer.song_timeline._build_effect_params', side_effect=[EffectParameters(), EffectParameters()]), \
                patch('lighting_designer.song_timeline._stl_log'):
            _fire_clip(gui, first)
            _fire_clip(gui, second)
            calls = engine.start_effect_htp.call_args_list
            self.assertNotEqual(calls[0].args[0], calls[1].args[0])
            self.assertEqual([call.args[1].blend_mode for call in calls], ['max', 'max'])
            self.assertNotEqual(calls[0].args[1].blend_group, calls[1].args[1].blend_group)
            _stop_clip(gui, first)
        engine.stop_effect_htp.assert_called_once_with(f'stl_{first.id}')

    def test_clip_speed_scales_only_that_clip_and_updates_live(self):
        from lighting_designer.song_timeline import _update_running_clip_speed
        engine = SimpleNamespace(start_effect_htp=Mock(), _active_effects={})
        layers = [EffectLayer('color', layer_type='color', speed_bpm=100, cycle_seconds=4.0)]
        preset = SimpleNamespace(id='preset', layers=[layer.to_dict() for layer in layers])
        fast = SongTimelineClip.make('preset', 'Fast', 0)
        fast.params['speed'] = 2.0
        normal = SongTimelineClip.make('preset', 'Normal', 5)
        gui = SimpleNamespace(effect_engine=engine)
        with patch('lighting_designer.song_timeline._find_preset', return_value=preset), \
                patch('lighting_designer.song_timeline._stl_log'):
            _fire_clip(gui, fast)
            _fire_clip(gui, normal)
        fast_params, normal_params = [call.args[1] for call in engine.start_effect_htp.call_args_list]
        self.assertEqual((fast_params.speed_bpm, fast_params.cycle_seconds), (200, 2.0))
        self.assertEqual((normal_params.speed_bpm, normal_params.cycle_seconds), (100, 4.0))
        engine._active_effects = {'a': SimpleNamespace(effect=fast_params),
                                  'b': SimpleNamespace(effect=normal_params)}
        fast.params['speed'] = 0.5
        _update_running_clip_speed(gui, fast)
        self.assertEqual((fast_params.speed_bpm, fast_params.cycle_seconds), (50, 8.0))
        self.assertEqual(normal_params.speed_bpm, 100)

    def test_layered_timeline_clip_preserves_animation_and_blend_group(self):
        engine = SimpleNamespace(start_effect_htp=Mock())
        layers = [EffectLayer('color', layer_type='color'),
                  EffectLayer('pulse', layer_type='intensity', intensity_min=20, intensity_max=80)]
        preset = SimpleNamespace(id='preset', layers=[layer.to_dict() for layer in layers])
        clip = SongTimelineClip.make('preset', 'Layered', 0)
        with patch('lighting_designer.song_timeline._find_preset', return_value=preset), \
                patch('lighting_designer.song_timeline._stl_log'):
            _fire_clip(SimpleNamespace(effect_engine=engine), clip)
        params = [call.args[1] for call in engine.start_effect_htp.call_args_list]
        self.assertEqual([item.stack_order for item in params], [0, 1])
        self.assertEqual(params[1].effect_type, 'pulse')
        self.assertEqual([item.blend_mode for item in params], ['max', 'max'])
        self.assertEqual(params[0].blend_group, params[1].blend_group)

    def test_sender_page_wins_over_main_tab(self):
        tabs = QTabWidget()
        tabs.addTab(QWidget(), 'Left')
        tabs.addTab(QWidget(), 'Right')
        button = QPushButton('OFF')
        button.setProperty('execute_page_id', 'right')
        gui = SimpleNamespace(sender=lambda: button, execute_page_tabs=tabs,
                              project=SimpleNamespace(execute_pages=[
                                  SimpleNamespace(id='left', preset_ids=['shared']),
                                  SimpleNamespace(id='right', preset_ids=['shared'])]))
        self.assertEqual(LightingDesignerWindow._shortcut_page_id(gui), 'right')
        self.assertEqual(LightingDesignerWindow._shortcut_page_id(gui, SimpleNamespace(id='shared')), 'right')

    def test_explicit_page_for_shared_preset(self):
        gui = SimpleNamespace(_play_shortcut_page=Mock(), _shortcut_page_id=Mock(return_value='left'))
        preset = SimpleNamespace(id='shared')
        LightingDesignerWindow._execute_preset(gui, preset, page_id='right')
        gui._play_shortcut_page.assert_called_once_with(preset, 'right')
        gui._shortcut_page_id.assert_not_called()

    def test_all_patterns_animate_white_mapped_pixels(self):
        channels = [SimpleNamespace(type='white', name=f'White {index}') for index in range(8)]
        mode = SimpleNamespace(channels=channels)
        profile = SimpleNamespace(name='White Pixel Bar', is_pixel_fixture=True,
                                  pixel_rows=1, pixel_columns=8,
                                  pixel_channel_table=[{'row': 1, 'col': index + 1, 'white': index}
                                                       for index in range(8)],
                                  get_mode=lambda name: mode)
        fixture = SimpleNamespace(id='test-white', label='White Bar', universe=1, address=1,
                                  mode_name='pixel', profile=profile, location_x=0, location_y=0,
                                  visual_width=1, visual_height=0.1)
        engine = EffectEngine.__new__(EffectEngine)
        self.assertGreaterEqual(len(PIXEL_SHOW_EFFECTS), 20)
        for key, data in PIXEL_SHOW_EFFECTS.items():
            with self.subTest(effect=key):
                effect = EffectParameters(effect_type=key, color=data[1], color_palette=data[3],
                                          intensity_min=0, intensity_max=100)
                frames = []
                for tick in range(40):
                    buffer = {}
                    engine._buffer_pixel_show(buffer, [fixture], effect, tick / 40)
                    self.assertEqual(len(buffer), 8)
                    self.assertTrue(all(0 <= value <= 255 and kind == 'white'
                                        for value, kind in buffer.values()))
                    frames.append(tuple(value for value, _ in buffer.values()))
                self.assertGreater(len(set(frames)), 1)
                self.assertGreater(max(max(frame) for frame in frames), 50)

    def test_patterns_are_distinct(self):
        signatures = set()
        for key in PIXEL_SHOW_EFFECTS:
            values = tuple(round(sample_pixel_show(key, index / 16, (index % 5) / 4,
                                                   index, tick / 40)[0], 4)
                           for tick in range(40) for index in range(17))
            self.assertNotIn(values, signatures, key)
            signatures.add(values)

    def test_direct_render_respects_fader_and_manual_claims(self):
        engine = EffectEngine.__new__(EffectEngine)
        writes = {}
        engine._fader_level = 0.5
        engine._buffer_pixel_show = lambda buffer, fixtures, effect, phase: buffer.update({
            (1, 1): (200, 'white'), (1, 2): (200, 'white')})
        engine._check_overlay_channel = lambda universe, address: address == 2
        engine.artnet = SimpleNamespace(get_universe=lambda uni: SimpleNamespace(
            set_channel=lambda address, value: writes.update({(uni, address): value})))
        engine._apply_pixel_show([], EffectParameters(), 0)
        self.assertEqual(writes, {(1, 1): 100})

    def test_catalog_and_preset_round_trip(self):
        categories = LightingDesignerWindow._get_all_effects_by_category(None)
        looks = [effect for _, effects in categories['Pixel & Strobe FX'] for effect in effects]
        self.assertEqual(len(looks), 24)
        for name, key, _ in looks:
            effect = LightingDesignerWindow._resolve_dynamic_effect(None, key, name, EffectParameters())
            restored = EffectParameters.from_dict(vars(effect))
            self.assertEqual(restored.effect_type, key)
            self.assertEqual(restored.color_palette, PIXEL_SHOW_EFFECTS[key][3])

    def test_remote_shortcut_and_button(self):
        gui = SimpleNamespace(_toggle_web_remote=Mock(), _show_web_remote_qr_dialog=Mock())
        LightingDesignerWindow._open_web_remote(gui)
        gui._toggle_web_remote.assert_called_once()
        gui._web_remote_server = SimpleNamespace(is_running=True, port=8765)
        with patch('lighting_designer.web_remote._local_ip', return_value='192.168.1.20'):
            LightingDesignerWindow._open_web_remote(gui)
        gui._show_web_remote_qr_dialog.assert_called_once_with('http://192.168.1.20:8765')
        self.assertEqual(gui._toggle_web_remote.call_count, 1)
        window = QMainWindow()
        window._lock_now = Mock()
        window._open_web_remote = Mock()
        LightingDesignerWindow._add_lock_status_button(window)
        self.assertEqual(window._remote_status_button.text(), 'Remote QR')
        window._remote_status_button.click()
        window._open_web_remote.assert_called_once()

    def test_remote_starts_by_default_without_qr_or_settings_write(self):
        gui = SimpleNamespace(app_settings={}, _toggle_web_remote=Mock())
        LightingDesignerWindow._start_web_remote_on_startup(gui)
        gui._toggle_web_remote.assert_called_once_with(show_qr=False, persist=False)
        gui._toggle_web_remote.reset_mock()
        gui.app_settings['web_remote_enabled'] = False
        LightingDesignerWindow._start_web_remote_on_startup(gui)
        gui._toggle_web_remote.assert_not_called()
        gui.app_settings['web_remote_enabled'] = True
        gui._web_remote_server = SimpleNamespace(is_running=True)
        LightingDesignerWindow._start_web_remote_on_startup(gui)
        gui._toggle_web_remote.assert_not_called()

    def test_remote_manual_toggle_persists_preference(self):
        server = SimpleNamespace(is_running=False, start=Mock(return_value=True), stop=Mock())
        gui = SimpleNamespace(app_settings={}, _web_remote_server=server,
                              _web_remote_action=Mock(), _save_app_settings=Mock(),
                              _show_web_remote_qr_dialog=Mock(), _hide_web_remote_qr=Mock())
        LightingDesignerWindow._toggle_web_remote(gui, show_qr=False)
        self.assertTrue(gui.app_settings['web_remote_enabled'])
        gui._save_app_settings.assert_called_once()
        gui._show_web_remote_qr_dialog.assert_not_called()
        server.is_running = True
        LightingDesignerWindow._toggle_web_remote(gui)
        self.assertFalse(gui.app_settings['web_remote_enabled'])
        server.stop.assert_called_once()
        self.assertEqual(gui._save_app_settings.call_count, 2)

    def test_visualizer_fader_modes_control_brightness_and_speed(self):
        import lighting_designer.visualizer_tab as visualizer_tab
        item = SimpleNamespace(id='item', name='Plasma', loop=False)
        engine = SimpleNamespace(_fader_level=1.0, _fader_speed_multiplier=1.0)
        for mode, expected_level, expected_speed in (
            ('fade', 0.5, 1.0),
            ('speed', 1.0, 1.625),
            ('fade_and_speed', 0.5, 1.625),
        ):
            with self.subTest(mode=mode):
                engine._fader_level = 1.0
                engine._fader_speed_multiplier = 1.0
                gui = SimpleNamespace(app_settings={'fader_modes': {'prog_1': mode}},
                                      _viz_fader_states={}, _viz_engine=engine,
                                      _viz_playback_mode='stop', project=SimpleNamespace(),
                                      _find_viz_item=lambda item_id: item,
                                      _crossfade_down_other_viz_faders=Mock(),
                                      _apply_visualizer_audio_volume=Mock(),
                                      _stop_visualizer_fader=Mock())
                with patch.object(visualizer_tab, '_play_item', Mock()) as play_item:
                    LightingDesignerWindow._handle_visualizer_fader(gui, 'prog_1', 'item', 50)
                play_item.assert_called_once()
                self.assertAlmostEqual(engine._fader_level, expected_level)
                self.assertAlmostEqual(engine._fader_speed_multiplier, expected_speed)

    def test_generated_visual_effect_uses_global_and_fader_speed(self):
        engine = SimpleNamespace(_effect_speed_multiplier=2.0,
                                 _fader_speed_multiplier=1.5,
                                 _visual_effect_clocks={})
        effect = object()
        first = VisualizerEngine._visual_effect_time(engine, effect, 1.0)
        second = VisualizerEngine._visual_effect_time(engine, effect, 2.0)
        self.assertAlmostEqual(first, 3.0)
        self.assertAlmostEqual(second, 6.0)


if __name__ == '__main__':
    unittest.main()