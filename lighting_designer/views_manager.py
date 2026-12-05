"""Views Manager — save / load multiple named window-layout presets.

Each *view* captures the full window arrangement (main window geometry,
detached windows, fader windows) so the user can switch between layouts
with one click.

Data is stored inside ``app_settings['saved_views']`` — a list of dicts:
    [
        {
            "id": "<uuid>",
            "name": "My Stage View",
            "icon": "single_spot",        # stem of a PNG in assets/view_icons/
            "is_default": true,            # loaded on startup
            "layout": { ... }             # same schema as _export_window_layout
        },
        ...
    ]
"""

from __future__ import annotations

import json
import os
import uuid
from typing import TYPE_CHECKING

from PyQt6.QtCore import Qt, QSize, pyqtSignal, QTimer
from PyQt6.QtGui import QIcon, QPixmap, QColor, QPainter
from PyQt6.QtWidgets import (
    QWidget, QVBoxLayout, QHBoxLayout, QGridLayout, QLabel, QPushButton,
    QScrollArea, QLineEdit, QDialog, QDialogButtonBox, QMessageBox,
    QSizePolicy, QFrame, QMenu,
)

if TYPE_CHECKING:
    from .gui import LightingDesignerWindow

# ---------------------------------------------------------------------------
#  Icon catalogue
# ---------------------------------------------------------------------------

_ICON_DIR: str | None = None


def _get_icon_dir() -> str:
    """Return absolute path to assets/view_icons/."""
    global _ICON_DIR
    if _ICON_DIR is None:
        _ICON_DIR = os.path.join(
            os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
            'assets', 'view_icons',
        )
        # Fallback for PyInstaller bundle
        if not os.path.isdir(_ICON_DIR):
            import sys
            base = getattr(sys, '_MEIPASS', os.path.dirname(sys.executable))
            _ICON_DIR = os.path.join(base, 'assets', 'view_icons')
    return _ICON_DIR


def get_available_icons() -> list[str]:
    """Return sorted list of icon stems (e.g. ['ambient', 'arrow_up', ...])."""
    d = _get_icon_dir()
    if not os.path.isdir(d):
        return []
    return sorted(
        os.path.splitext(f)[0]
        for f in os.listdir(d)
        if f.lower().endswith('.png')
    )


def get_icon_path(stem: str) -> str:
    """Full path to a view icon PNG."""
    return os.path.join(_get_icon_dir(), f'{stem}.png')


def load_icon(stem: str, size: int = 48) -> QIcon:
    """Load a view icon as a QIcon, scaled to *size*."""
    path = get_icon_path(stem)
    if os.path.isfile(path):
        pix = QPixmap(path).scaled(size, size, Qt.AspectRatioMode.KeepAspectRatio,
                                   Qt.TransformationMode.SmoothTransformation)
        return QIcon(pix)
    # Fallback: coloured square
    pix = QPixmap(size, size)
    pix.fill(QColor('#335588'))
    return QIcon(pix)


# ---------------------------------------------------------------------------
#  Data helpers
# ---------------------------------------------------------------------------

def _get_views(gui: 'LightingDesignerWindow') -> list[dict]:
    return gui.app_settings.setdefault('saved_views', [])


def _save_views(gui: 'LightingDesignerWindow'):
    gui._save_app_settings()


def _get_tile_mins(gui: 'LightingDesignerWindow') -> dict:
    """Return stored per-window tile minimum sizes.

    Format: {"Main": {"w": 1664, "h": 530}, "SHORTCUTS": {"w": 400, "h": 372}, ...}
    """
    return gui.app_settings.setdefault('tile_min_sizes', {})


def _save_tile_mins_from_current(gui: 'LightingDesignerWindow'):
    """Snapshot every open window's current size as its tile-minimum."""
    gui._save_window_geometry()
    gui._save_detached_window_state()
    gui._save_fader_windows_state()

    mins = {}
    geo = gui.geometry()
    mins['Main'] = {'w': geo.width(), 'h': geo.height()}

    for name, win in gui._detached_windows.items():
        if win.isVisible():
            g = win.geometry()
            mins[name] = {'w': g.width(), 'h': g.height()}
    for wid, info in gui._fader_windows.items():
        w = info.get('window')
        if w and w.isVisible():
            g = w.geometry()
            mins[wid] = {'w': g.width(), 'h': g.height()}

    gui.app_settings['tile_min_sizes'] = mins
    gui._save_app_settings()
    return mins


def _capture_layout(gui: 'LightingDesignerWindow') -> dict:
    """Snapshot the current window layout into a plain dict."""
    # Make sure positions are fresh
    gui._save_window_geometry()
    gui._save_detached_window_state()
    gui._save_fader_windows_state()

    # Capture tab indexes
    main_tab_idx = gui.tabs.currentIndex() if hasattr(gui, 'tabs') else 0
    exec_page_idx = 0
    if hasattr(gui, 'execute_page_tabs') and gui.execute_page_tabs is not None:
        try:
            exec_page_idx = gui.execute_page_tabs.currentIndex()
        except RuntimeError:
            pass

    return {
        'window_x': gui.app_settings.get('window_x'),
        'window_y': gui.app_settings.get('window_y'),
        'window_width': gui.app_settings.get('window_width'),
        'window_height': gui.app_settings.get('window_height'),
        'window_maximized': gui.app_settings.get('window_maximized', True),
        'window_geometry': gui.app_settings.get('window_geometry'),
        'window_state': gui.app_settings.get('window_state'),
        'detached_windows': json.loads(json.dumps(
            gui.app_settings.get('detached_windows', {}))),
        'fader_windows': json.loads(json.dumps(
            gui.app_settings.get('fader_windows', {}))),
        'main_tab_index': main_tab_idx,
        'execute_page_index': exec_page_idx,
    }


def _apply_layout(gui: 'LightingDesignerWindow', layout: dict):
    """Apply a saved layout to the running application."""
    # Close all detached windows first
    for tab_name in list(gui._detached_windows.keys()):
        if tab_name.startswith('FADERS_'):
            continue
        window = gui._detached_windows[tab_name]
        window.close()
    for win_id in list(gui._fader_windows.keys()):
        win_data = gui._fader_windows[win_id]
        win_data['window'].close()

    # Write layout into settings
    for key in ('window_x', 'window_y', 'window_width', 'window_height',
                'window_maximized', 'window_geometry', 'window_state'):
        if key in layout:
            gui.app_settings[key] = layout[key]

    gui.app_settings['detached_windows'] = json.loads(
        json.dumps(layout.get('detached_windows', {})))
    gui.app_settings['fader_windows'] = json.loads(
        json.dumps(layout.get('fader_windows', {})))
    gui._save_app_settings()

    # Restore main window
    gui._geometry_restored = False
    gui._restore_main_window_position()

    # Restore detached + fader windows after a short delay
    QTimer.singleShot(300, gui._restore_detached_windows)

    # Restore tab indexes after windows are settled
    def _restore_tabs():
        main_idx = layout.get('main_tab_index')
        if main_idx is not None and hasattr(gui, 'tabs'):
            if 0 <= main_idx < gui.tabs.count():
                gui.tabs.setCurrentIndex(main_idx)
        exec_idx = layout.get('execute_page_index')
        if exec_idx is not None and hasattr(gui, 'execute_page_tabs') and gui.execute_page_tabs is not None:
            try:
                if 0 <= exec_idx < gui.execute_page_tabs.count():
                    gui.execute_page_tabs.setCurrentIndex(exec_idx)
            except RuntimeError:
                pass
    QTimer.singleShot(500, _restore_tabs)


# ---------------------------------------------------------------------------
#  Public API used by gui.py
# ---------------------------------------------------------------------------

def save_new_view(gui: 'LightingDesignerWindow', name: str, icon: str,
                  is_default: bool = False) -> dict:
    """Capture the current layout and store as a new named view."""
    views = _get_views(gui)
    if is_default:
        for v in views:
            v['is_default'] = False
    entry = {
        'id': str(uuid.uuid4()),
        'name': name,
        'icon': icon,
        'is_default': is_default,
        'layout': _capture_layout(gui),
    }
    views.append(entry)
    _save_views(gui)
    return entry


def update_view(gui: 'LightingDesignerWindow', view_id: str):
    """Overwrite the layout of an existing view with current positions."""
    for v in _get_views(gui):
        if v['id'] == view_id:
            v['layout'] = _capture_layout(gui)
            _save_views(gui)
            return


def delete_view(gui: 'LightingDesignerWindow', view_id: str):
    views = _get_views(gui)
    gui.app_settings['saved_views'] = [v for v in views if v['id'] != view_id]
    _save_views(gui)


def rename_view(gui: 'LightingDesignerWindow', view_id: str, new_name: str):
    for v in _get_views(gui):
        if v['id'] == view_id:
            v['name'] = new_name
            _save_views(gui)
            return


def set_view_icon(gui: 'LightingDesignerWindow', view_id: str, icon: str):
    for v in _get_views(gui):
        if v['id'] == view_id:
            v['icon'] = icon
            _save_views(gui)
            return


def set_default_view(gui: 'LightingDesignerWindow', view_id: str):
    for v in _get_views(gui):
        v['is_default'] = (v['id'] == view_id)
    _save_views(gui)


def load_view(gui: 'LightingDesignerWindow', view_id: str):
    for v in _get_views(gui):
        if v['id'] == view_id:
            _apply_layout(gui, v['layout'])
            return


def get_default_view(gui: 'LightingDesignerWindow') -> dict | None:
    for v in _get_views(gui):
        if v.get('is_default'):
            return v
    return None


# ---------------------------------------------------------------------------
#  Icon chooser dialog
# ---------------------------------------------------------------------------

class IconChooserDialog(QDialog):
    """Grid of available icons — returns the chosen icon stem."""

    def __init__(self, parent=None, current_icon: str = ''):
        super().__init__(parent)
        self.setWindowTitle('Choose Icon')
        self.setMinimumSize(420, 360)
        self._chosen: str = current_icon or 'default_view'

        layout = QVBoxLayout(self)
        layout.setContentsMargins(10, 10, 10, 10)

        scroll = QScrollArea()
        scroll.setWidgetResizable(True)
        scroll.setStyleSheet('background-color: #1e1e2e; border: none;')
        container = QWidget()
        grid = QGridLayout(container)
        grid.setSpacing(6)

        icons = get_available_icons()
        cols = 8
        self._btns: dict[str, QPushButton] = {}
        for idx, stem in enumerate(icons):
            btn = QPushButton()
            btn.setIcon(load_icon(stem, 48))
            btn.setIconSize(QSize(48, 48))
            btn.setFixedSize(58, 58)
            btn.setToolTip(stem.replace('_', ' ').title())
            btn.setCheckable(True)
            btn.setStyleSheet(self._btn_style(False))
            if stem == current_icon:
                btn.setChecked(True)
                btn.setStyleSheet(self._btn_style(True))
            btn.clicked.connect(lambda _, s=stem: self._select(s))
            grid.addWidget(btn, idx // cols, idx % cols)
            self._btns[stem] = btn

        scroll.setWidget(container)
        layout.addWidget(scroll)

        bbox = QDialogButtonBox(QDialogButtonBox.StandardButton.Ok |
                                QDialogButtonBox.StandardButton.Cancel)
        bbox.accepted.connect(self.accept)
        bbox.rejected.connect(self.reject)
        bbox.setStyleSheet('QPushButton { padding: 8px 24px; }')
        layout.addWidget(bbox)

    @staticmethod
    def _btn_style(selected: bool) -> str:
        if selected:
            return ('QPushButton { background: #2a5a8a; border: 2px solid #4488cc;'
                    ' border-radius: 6px; }'
                    'QPushButton:hover { background: #356e9e; }')
        return ('QPushButton { background: #2d2d3d; border: 1px solid #3d3d4d;'
                ' border-radius: 6px; }'
                'QPushButton:hover { background: #3d3d4d; }')

    def _select(self, stem: str):
        self._chosen = stem
        for s, b in self._btns.items():
            b.setChecked(s == stem)
            b.setStyleSheet(self._btn_style(s == stem))

    def chosen_icon(self) -> str:
        return self._chosen


# ---------------------------------------------------------------------------
#  Views Tab widget (embedded in the Visualizer page-tabs)
# ---------------------------------------------------------------------------

_TILE_SIZE = 110  # fixed square tile size


class ViewButton(QWidget):
    """A square tile: icon on top, name underneath."""

    load_requested = pyqtSignal(str)    # view_id
    edit_requested = pyqtSignal(str)    # view_id
    midi_learn_requested = pyqtSignal(str)   # view_id
    midi_clear_requested = pyqtSignal(str)   # view_id

    def __init__(self, view_data: dict, parent=None):
        super().__init__(parent)
        self._view_id = view_data['id']
        self._view_name = view_data.get('name', 'Untitled')
        self.setFixedSize(_TILE_SIZE, _TILE_SIZE)
        self.setCursor(Qt.CursorShape.PointingHandCursor)

        lay = QVBoxLayout(self)
        lay.setContentsMargins(4, 6, 4, 4)
        lay.setSpacing(2)
        lay.setAlignment(Qt.AlignmentFlag.AlignCenter)

        self._icon_label = QLabel()
        self._icon_label.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self._icon_label.setStyleSheet('background: transparent;')
        lay.addWidget(self._icon_label)

        self._name_label = QLabel()
        self._name_label.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self._name_label.setWordWrap(True)
        self._name_label.setStyleSheet(
            'background: transparent; color: #dddddd;'
            ' font-size: 11px; font-weight: bold;')
        lay.addWidget(self._name_label)

        self._update_from_data(view_data)

    def _update_from_data(self, data: dict):
        icon_stem = data.get('icon', 'default_view')
        name = data.get('name', 'Untitled')
        is_default = data.get('is_default', False)

        pix = load_icon(icon_stem, 56).pixmap(56, 56)
        self._icon_label.setPixmap(pix)

        label = f'⭐ {name}' if is_default else name
        self._name_label.setText(label)
        self.setToolTip(f'{name}\nClick to load · Right-click to edit')

        border = '2px solid #4caf50' if is_default else '1px solid #3d3d4d'
        self.setStyleSheet(
            f'ViewButton {{'
            f'  background: #2d2d3d; border: {border}; border-radius: 8px;'
            f'}}'
            f'ViewButton:hover {{ background: #3d3d5d; border: 2px solid #5588cc; }}')

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.LeftButton:
            self.load_requested.emit(self._view_id)
        super().mousePressEvent(event)

    def contextMenuEvent(self, event):
        menu = QMenu(self)
        menu.setStyleSheet(
            "QMenu { background: #2d2d3d; border: 1px solid #555; padding: 4px; }"
            "QMenu::item { color: #ddd; padding: 8px 20px; font-size: 13px; }"
            "QMenu::item:selected { background: #3d5577; }"
            "QMenu::separator { height: 1px; background: #444; margin: 4px 8px; }"
        )
        edit_action = menu.addAction(f"\u270f\ufe0f Edit \"{self._view_name}\"...")
        menu.addSeparator()
        midi_learn_action = menu.addAction("\U0001f3b9 Learn MIDI...")
        midi_clear_action = menu.addAction("\u274c Clear MIDI")
        chosen = menu.exec(event.globalPos())
        if chosen is edit_action:
            self.edit_requested.emit(self._view_id)
        elif chosen is midi_learn_action:
            self.midi_learn_requested.emit(self._view_id)
        elif chosen is midi_clear_action:
            self.midi_clear_requested.emit(self._view_id)


class ViewsTabWidget(QWidget):
    """Touch-friendly views management panel — a main tab."""

    def __init__(self, gui: 'LightingDesignerWindow', parent=None):
        super().__init__(parent)
        self._gui = gui
        self._buttons: dict[str, ViewButton] = {}

        self.setMinimumSize(200, 150)
        self.setStyleSheet(
            'ViewsTabWidget { background: #1e1e2e; }'
        )

        root = QVBoxLayout(self)
        root.setContentsMargins(6, 4, 6, 6)
        root.setSpacing(4)

        # -- Header row --
        header = QHBoxLayout()
        title = QLabel('Saved Views')
        title.setStyleSheet('font-size: 16px; font-weight: bold; color: #c97a50;'
                            ' background: transparent;')
        header.addWidget(title)
        header.addStretch()

        save_btn = QPushButton('＋ Save Current View')
        save_btn._views_base_style = (
            'QPushButton {{ background: #2a6e2a; color: #ffffff;'
            ' border: 1px solid #4caf50; border-radius: 6px;'
            ' padding: 8px 18px; font-size: {fs}px; font-weight: bold; }}'
            'QPushButton:hover {{ background: #357a35; }}'
            'QPushButton:pressed {{ background: #1e5a1e; }}'
        )
        save_btn.setMinimumHeight(36)
        save_btn.clicked.connect(self._on_save_new)
        header.addWidget(save_btn)

        # -- Layout helper buttons --
        _helper_base = (
            'QPushButton {{ background: #2d2d4d; color: #cccccc;'
            ' border: 1px solid #5566aa; border-radius: 6px;'
            ' padding: 6px 14px; font-size: {fs}px; }}'
            'QPushButton:hover {{ background: #3d3d6d; color: #ffffff; }}'
            'QPushButton:pressed {{ background: #1e1e3e; }}'
        )

        snap_btn = QPushButton('⊟ Snap Together')
        snap_btn._views_base_style = _helper_base
        snap_btn.setMinimumHeight(36)
        snap_btn.setToolTip('Keep current sizes but slide windows together so they touch with no gaps')
        snap_btn.clicked.connect(self._on_snap_together)
        header.addWidget(snap_btn)

        tile_btn = QPushButton('⊞ Auto-Tile')
        tile_btn._views_base_style = _helper_base
        tile_btn.setMinimumHeight(36)
        tile_btn.setToolTip('Resize and arrange all open windows to fill the screen with no gaps')
        tile_btn.clicked.connect(self._on_auto_tile)
        header.addWidget(tile_btn)

        cascade_btn = QPushButton('⧉ Cascade')
        cascade_btn._views_base_style = _helper_base
        cascade_btn.setMinimumHeight(36)
        cascade_btn.setToolTip('Stack windows diagonally so each title bar is visible')
        cascade_btn.clicked.connect(self._on_cascade)
        header.addWidget(cascade_btn)

        setmin_btn = QPushButton('📏 Set Tile Mins')
        setmin_btn._views_base_style = _helper_base
        setmin_btn.setMinimumHeight(36)
        setmin_btn.setToolTip(
            'Save every open window\u2019s current size as its minimum for tiling.\n'
            'Resize each window to the smallest you want, then click this.')
        setmin_btn.clicked.connect(self._on_set_tile_mins)
        header.addWidget(setmin_btn)

        open_all_btn = QPushButton('⊕ Open All Popups')
        open_all_btn._views_base_style = (
            'QPushButton {{ background: #2d4d2d; color: #cccccc;'
            ' border: 1px solid #55aa66; border-radius: 6px;'
            ' padding: 6px 14px; font-size: {fs}px; }}'
            'QPushButton:hover {{ background: #3d6d3d; color: #ffffff; }}'
            'QPushButton:pressed {{ background: #1e3e1e; }}'
        )
        open_all_btn.setMinimumHeight(36)
        open_all_btn.setToolTip('Open every tab as a detached popup window')
        open_all_btn.clicked.connect(self._on_open_all_popups)
        header.addWidget(open_all_btn)

        close_btn = QPushButton('✕ Close All Windows')
        close_btn._views_base_style = (
            'QPushButton {{ background: #4d2d2d; color: #cccccc;'
            ' border: 1px solid #aa5566; border-radius: 6px;'
            ' padding: 6px 14px; font-size: {fs}px; }}'
            'QPushButton:hover {{ background: #6d3d3d; color: #ffffff; }}'
            'QPushButton:pressed {{ background: #3e1e1e; }}'
        )
        close_btn.setMinimumHeight(36)
        close_btn.setToolTip('Close all detached windows back into the main window')
        close_btn.clicked.connect(self._on_close_all_windows)
        header.addWidget(close_btn)

        # Track scalable header buttons for resizeEvent
        self._header_buttons = [save_btn, snap_btn, tile_btn, cascade_btn,
                                setmin_btn, open_all_btn, close_btn]
        self._last_header_fs = 0
        self._update_header_button_fonts(12)  # initial size

        root.addLayout(header)

        # -- Scrollable grid of view tiles --
        self._scroll = QScrollArea()
        self._scroll.setWidgetResizable(True)
        self._scroll.setStyleSheet(
            'QScrollArea { background: #1e1e2e; border: none; }'
            'QScrollBar { background: #1e1e2e; }'
            'QWidget#_views_grid_container { background: #1e1e2e; }')
        self._grid_container = QWidget()
        self._grid_container.setObjectName('_views_grid_container')
        self._grid_layout = QGridLayout(self._grid_container)
        self._grid_layout.setSpacing(8)
        self._grid_layout.setContentsMargins(4, 2, 4, 4)
        self._grid_layout.setAlignment(Qt.AlignmentFlag.AlignTop | Qt.AlignmentFlag.AlignLeft)
        self._scroll.setWidget(self._grid_container)
        root.addWidget(self._scroll, 1)

        # -- Empty state message --
        self._empty_label = QLabel(
            'No saved views yet.\n\n'
            'Arrange your windows how you like, then click\n'
            '"＋ Save Current View" to save this layout.')
        self._empty_label.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self._empty_label.setStyleSheet(
            'color: #888888; font-size: 14px; background: transparent;')
        self._empty_label.setWordWrap(True)
        root.addWidget(self._empty_label)

        self.rebuild()

    # -- public --

    def rebuild(self):
        """Rebuild the button grid from saved_views."""
        # Clear
        while self._grid_layout.count():
            item = self._grid_layout.takeAt(0)
            w = item.widget()
            if w:
                w.deleteLater()
        self._buttons.clear()

        views = _get_views(self._gui)

        # Show/hide empty state
        self._empty_label.setVisible(not views)
        self._scroll.setVisible(bool(views))

        if not views:
            return

        # Calculate columns based on available width
        avail = max(self._scroll.viewport().width(), 200)
        tile_w = _TILE_SIZE + 8
        cols = max(1, avail // tile_w)

        for idx, v in enumerate(views):
            btn = ViewButton(v)
            btn.load_requested.connect(self._on_load)
            btn.edit_requested.connect(self._on_edit)
            btn.midi_learn_requested.connect(self._on_midi_learn)
            btn.midi_clear_requested.connect(self._on_midi_clear)
            self._grid_layout.addWidget(btn, idx // cols, idx % cols)
            self._buttons[v['id']] = btn

        # Keep the tab-bar view icons in sync
        if hasattr(self._gui, '_refresh_tab_bar_view_icons'):
            self._gui._refresh_tab_bar_view_icons()

    def _update_header_button_fonts(self, fs: int):
        """Apply font-size *fs* to every header button via its template style."""
        fs = max(7, min(fs, 13))
        if fs == self._last_header_fs:
            return
        self._last_header_fs = fs
        for btn in self._header_buttons:
            tmpl = getattr(btn, '_views_base_style', None)
            if tmpl:
                btn.setStyleSheet(tmpl.format(fs=fs))

    def resizeEvent(self, event):
        super().resizeEvent(event)
        # Scale header button fonts based on width
        w = self.width()
        if w >= 1100:
            fs = 13
        elif w >= 900:
            fs = 12
        elif w >= 700:
            fs = 11
        elif w >= 550:
            fs = 10
        elif w >= 400:
            fs = 9
        elif w >= 300:
            fs = 8
        else:
            fs = 7
        self._update_header_button_fonts(fs)
        # Debounce the reflow to avoid rebuilding on every pixel
        if not hasattr(self, '_resize_timer'):
            self._resize_timer = QTimer(self)
            self._resize_timer.setSingleShot(True)
            self._resize_timer.timeout.connect(self.rebuild)
        self._resize_timer.start(150)

    # -- slots --

    def _on_save_new(self):
        dlg = _SaveViewDialog(self._gui, parent=self)
        if dlg.exec() == QDialog.DialogCode.Accepted:
            name, icon, default = dlg.result_data()
            save_new_view(self._gui, name, icon, default)
            self.rebuild()

    def _on_load(self, view_id: str):
        load_view(self._gui, view_id)

    def _on_edit(self, view_id: str):
        views = _get_views(self._gui)
        data = next((v for v in views if v['id'] == view_id), None)
        if not data:
            return
        dlg = _EditViewDialog(self._gui, data, parent=self)
        if dlg.exec() == QDialog.DialogCode.Accepted:
            action = dlg.result_action()
            if action == 'delete':
                delete_view(self._gui, view_id)
            elif action == 'save':
                name, icon, default = dlg.result_data()
                rename_view(self._gui, view_id, name)
                set_view_icon(self._gui, view_id, icon)
                if default:
                    set_default_view(self._gui, view_id)
            elif action == 'update':
                update_view(self._gui, view_id)
            self.rebuild()

    def _on_midi_learn(self, view_id: str):
        """Delegate MIDI learn to the main GUI handler."""
        if hasattr(self._gui, '_start_view_midi_learn'):
            self._gui._start_view_midi_learn(view_id)

    def _on_midi_clear(self, view_id: str):
        """Delegate MIDI clear to the main GUI handler."""
        if hasattr(self._gui, '_clear_view_midi'):
            self._gui._clear_view_midi(view_id)

    # -- layout helper slots --

    def _get_all_windows(self):
        """Return list of (label, QMainWindow) for main + all detached/fader windows."""
        gui = self._gui
        windows = [('Main', gui)]
        for name, win in gui._detached_windows.items():
            if win.isVisible():
                windows.append((name, win))
        for wid, info in gui._fader_windows.items():
            w = info.get('window')
            if w and w.isVisible():
                windows.append((wid, w))
        return windows

    def _tile_min_for(self, label: str, win=None) -> tuple[int, int]:
        """Return (min_w, min_h) for *label* from stored tile minimums.

        Falls back to the window's Qt minimumSize if no stored value.
        """
        mins = _get_tile_mins(self._gui)
        entry = mins.get(label)
        if entry:
            return entry['w'], entry['h']
        # No stored minimum — use the Qt minimum constraint
        if win is not None:
            ms = win.minimumSize()
            return ms.width(), ms.height()
        return 200, 150

    def _on_set_tile_mins(self):
        """Save current window sizes as tile minimums."""
        saved = _save_tile_mins_from_current(self._gui)
        names = ', '.join(saved.keys())
        QMessageBox.information(
            self, 'Tile Minimums Saved',
            f'Saved minimum tile sizes for {len(saved)} windows:\n{names}\n\n'
            'Auto-Tile will never make these windows smaller than their current size.')

    def _get_all_screen_areas(self):
        """Return list of QRect for all screens' available geometry, sorted largest first."""
        from PyQt6.QtWidgets import QApplication
        screens = QApplication.screens()
        if not screens:
            return []
        areas = [s.availableGeometry() for s in screens]
        # Sort: screen with main window first, then by area descending
        main_center = self._gui.frameGeometry().center()
        main_screen = QApplication.screenAt(main_center)

        def sort_key(rect):
            # Main screen first (sort key 0), others by descending area
            for s in screens:
                if s.availableGeometry() == rect and s is main_screen:
                    return (0, -(rect.width() * rect.height()))
            return (1, -(rect.width() * rect.height()))

        areas.sort(key=sort_key)
        return areas

    def _on_snap_together(self):
        """Slide all windows together keeping their sizes — pack across all monitors."""
        windows = self._get_all_windows()
        if len(windows) < 2:
            return

        areas = self._get_all_screen_areas()
        if not areas:
            return

        # Sort windows by current position
        entries = []
        for label, win in windows:
            g = win.geometry()
            entries.append((label, win, g.width(), g.height()))
        entries.sort(key=lambda e: (e[1].geometry().y(), e[1].geometry().x()))

        # Pack into screen areas sequentially
        screen_idx = 0
        area = areas[screen_idx]
        cx, cy = area.x(), area.y()
        row_h = 0

        for label, win, w, h in entries:
            # Wrap to next row if we exceed current screen width
            if cx + w > area.x() + area.width() and cx != area.x():
                cx = area.x()
                cy += row_h
                row_h = 0
            # If we exceed current screen height, move to next screen
            if cy + h > area.y() + area.height() and screen_idx + 1 < len(areas):
                screen_idx += 1
                area = areas[screen_idx]
                cx, cy = area.x(), area.y()
                row_h = 0
            if win.isMaximized():
                win.showNormal()
            win.move(cx, cy)
            cx += w
            row_h = max(row_h, h)

    def _on_auto_tile(self):
        """Tile all windows across all monitors, never smaller than stored tile minimums.

        Main window gets the primary screen (or top of it).
        Popup windows fill remaining space on that screen, then overflow
        onto additional monitors.
        """
        import math

        windows = self._get_all_windows()
        if len(windows) < 2:
            return

        areas = self._get_all_screen_areas()
        if not areas:
            return

        n = len(windows)

        # --- Collect per-window minimum sizes ---
        stored = _get_tile_mins(self._gui)
        print(f"[AutoTile] {len(areas)} screen(s), {n} windows, "
              f"{len(stored)} stored mins")
        win_data = []  # (label, win, min_w, min_h)
        for label, win in windows:
            mw, mh = self._tile_min_for(label, win)
            print(f"[AutoTile]   {label}: min {mw}x{mh}")
            win_data.append((label, win, mw, mh))

        # --- Place main window on primary screen top ---
        primary = areas[0]
        main_label, main_win, main_mw, main_mh = win_data[0]
        main_h = main_mh
        # If only one screen, limit main to half height to leave room
        if len(areas) == 1:
            main_h = max(main_mh, min(primary.height() // 2,
                                       primary.height() - 200))

        if main_win.isMaximized():
            main_win.showNormal()
        main_win.setGeometry(primary.x(), primary.y(),
                             max(primary.width(), main_mw), main_h)
        print(f"[AutoTile] Main -> ({primary.x()},{primary.y()}) "
              f"{max(primary.width(), main_mw)}x{main_h}")

        # --- Build list of available regions ---
        # Region below main on primary screen
        from PyQt6.QtCore import QRect
        regions = []
        below_h = primary.height() - main_h
        if below_h >= 100:
            regions.append(QRect(primary.x(), primary.y() + main_h,
                                 primary.width(), below_h))
        # Additional screens
        for a in areas[1:]:
            regions.append(a)

        # --- Distribute popups across regions ---
        popups = win_data[1:]
        if not popups:
            return

        popup_idx = 0
        for region in regions:
            if popup_idx >= len(popups):
                break

            # Collect popups that fit this region (by min width sum)
            region_popups = []
            total_min_w = 0
            while popup_idx < len(popups):
                _, _, mw, mh = popups[popup_idx]
                # For a single region, pack as many as fit in rows
                region_popups.append(popups[popup_idx])
                popup_idx += 1
                # If we've filled enough for this region and have more regions,
                # split evenly
                if len(regions) > 1 and popup_idx < len(popups):
                    remaining_regions = len(regions) - regions.index(region) - 1
                    remaining_popups = len(popups) - popup_idx
                    if remaining_regions > 0 and len(region_popups) >= len(popups) // (remaining_regions + 1):
                        break

            if not region_popups:
                continue

            # Pack region_popups into rows within this region
            rows: list[list] = [[]]
            row_w = 0
            for item in region_popups:
                label, win, mw, mh = item
                if row_w + mw > region.width() and rows[-1]:
                    rows.append([])
                    row_w = 0
                rows[-1].append(item)
                row_w += mw

            num_rows = len(rows)
            base_row_h = region.height() // num_rows if num_rows else region.height()
            cy = region.y()

            for row_idx, row_wins in enumerate(rows):
                row_h = max(base_row_h,
                            max(mh for _, _, _, mh in row_wins))
                if row_idx == num_rows - 1:
                    row_h = region.y() + region.height() - cy

                total_mw = sum(mw for _, _, mw, _ in row_wins)
                cx = region.x()
                for i, (label, win, mw, mh) in enumerate(row_wins):
                    if i == len(row_wins) - 1:
                        w = region.x() + region.width() - cx
                    else:
                        share = region.width() * mw / total_mw if total_mw else region.width() // len(row_wins)
                        w = max(int(share), mw)
                    h = max(row_h, mh)
                    if win.isMaximized():
                        win.showNormal()
                    win.setGeometry(cx, cy, w, h)
                    print(f"[AutoTile] {label} -> ({cx},{cy}) {w}x{h}")
                    cx += w
                cy += row_h

    def _on_cascade(self):
        """Cascade all windows diagonally, spreading across all monitors."""
        windows = self._get_all_windows()
        if len(windows) < 2:
            return

        areas = self._get_all_screen_areas()
        if not areas:
            return

        # Use primary screen for cascade sizing
        primary = areas[0]
        offset_step = 32
        win_w = int(primary.width() * 0.7)
        win_h = int(primary.height() * 0.7)

        # Distribute across screens
        per_screen = max(1, len(windows) // len(areas))
        screen_idx = 0
        count_on_screen = 0

        for idx, (label, win) in enumerate(windows):
            area = areas[screen_idx]
            local_idx = count_on_screen

            x = area.x() + local_idx * offset_step
            y = area.y() + local_idx * offset_step
            cw = min(win_w, area.width() - 20)
            ch = min(win_h, area.height() - 20)
            if x + cw > area.right():
                x = area.x() + (local_idx % 4) * offset_step
            if y + ch > area.bottom():
                y = area.y() + (local_idx % 4) * offset_step
            if win.isMaximized():
                win.showNormal()
            win.setGeometry(x, y, cw, ch)
            count_on_screen += 1

            # Move to next screen after filling a share
            if count_on_screen >= per_screen and screen_idx + 1 < len(areas):
                screen_idx += 1
                count_on_screen = 0

    def _on_close_all_windows(self):
        """Close all detached and fader windows."""
        gui = self._gui
        for tab_name in list(gui._detached_windows.keys()):
            if tab_name.startswith('FADERS_'):
                continue
            win = gui._detached_windows[tab_name]
            win.close()
        for wid in list(gui._fader_windows.keys()):
            info = gui._fader_windows[wid]
            info['window'].close()

    def _on_open_all_popups(self):
        """Open every tab as a detached popup window."""
        gui = self._gui
        # Skip VIEWS (we're in it) and FADERS (uses its own system)
        skip = {'VIEWS', 'FADERS'}
        for i in range(gui.tabs.count()):
            tab_name = gui.tabs.tabText(i)
            if tab_name in skip:
                continue
            if tab_name in gui._detached_windows:
                continue  # already open
            gui._open_tab_in_new_window(i)


# ---------------------------------------------------------------------------
#  Save / Edit dialogs
# ---------------------------------------------------------------------------

class _SaveViewDialog(QDialog):
    def __init__(self, gui, parent=None):
        super().__init__(parent)
        self.setWindowTitle('Save Current View')
        self.setMinimumWidth(380)
        self._icon_stem = 'default_view'
        self._is_default = not bool(_get_views(gui))  # first view is default

        lay = QVBoxLayout(self)
        lay.setSpacing(12)
        lay.setContentsMargins(16, 16, 16, 16)

        # Name
        lay.addWidget(QLabel('View Name:'))
        self._name_edit = QLineEdit()
        self._name_edit.setPlaceholderText('e.g.  Main Stage')
        self._name_edit.setStyleSheet(
            'padding: 10px; font-size: 14px; background: #2d2d3d;'
            ' color: #ffffff; border: 1px solid #4d4d5d; border-radius: 4px;')
        self._name_edit.setMinimumHeight(44)
        lay.addWidget(self._name_edit)

        # Icon
        icon_row = QHBoxLayout()
        icon_row.addWidget(QLabel('Icon:'))
        self._icon_btn = QPushButton()
        self._icon_btn.setIcon(load_icon(self._icon_stem, 48))
        self._icon_btn.setIconSize(QSize(48, 48))
        self._icon_btn.setFixedSize(60, 60)
        self._icon_btn.setStyleSheet(
            'QPushButton { background: #2d2d3d; border: 1px solid #4d4d5d; border-radius: 6px; }'
            'QPushButton:hover { background: #3d3d4d; }')
        self._icon_btn.setToolTip('Click to choose icon')
        self._icon_btn.clicked.connect(self._choose_icon)
        icon_row.addWidget(self._icon_btn)
        icon_row.addStretch()

        # Default check
        self._default_btn = QPushButton('⭐ Set as Default (opens on startup)')
        self._default_btn.setCheckable(True)
        self._default_btn.setChecked(self._is_default)
        self._default_btn.setMinimumHeight(40)
        self._default_btn.setStyleSheet(
            'QPushButton { background: #2d2d3d; color: #cccccc;'
            ' border: 1px solid #4d4d5d; border-radius: 6px; padding: 8px 16px; }'
            'QPushButton:checked { background: #2a5a2a; color: #88ff88;'
            ' border: 1px solid #4caf50; }'
            'QPushButton:hover { background: #3d3d4d; }')
        icon_row.addWidget(self._default_btn)
        lay.addLayout(icon_row)

        # Buttons
        bbox = QDialogButtonBox(QDialogButtonBox.StandardButton.Save |
                                QDialogButtonBox.StandardButton.Cancel)
        bbox.button(QDialogButtonBox.StandardButton.Save).setMinimumHeight(40)
        bbox.button(QDialogButtonBox.StandardButton.Cancel).setMinimumHeight(40)
        bbox.accepted.connect(self._validate_and_accept)
        bbox.rejected.connect(self.reject)
        lay.addWidget(bbox)

    def _choose_icon(self):
        dlg = IconChooserDialog(self, self._icon_stem)
        if dlg.exec() == QDialog.DialogCode.Accepted:
            self._icon_stem = dlg.chosen_icon()
            self._icon_btn.setIcon(load_icon(self._icon_stem, 48))

    def _validate_and_accept(self):
        name = self._name_edit.text().strip()
        if not name:
            self._name_edit.setFocus()
            self._name_edit.setStyleSheet(
                self._name_edit.styleSheet() + ' border-color: #ff4444;')
            return
        self.accept()

    def result_data(self):
        return (self._name_edit.text().strip(),
                self._icon_stem,
                self._default_btn.isChecked())


class _EditViewDialog(QDialog):
    def __init__(self, gui, view_data: dict, parent=None):
        super().__init__(parent)
        self.setWindowTitle(f'Edit View — {view_data["name"]}')
        self.setMinimumWidth(400)
        self._action = 'save'
        self._icon_stem = view_data.get('icon', 'default_view')
        self._is_default = view_data.get('is_default', False)

        lay = QVBoxLayout(self)
        lay.setSpacing(12)
        lay.setContentsMargins(16, 16, 16, 16)

        # Name
        lay.addWidget(QLabel('View Name:'))
        self._name_edit = QLineEdit(view_data.get('name', ''))
        self._name_edit.setStyleSheet(
            'padding: 10px; font-size: 14px; background: #2d2d3d;'
            ' color: #ffffff; border: 1px solid #4d4d5d; border-radius: 4px;')
        self._name_edit.setMinimumHeight(44)
        lay.addWidget(self._name_edit)

        # Icon
        icon_row = QHBoxLayout()
        icon_row.addWidget(QLabel('Icon:'))
        self._icon_btn = QPushButton()
        self._icon_btn.setIcon(load_icon(self._icon_stem, 48))
        self._icon_btn.setIconSize(QSize(48, 48))
        self._icon_btn.setFixedSize(60, 60)
        self._icon_btn.setStyleSheet(
            'QPushButton { background: #2d2d3d; border: 1px solid #4d4d5d; border-radius: 6px; }'
            'QPushButton:hover { background: #3d3d4d; }')
        self._icon_btn.clicked.connect(self._choose_icon)
        icon_row.addWidget(self._icon_btn)
        icon_row.addStretch()

        self._default_btn = QPushButton('⭐ Set as Default')
        self._default_btn.setCheckable(True)
        self._default_btn.setChecked(self._is_default)
        self._default_btn.setMinimumHeight(40)
        self._default_btn.setStyleSheet(
            'QPushButton { background: #2d2d3d; color: #cccccc;'
            ' border: 1px solid #4d4d5d; border-radius: 6px; padding: 8px 16px; }'
            'QPushButton:checked { background: #2a5a2a; color: #88ff88;'
            ' border: 1px solid #4caf50; }'
            'QPushButton:hover { background: #3d3d4d; }')
        icon_row.addWidget(self._default_btn)
        lay.addLayout(icon_row)

        # Action buttons
        actions = QHBoxLayout()

        update_btn = QPushButton('📐 Update Layout to Current')
        update_btn.setMinimumHeight(44)
        update_btn.setStyleSheet(
            'QPushButton { background: #2a4a6a; color: #aaccff;'
            ' border: 1px solid #4488cc; border-radius: 6px; padding: 8px 16px;'
            ' font-weight: bold; }'
            'QPushButton:hover { background: #356e9e; }')
        update_btn.clicked.connect(self._on_update)
        actions.addWidget(update_btn)

        del_btn = QPushButton('🗑 Delete')
        del_btn.setMinimumHeight(44)
        del_btn.setStyleSheet(
            'QPushButton { background: #5a2a2a; color: #ffaaaa;'
            ' border: 1px solid #cc4444; border-radius: 6px; padding: 8px 16px;'
            ' font-weight: bold; }'
            'QPushButton:hover { background: #7a3a3a; }')
        del_btn.clicked.connect(self._on_delete)
        actions.addWidget(del_btn)
        lay.addLayout(actions)

        # Save / Cancel
        bbox = QDialogButtonBox(QDialogButtonBox.StandardButton.Save |
                                QDialogButtonBox.StandardButton.Cancel)
        bbox.button(QDialogButtonBox.StandardButton.Save).setMinimumHeight(40)
        bbox.button(QDialogButtonBox.StandardButton.Cancel).setMinimumHeight(40)
        bbox.accepted.connect(self._validate_and_accept)
        bbox.rejected.connect(self.reject)
        lay.addWidget(bbox)

    def _choose_icon(self):
        dlg = IconChooserDialog(self, self._icon_stem)
        if dlg.exec() == QDialog.DialogCode.Accepted:
            self._icon_stem = dlg.chosen_icon()
            self._icon_btn.setIcon(load_icon(self._icon_stem, 48))

    def _on_update(self):
        self._action = 'update'
        self.accept()

    def _on_delete(self):
        reply = QMessageBox.question(
            self, 'Delete View',
            'Are you sure you want to delete this view?',
            QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No)
        if reply == QMessageBox.StandardButton.Yes:
            self._action = 'delete'
            self.accept()

    def _validate_and_accept(self):
        name = self._name_edit.text().strip()
        if not name:
            self._name_edit.setFocus()
            return
        self._action = 'save'
        self.accept()

    def result_action(self) -> str:
        return self._action

    def result_data(self):
        return (self._name_edit.text().strip(),
                self._icon_stem,
                self._default_btn.isChecked())
