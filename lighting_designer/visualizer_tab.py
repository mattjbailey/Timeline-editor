"""
Visualizer Tab — complete UI for the Visualizer feature in Lighting Designer.

Provides a tab with:
- Top: live preview canvas
- Bottom: paged grid of draggable buttons (effects & video assignments)
- Fullscreen output to a second monitor
- Effect creation/editing dialogs
- Spatial DMX mapping controls
- MIDI learn support
"""

from __future__ import annotations

import os
import random
import uuid
from typing import Optional, TYPE_CHECKING

# Import shared file-based logger
try:
    from .visualizer_engine import _viz_log
except ImportError:
    from visualizer_engine import _viz_log

from PyQt6.QtWidgets import (
    QWidget, QVBoxLayout, QHBoxLayout, QLabel, QPushButton, QComboBox,
    QTabWidget, QScrollArea, QMenu, QDialog, QFormLayout, QLineEdit,
    QSpinBox, QDoubleSpinBox, QCheckBox, QSlider, QColorDialog,
    QFileDialog, QSizePolicy, QSplitter, QGroupBox, QApplication,
    QLayout, QStyle, QFrame, QInputDialog,
)
from PyQt6.QtCore import Qt, QSize, QTimer, QRect, QMimeData, QPointF, QRectF
from PyQt6.QtGui import (
    QFont, QColor, QPainter, QPen, QBrush, QDrag, QIcon, QPixmap,
    QMouseEvent, QLinearGradient,
)

try:
    from .visualizer_engine import (
        VisualizerEngine, VisualizerCanvas, VisualizerItem, VisualizerPage,
        FullscreenOutputWindow, VideoDecoder,
        _validate_video_file, _needs_proxy, _create_video_proxy, _proxy_cache,
    )
except ImportError:
    from visualizer_engine import (
        VisualizerEngine, VisualizerCanvas, VisualizerItem, VisualizerPage,
        FullscreenOutputWindow, VideoDecoder,
        _validate_video_file, _needs_proxy, _create_video_proxy, _proxy_cache,
    )
try:
    from .visualizer_effects import (
        VisualEffectParams, VISUAL_EFFECT_REGISTRY, get_effect_names,
        create_effect, MicBeatDetector,
    )
except ImportError:
    from visualizer_effects import (
        VisualEffectParams, VISUAL_EFFECT_REGISTRY, get_effect_names,
        create_effect, MicBeatDetector,
    )

if TYPE_CHECKING:
    try:
        from .gui import LightingDesignerWindow
    except ImportError:
        from gui import LightingDesignerWindow


# ---------------------------------------------------------------------------
#  Unique name generation
# ---------------------------------------------------------------------------

# Adjectives paired with effect-type keywords to create friendly names
_NAME_ADJECTIVES = [
    "Cosmic", "Neon", "Electric", "Velvet", "Crystal", "Midnight",
    "Solar", "Lunar", "Prismatic", "Vivid", "Radiant", "Ethereal",
    "Blazing", "Frozen", "Golden", "Shadow", "Ember", "Mystic",
    "Crimson", "Azure", "Deep", "Wild", "Soft", "Bright",
    "Hyper", "Ultra", "Dreamy", "Fiery", "Stormy", "Silky",
]

_NAME_SUFFIXES = [
    "Pulse", "Wave", "Glow", "Flash", "Burst", "Rush", "Bloom",
    "Spark", "Drift", "Flow", "Fade", "Blaze", "Shift", "Vibe",
    "Streak", "Ripple", "Storm", "Flare", "Wash", "Zone",
]


def _generate_effect_name(effect_display_name: str, existing_names: set[str]) -> str:
    """Generate a unique creative name based on the effect type.

    Produces names like 'Cosmic Gradient Pulse' or 'Neon Fire Bloom'.
    Guarantees uniqueness against *existing_names* (case-insensitive).
    """
    lower_existing = {n.lower() for n in existing_names}

    # Try a few random combinations first
    for _ in range(60):
        adj = random.choice(_NAME_ADJECTIVES)
        suffix = random.choice(_NAME_SUFFIXES)
        candidate = f"{adj} {effect_display_name} {suffix}"
        if candidate.lower() not in lower_existing:
            return candidate

    # Fallback: append a number
    base = f"{random.choice(_NAME_ADJECTIVES)} {effect_display_name}"
    n = 2
    while True:
        candidate = f"{base} {n}"
        if candidate.lower() not in lower_existing:
            return candidate
        n += 1


def _get_existing_item_names(gui) -> set[str]:
    """Return set of all existing visualizer item names."""
    items = getattr(getattr(gui, 'project', None), '_visualizer_items', []) or []
    return {it.name for it in items if hasattr(it, 'name')}


def _make_unique_name(desired: str, existing_names: set[str]) -> str:
    """Ensure *desired* is unique among *existing_names* (case-insensitive).

    If it already exists, appends a number suffix.
    """
    lower_existing = {n.lower() for n in existing_names}
    if desired.lower() not in lower_existing:
        return desired
    n = 2
    while True:
        candidate = f"{desired} {n}"
        if candidate.lower() not in lower_existing:
            return candidate
        n += 1


# ---------------------------------------------------------------------------
#  Thumbnail generation & caching
# ---------------------------------------------------------------------------

def _generate_effect_thumbnail(item: VisualizerItem, width: int = 160, height: int = 120) -> QPixmap | None:
    """Render a single effect frame at t=0.5s and return as a QPixmap thumbnail."""
    try:
        effect = create_effect(item.effect_type)
        if effect is None:
            return None
        from PyQt6.QtGui import QImage, QPainter, QColor
        img = QImage(width, height, QImage.Format.Format_RGB32)
        img.fill(QColor(0, 0, 0))
        painter = QPainter(img)
        painter.setRenderHint(QPainter.RenderHint.Antialiasing)
        params = item.effect_params if item.effect_params else VisualEffectParams()
        effect.render(painter, width, height, 0.5, params)
        painter.end()
        return QPixmap.fromImage(img)
    except Exception as e:
        _viz_log(f"[VizTab] _generate_effect_thumbnail error: {e}")
        return None


def _generate_video_thumbnail(item: VisualizerItem, width: int = 160, height: int = 120) -> QPixmap | None:
    """Grab a video frame at ~10s (or 75% if shorter) and return as QPixmap."""
    try:
        if not item.video_path or not os.path.isfile(item.video_path):
            return None
        # Use cv2 directly for thumbnail — avoids VideoDecoder's async decode
        # thread which can't reliably deliver a frame synchronously.
        try:
            import cv2
        except ImportError:
            return None
        cap = cv2.VideoCapture(item.video_path)
        if not cap.isOpened():
            return None
        fps = cap.get(cv2.CAP_PROP_FPS) or 30.0
        frame_count = int(cap.get(cv2.CAP_PROP_FRAME_COUNT) or 0)
        duration = frame_count / fps if fps > 0 and frame_count > 0 else 0.0
        # Seek to 10 seconds or 75% of duration if video is shorter
        if duration > 0:
            seek_time = min(10.0, duration * 0.75)
        else:
            seek_time = 0.0
        target_frame = int(seek_time * fps) if fps > 0 else 0
        if target_frame > 0:
            cap.set(cv2.CAP_PROP_POS_FRAMES, target_frame)
        ret, frame = cap.read()
        cap.release()
        if not ret or frame is None:
            return None
        # Convert BGR to RGB for QImage
        frame_rgb = cv2.cvtColor(frame, cv2.COLOR_BGR2RGB)
        h, w = frame_rgb.shape[:2]
        bytes_per_line = 3 * w
        from PyQt6.QtGui import QImage
        qimg = QImage(frame_rgb.data, w, h, bytes_per_line,
                      QImage.Format.Format_RGB888).copy()
        pix = QPixmap.fromImage(qimg)
        return pix.scaled(width, height, Qt.AspectRatioMode.KeepAspectRatioByExpanding,
                          Qt.TransformationMode.SmoothTransformation)
    except Exception as e:
        _viz_log(f"[VizTab] _generate_video_thumbnail error: {e}")
        return None


def _get_thumbnail(gui: 'LightingDesignerWindow', item: VisualizerItem,
                   width: int = 160, height: int = 120) -> QPixmap | None:
    """Get a cached thumbnail for an item, generating if needed."""
    if not hasattr(gui, '_viz_thumbnails'):
        gui._viz_thumbnails = {}
    # Cache key includes item id + relevant fields for invalidation
    if item.source_type == "effect":
        cache_key = f"{item.id}::{item.effect_type}::{item.effect_params.to_dict() if item.effect_params else ''}"
    else:
        cache_key = f"{item.id}::{item.video_path}"
    existing = gui._viz_thumbnails.get(item.id)
    if existing:
        # Preserve manually captured thumbnails — don't regenerate
        if existing[0].startswith(f"{item.id}::captured::"):
            return existing[1]
        if existing[0] == cache_key:
            return existing[1]
    # Restore persisted custom thumbnail from item data
    if item.custom_thumbnail_b64:
        import base64
        raw = base64.b64decode(item.custom_thumbnail_b64)
        pix = QPixmap()
        pix.loadFromData(raw)
        if not pix.isNull():
            pix = pix.scaled(width, height,
                             Qt.AspectRatioMode.KeepAspectRatioByExpanding,
                             Qt.TransformationMode.SmoothTransformation)
            gui._viz_thumbnails[item.id] = (f"{item.id}::captured::persisted", pix)
            return pix
    # Generate
    if item.source_type == "effect":
        pix = _generate_effect_thumbnail(item, width, height)
    elif item.source_type == "video":
        pix = _generate_video_thumbnail(item, width, height)
    else:
        pix = None
    if pix is not None and not pix.isNull():
        # Persist the auto-generated thumbnail so it survives restart
        try:
            import base64
            from PyQt6.QtCore import QBuffer, QIODevice
            buf = QBuffer()
            buf.open(QIODevice.OpenModeFlag.WriteOnly)
            pix.save(buf, "PNG")
            item.custom_thumbnail_b64 = base64.b64encode(buf.data().data()).decode('ascii')
            buf.close()
        except Exception:
            pass
    gui._viz_thumbnails[item.id] = (cache_key, pix)
    return pix


def _invalidate_thumbnail(gui: 'LightingDesignerWindow', item_id: str):
    """Remove a cached thumbnail so it regenerates on next refresh."""
    if hasattr(gui, '_viz_thumbnails') and item_id in gui._viz_thumbnails:
        del gui._viz_thumbnails[item_id]


def _capture_thumbnail_from_preview(gui: 'LightingDesignerWindow', item: VisualizerItem):
    """Capture the current live preview frame as this item's button thumbnail."""
    engine = getattr(gui, '_viz_engine', None)
    if engine is None:
        return
    frame = getattr(engine, '_last_frame', None)
    if frame is None or frame.isNull():
        return
    # Scale the frame to button size
    pix = QPixmap.fromImage(frame).scaled(
        160, 120,
        Qt.AspectRatioMode.KeepAspectRatioByExpanding,
        Qt.TransformationMode.SmoothTransformation,
    )
    # Persist as base64 PNG on the item so it survives restart
    import base64
    from PyQt6.QtCore import QBuffer, QIODevice
    buf = QBuffer()
    buf.open(QIODevice.OpenModeFlag.WriteOnly)
    pix.save(buf, "PNG")
    item.custom_thumbnail_b64 = base64.b64encode(buf.data().data()).decode('ascii')
    buf.close()
    # Store in cache with a special key so auto-regen doesn't overwrite it
    if not hasattr(gui, '_viz_thumbnails'):
        gui._viz_thumbnails = {}
    cache_key = f"{item.id}::captured::{id(pix)}"
    gui._viz_thumbnails[item.id] = (cache_key, pix)
    _viz_log(f"[VizTab] Captured live thumbnail for item '{item.name}'")
    refresh_visualizer_tab(gui)


# ---------------------------------------------------------------------------
#  Helper: create tile button matching Execute/Shortcut tab styling
# ---------------------------------------------------------------------------

def _create_visualizer_tile(
    name: str,
    color: str = "#c97a50",
    is_selected: bool = False,
    has_midi: bool = False,
    item_id: str = "",
    tile_width: int = 160,
    tile_height: int = 120,
    thumbnail: QPixmap | None = None,
) -> 'DraggableVisualizerButton':
    """Create a styled draggable tile button for the Visualizer button grid."""
    btn = DraggableVisualizerButton(name)
    btn.setFixedSize(tile_width, tile_height)
    btn.drag_item_id = item_id

    # Measure best font size for word-wrap within tile
    try:
        from .gui import _calc_tile_font_size
    except ImportError:
        from gui import _calc_tile_font_size
    font_size = _calc_tile_font_size(name, tile_width, tile_height)

    accent_color = "#c97a50"
    bg_dark = "#2d2d2d"
    bg_medium = "#3d3d3d"
    main_bg = bg_medium
    text_color = "#ffffff"
    stripe_color = color if color else accent_color

    # The base stylesheet always uses the same thin border.
    # Active/selected/MIDI highlights are painted in paintEvent to avoid
    # stylesheet changes that trigger FlowLayout relayout & visual flicker.
    border_style = "border: 1px solid #4d4d4d;"
    if is_selected:
        _initial_border = DraggableVisualizerButton.BORDER_ACTIVE
    elif has_midi:
        _initial_border = DraggableVisualizerButton.BORDER_MIDI
    else:
        _initial_border = DraggableVisualizerButton.BORDER_NORMAL

    btn.setStyleSheet(f"""
        QPushButton {{
            background: {
                'transparent' if thumbnail is not None else
                f"qlineargradient(x1:0, y1:0, x2:0, y2:1, stop:0 {main_bg}, stop:0.85 {main_bg}, stop:0.86 {stripe_color}, stop:1 {stripe_color})"
            };
            color: {text_color};
            font-size: {font_size}px;
            font-weight: 600;
            {border_style}
            border-radius: 6px;
            padding: 12px 8px 20px 8px;
        }}
        QPushButton:hover {{
            background: {
                'rgba(69, 69, 69, 120)' if thumbnail is not None else
                f"qlineargradient(x1:0, y1:0, x2:0, y2:1, stop:0 #454545, stop:0.85 #454545, stop:0.86 {accent_color}, stop:1 {accent_color})"
            };
        }}
        QPushButton:pressed {{
            background: {
                'rgba(85, 85, 85, 120)' if thumbnail is not None else
                "qlineargradient(x1:0, y1:0, x2:0, y2:1, stop:0 #555555, stop:0.85 #555555, stop:0.86 #ff8844, stop:1 #ff8844)"
            };
        }}
    """)

    if item_id:
        btn.setProperty("item_id", item_id)
    if thumbnail is not None:
        btn._thumbnail = thumbnail
    btn._tile_font_size = font_size
    btn._border_state = _initial_border
    return btn


# ---------------------------------------------------------------------------
#  Draggable button
# ---------------------------------------------------------------------------

class DraggableVisualizerButton(QPushButton):
    """Draggable button for the Visualizer grid."""

    # Border state constants — rendered in paintEvent, never via stylesheet
    BORDER_NORMAL = 0
    BORDER_ACTIVE = 1      # green solid — currently playing
    BORDER_SELECTED = 2    # cyan dashed — multi-select
    BORDER_MIDI = 3        # grey solid — MIDI mapped

    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.drag_start_pos = None
        self.drag_item_id: str | None = None
        self._thumbnail: QPixmap | None = None
        self._input_subtitle: str | None = None  # optional second-line subtitle
        self._border_state: int = self.BORDER_NORMAL

    def set_border_state(self, state: int):
        """Change border style and repaint — no stylesheet change, no relayout."""
        if self._border_state != state:
            self._border_state = state
            self.update()  # schedule repaint only, NOT relayout

    def paintEvent(self, event):
        """Paint thumbnail background and word-wrapped text."""
        from PyQt6.QtWidgets import QStylePainter, QStyleOptionButton, QStyle
        from PyQt6.QtGui import QFont, QPen

        if self._thumbnail is not None:
            p = QPainter(self)
            p.drawPixmap(self.rect(), self._thumbnail)
            p.fillRect(self.rect(), QColor(0, 0, 0, 140))
            p.end()

        # Draw button chrome (background, border) without built-in text
        sp = QStylePainter(self)
        opt = QStyleOptionButton()
        self.initStyleOption(opt)
        opt.text = ""  # suppress Qt's single-line text draw
        sp.drawControl(QStyle.ControlElement.CE_PushButton, opt)

        # Draw selection/active border on top — purely visual, no layout impact
        bs = self._border_state
        if bs == self.BORDER_ACTIVE:
            pen = QPen(QColor("#00ff00"), 3)
            pen.setJoinStyle(Qt.PenJoinStyle.RoundJoin)
            sp.setPen(pen)
            sp.drawRoundedRect(self.rect().adjusted(1, 1, -1, -1), 6, 6)
        elif bs == self.BORDER_SELECTED:
            pen = QPen(QColor("#00ccff"), 3, Qt.PenStyle.DashLine)
            pen.setJoinStyle(Qt.PenJoinStyle.RoundJoin)
            sp.setPen(pen)
            sp.drawRoundedRect(self.rect().adjusted(1, 1, -1, -1), 6, 6)
        elif bs == self.BORDER_MIDI:
            pen = QPen(QColor("#888888"), 3)
            pen.setJoinStyle(Qt.PenJoinStyle.RoundJoin)
            sp.setPen(pen)
            sp.drawRoundedRect(self.rect().adjusted(1, 1, -1, -1), 6, 6)
        # BORDER_NORMAL: the stylesheet border is sufficient

        # Draw word-wrapped text ourselves
        font_size = getattr(self, '_tile_font_size', 12)
        font = QFont('Segoe UI', font_size)
        font.setWeight(QFont.Weight.DemiBold)
        font.setPixelSize(font_size)
        sp.setFont(font)
        sp.setPen(opt.palette.buttonText().color())

        subtitle = getattr(self, '_input_subtitle', None)
        if subtitle:
            # Two-part layout: name in upper area, subtitle smaller below
            sub_size = max(font_size - 3, 7)
            # Name region: top portion
            name_rect = QRect(8, 6, self.width() - 16, self.height() - 42)
            sp.drawText(name_rect,
                        Qt.AlignmentFlag.AlignHCenter | Qt.AlignmentFlag.AlignBottom |
                        Qt.TextFlag.TextWordWrap,
                        self.text())
            # Subtitle region: smaller, just above the accent stripe
            sub_font = QFont('Segoe UI', sub_size)
            sub_font.setPixelSize(sub_size)
            sp.setFont(sub_font)
            sp.setPen(QColor("#aaaaaa"))
            sub_rect = QRect(8, self.height() - 36, self.width() - 16, 18)
            sp.drawText(sub_rect,
                        Qt.AlignmentFlag.AlignHCenter | Qt.AlignmentFlag.AlignTop,
                        subtitle)
        else:
            # Standard single-block word-wrapped text
            cr = QRect(8, 8, self.width() - 16, self.height() - 28)
            sp.drawText(cr,
                        Qt.AlignmentFlag.AlignCenter | Qt.TextFlag.TextWordWrap,
                        self.text())
        sp.end()

    def mousePressEvent(self, event):
        if event.button() == Qt.MouseButton.RightButton:
            event.ignore()
            return
        if event.button() == Qt.MouseButton.LeftButton:
            self.drag_start_pos = event.pos()
        super().mousePressEvent(event)

    def mouseMoveEvent(self, event):
        if (event.buttons() == Qt.MouseButton.LeftButton
                and self.drag_start_pos is not None
                and self.drag_item_id is not None):
            distance = (event.pos() - self.drag_start_pos).manhattanLength()
            if distance > 10:
                drag = QDrag(self)
                mime_data = QMimeData()
                mime_data.setText(f'viz_item:{self.drag_item_id}')
                drag.setMimeData(mime_data)
                pixmap = self.grab()
                drag.setPixmap(pixmap)
                drag.setHotSpot(self.drag_start_pos)
                drag.exec(Qt.DropAction.MoveAction)
                return
        super().mouseMoveEvent(event)

    def mouseReleaseEvent(self, event):
        if event.button() == Qt.MouseButton.RightButton:
            event.ignore()
            return
        self.drag_start_pos = None
        try:
            try:
                import sip
            except ImportError:
                from PyQt6 import sip
            if sip.isdeleted(self):
                return
        except Exception:
            pass
        try:
            super().mouseReleaseEvent(event)
        except (RuntimeError, SystemError):
            pass  # wrapped C/C++ object deleted


# ---------------------------------------------------------------------------
#  Drop container (reordering support)
# ---------------------------------------------------------------------------

class VisualizerDropContainer(QWidget):
    """Container that accepts drag-and-drop reordering of visualizer buttons."""

    def __init__(self, parent, page_ref: VisualizerPage, gui_ref: 'LightingDesignerWindow'):
        super().__init__(parent)
        self.page_ref = page_ref
        self.gui_ref = gui_ref
        self.setAcceptDrops(True)

    def dragEnterEvent(self, event):
        if event.mimeData().hasText() and event.mimeData().text().startswith('viz_item:'):
            event.acceptProposedAction()

    def dragMoveEvent(self, event):
        if event.mimeData().hasText() and event.mimeData().text().startswith('viz_item:'):
            event.acceptProposedAction()

    def dropEvent(self, event):
        if event.mimeData().hasText() and event.mimeData().text().startswith('viz_item:'):
            dragged_id = event.mimeData().text().replace('viz_item:', '')
            if dragged_id in self.page_ref.item_ids:
                from PyQt6.QtCore import QPoint
                drop_pos = QPoint(int(event.position().x()), int(event.position().y()))
                target_widget = self.childAt(drop_pos)
                if target_widget and hasattr(target_widget, 'drag_item_id'):
                    target_id = target_widget.drag_item_id
                    if target_id and target_id != dragged_id:
                        try:
                            from_idx = self.page_ref.item_ids.index(dragged_id)
                            to_idx = self.page_ref.item_ids.index(target_id)
                            self.page_ref.item_ids[from_idx], self.page_ref.item_ids[to_idx] = \
                                self.page_ref.item_ids[to_idx], self.page_ref.item_ids[from_idx]
                            if hasattr(self.gui_ref, '_mark_dirty'):
                                self.gui_ref._mark_dirty()
                            QTimer.singleShot(0, lambda: refresh_visualizer_tab(self.gui_ref))
                        except ValueError:
                            pass
            event.acceptProposedAction()


# ---------------------------------------------------------------------------
#  Effect Editor Dialog
# ---------------------------------------------------------------------------

class EffectEditorDialog(QDialog):
    """Dialog for creating/editing a visual effect item."""

    def __init__(self, parent=None, item: VisualizerItem | None = None):
        super().__init__(parent)
        self.setWindowTitle("Edit Visualizer Effect" if item else "Create Visualizer Effect")
        self.setMinimumSize(700, 720)
        self.resize(900, 860)
        self.setStyleSheet("""
            QDialog { background-color: #1e1e1e; color: #ffffff; }
            QLabel { color: #cccccc; font-size: 12px; }
            QLineEdit, QComboBox, QSpinBox, QDoubleSpinBox {
                background-color: #2d2d2d; color: #ffffff; border: 1px solid #4d4d4d;
                border-radius: 4px; padding: 3px 6px; min-height: 22px; font-size: 12px;
            }
            QComboBox { padding-right: 20px; }
            QComboBox::drop-down {
                width: 26px; subcontrol-origin: padding; subcontrol-position: center right;
                border-left: 1px solid #4d4d4d; background: #353535;
            }
            QComboBox::down-arrow {
                width: 0px; height: 0px;
                border-left: 5px solid transparent; border-right: 5px solid transparent;
                border-top: 6px solid #cccccc;
            }
            QComboBox::down-arrow:hover { border-top-color: #c97a50; }
            QComboBox QAbstractItemView {
                background-color: #2d2d2d; color: #ffffff; selection-background-color: #c97a50;
                border: 1px solid #4d4d4d; padding: 2px; min-height: 22px;
            }
            QComboBox QAbstractItemView::item { min-height: 24px; padding: 3px; }
            QSpinBox::up-button, QSpinBox::down-button,
            QDoubleSpinBox::up-button, QDoubleSpinBox::down-button {
                width: 22px; height: 12px;
            }
            QCheckBox { color: #cccccc; font-size: 12px; spacing: 6px; }
            QCheckBox::indicator { width: 18px; height: 18px; border-radius: 3px;
                                   border: 1px solid #4d4d4d; background: #2d2d2d; }
            QCheckBox::indicator:checked { background: #c97a50; border-color: #c97a50; }
            QGroupBox { color: #c97a50; border: 1px solid #4d4d4d; border-radius: 5px;
                        margin-top: 8px; padding: 14px 8px 6px 8px; font-size: 12px;
                        font-weight: bold; }
            QGroupBox::title { subcontrol-origin: margin; left: 10px; padding: 0 6px; }
            QPushButton {
                background-color: #3d3d3d; color: #ffffff; border: 1px solid #4d4d4d;
                border-radius: 5px; padding: 5px 12px; min-height: 26px; font-size: 12px;
            }
            QPushButton:hover { background-color: #4d4d4d; border-color: #c97a50; }
            QSlider { min-height: 24px; }
            QSlider::groove:horizontal { background: #3d3d3d; height: 8px; border-radius: 4px; }
            QSlider::handle:horizontal { background: #c97a50; width: 18px; height: 18px;
                                          margin: -5px 0; border-radius: 9px; }
        """)

        self._is_new = item is None
        self._item = item or VisualizerItem()
        self._gui = parent  # reference to main window for name uniqueness
        self._colors = list(self._item.effect_params.colors) if self._item.effect_params else ["#ff0000", "#00ff00", "#0000ff"]
        self._setup_ui()
        self._load_from_item()
        # For new items, auto-generate a name based on the selected effect
        if self._is_new:
            self._auto_generate_name()

    def _setup_ui(self):
        outer = QVBoxLayout(self)
        outer.setSpacing(0)
        outer.setContentsMargins(0, 0, 0, 0)

        # Direct body (no scroll) ------------------------------------------
        body = QWidget()
        layout = QVBoxLayout(body)
        layout.setSpacing(6)
        layout.setContentsMargins(12, 10, 12, 4)
        outer.addWidget(body, 1)

        # --- Name + Source (same row) ---------------------------------------
        top_row = QHBoxLayout(); top_row.setSpacing(10)
        name_col = QVBoxLayout(); name_col.setSpacing(2)
        name_col.addWidget(self._section_label("Name"))
        self.name_edit = QLineEdit()
        self.name_edit.setPlaceholderText("Effect name")
        # Track manual edits to stop auto-generating names
        self.name_edit.textEdited.connect(self._on_name_manually_edited)
        name_col.addWidget(self.name_edit)
        top_row.addLayout(name_col, 2)
        src_col = QVBoxLayout(); src_col.setSpacing(2)
        src_col.addWidget(self._section_label("Source"))
        self.source_combo = QComboBox()
        self.source_combo.addItems(["Effect", "Video File", "Audio File"])
        self.source_combo.currentIndexChanged.connect(self._on_source_changed)
        src_col.addWidget(self.source_combo)
        top_row.addLayout(src_col, 1)
        layout.addLayout(top_row)

        # -- Video section ---------------------------------------------------
        self.video_group = QGroupBox("Video Settings")
        vg = QVBoxLayout(self.video_group)
        vg.setSpacing(4)
        file_row = QHBoxLayout(); file_row.setSpacing(6)
        self.video_path_edit = QLineEdit()
        self.video_path_edit.setReadOnly(True)
        self.video_path_edit.setPlaceholderText("No video selected")
        file_row.addWidget(self.video_path_edit, 1)
        browse_btn = QPushButton("📂 Browse…")
        browse_btn.setFixedWidth(90)
        browse_btn.clicked.connect(self._browse_video)
        file_row.addWidget(browse_btn)
        self.loop_check = QCheckBox("Loop")
        self.loop_check.setChecked(True)
        file_row.addWidget(self.loop_check)
        vg.addLayout(file_row)
        layout.addWidget(self.video_group)

        # -- Effect section --------------------------------------------------
        self.effect_group = QGroupBox("Effect Settings")
        eg = QVBoxLayout(self.effect_group)
        eg.setSpacing(4)

        # Effect type + Direction (same row)
        type_dir_row = QHBoxLayout(); type_dir_row.setSpacing(10)
        tc = QVBoxLayout(); tc.setSpacing(1)
        tc.addWidget(QLabel("Effect Type:"))

        # Search field that filters the combo below
        self._effect_search = QLineEdit()
        self._effect_search.setPlaceholderText("\U0001f50d Search effects...")
        self._effect_search.setClearButtonEnabled(True)
        tc.addWidget(self._effect_search)

        # Standard (non-editable) combo — dropdown always works
        self.effect_combo = QComboBox()
        self.effect_combo.setMaxVisibleItems(20)
        self._all_effects = get_effect_names()  # cache full list
        for etype, display_name, desc in self._all_effects:
            self.effect_combo.addItem(display_name, etype)
        self.effect_combo.setToolTip("Select an effect from the list")
        tc.addWidget(self.effect_combo)

        # Wire up search filtering
        self._effect_search.textChanged.connect(self._filter_effect_combo)

        type_dir_row.addLayout(tc, 2)
        dc = QVBoxLayout(); dc.setSpacing(1)
        dc.addWidget(QLabel("Direction:"))
        self.direction_combo = QComboBox()
        self.direction_combo.addItems(["forward", "reverse", "bounce"])
        dc.addWidget(self.direction_combo)
        type_dir_row.addLayout(dc, 1)
        eg.addLayout(type_dir_row)

        # Speed + Intensity (same row)
        si_row = QHBoxLayout(); si_row.setSpacing(10)
        sc = QVBoxLayout(); sc.setSpacing(1)
        sc.addWidget(QLabel("Speed:"))
        self.speed_slider = QSlider(Qt.Orientation.Horizontal)
        self.speed_slider.setRange(1, 300)
        self.speed_slider.setValue(100)
        self.speed_label = QLabel("1.0x")
        self.speed_label.setFixedWidth(36)
        self.speed_label.setAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
        self.speed_slider.valueChanged.connect(lambda v: self.speed_label.setText(f"{v / 100:.1f}x"))
        sr = QHBoxLayout(); sr.setSpacing(4)
        sr.addWidget(self.speed_slider, 1)
        sr.addWidget(self.speed_label)
        sc.addLayout(sr)
        si_row.addLayout(sc, 1)
        ic = QVBoxLayout(); ic.setSpacing(1)
        ic.addWidget(QLabel("Intensity:"))
        self.intensity_slider = QSlider(Qt.Orientation.Horizontal)
        self.intensity_slider.setRange(0, 100)
        self.intensity_slider.setValue(100)
        self.intensity_label = QLabel("100%")
        self.intensity_label.setFixedWidth(36)
        self.intensity_label.setAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
        self.intensity_slider.valueChanged.connect(lambda v: self.intensity_label.setText(f"{v}%"))
        ir = QHBoxLayout(); ir.setSpacing(4)
        ir.addWidget(self.intensity_slider, 1)
        ir.addWidget(self.intensity_label)
        ic.addLayout(ir)
        si_row.addLayout(ic, 1)
        eg.addLayout(si_row)

        # Line count + thickness + particle count (sliders)
        pair1 = QHBoxLayout(); pair1.setSpacing(10)
        col1 = QVBoxLayout(); col1.setSpacing(1)
        col1.addWidget(QLabel("Lines:"))
        self.line_count_slider = QSlider(Qt.Orientation.Horizontal)
        self.line_count_slider.setRange(1, 100)
        self.line_count_slider.setValue(5)
        self.line_count_label = QLabel("5")
        self.line_count_label.setFixedWidth(30)
        self.line_count_label.setAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
        self.line_count_slider.valueChanged.connect(lambda v: self.line_count_label.setText(str(v)))
        lr = QHBoxLayout(); lr.setSpacing(4)
        lr.addWidget(self.line_count_slider, 1)
        lr.addWidget(self.line_count_label)
        col1.addLayout(lr)
        pair1.addLayout(col1, 1)
        col2 = QVBoxLayout(); col2.setSpacing(1)
        col2.addWidget(QLabel("Thickness:"))
        self.line_thickness_slider = QSlider(Qt.Orientation.Horizontal)
        self.line_thickness_slider.setRange(1, 50)
        self.line_thickness_slider.setValue(4)
        self.line_thickness_label = QLabel("4")
        self.line_thickness_label.setFixedWidth(30)
        self.line_thickness_label.setAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
        self.line_thickness_slider.valueChanged.connect(lambda v: self.line_thickness_label.setText(str(v)))
        tr = QHBoxLayout(); tr.setSpacing(4)
        tr.addWidget(self.line_thickness_slider, 1)
        tr.addWidget(self.line_thickness_label)
        col2.addLayout(tr)
        pair1.addLayout(col2, 1)
        col3 = QVBoxLayout(); col3.setSpacing(1)
        col3.addWidget(QLabel("Particles:"))
        self.particle_slider = QSlider(Qt.Orientation.Horizontal)
        self.particle_slider.setRange(5, 500)
        self.particle_slider.setValue(80)
        self.particle_label = QLabel("80")
        self.particle_label.setFixedWidth(30)
        self.particle_label.setAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
        self.particle_slider.valueChanged.connect(lambda v: self.particle_label.setText(str(v)))
        pr = QHBoxLayout(); pr.setSpacing(4)
        pr.addWidget(self.particle_slider, 1)
        pr.addWidget(self.particle_label)
        col3.addLayout(pr)
        pair1.addLayout(col3, 1)
        eg.addLayout(pair1)

        # Density + Scale / Zoom (same row)
        den_row = QHBoxLayout(); den_row.setSpacing(10)
        dens_col = QVBoxLayout(); dens_col.setSpacing(1)
        dens_col.addWidget(QLabel("Density:"))
        self.density_slider = QSlider(Qt.Orientation.Horizontal)
        self.density_slider.setRange(0, 100)
        self.density_slider.setValue(50)
        self.density_label = QLabel("0.50")
        self.density_label.setFixedWidth(36)
        self.density_label.setAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
        self.density_slider.valueChanged.connect(lambda v: self.density_label.setText(f"{v / 100:.2f}"))
        dr = QHBoxLayout(); dr.setSpacing(4)
        dr.addWidget(self.density_slider, 1)
        dr.addWidget(self.density_label)
        dens_col.addLayout(dr)
        den_row.addLayout(dens_col, 1)
        zoom_col = QVBoxLayout(); zoom_col.setSpacing(1)
        zoom_col.addWidget(QLabel("Zoom:"))
        self.scale_slider = QSlider(Qt.Orientation.Horizontal)
        self.scale_slider.setRange(10, 500)
        self.scale_slider.setValue(100)
        self.scale_label = QLabel("1.00x")
        self.scale_label.setFixedWidth(40)
        self.scale_label.setAlignment(Qt.AlignmentFlag.AlignRight | Qt.AlignmentFlag.AlignVCenter)
        self.scale_slider.valueChanged.connect(lambda v: self.scale_label.setText(f"{v / 100:.2f}x"))
        zr = QHBoxLayout(); zr.setSpacing(4)
        zr.addWidget(self.scale_slider, 1)
        zr.addWidget(self.scale_label)
        zoom_col.addLayout(zr)
        den_row.addLayout(zoom_col, 1)
        eg.addLayout(den_row)

        # Rounded caps + Silence fade
        round_row = QHBoxLayout(); round_row.setSpacing(10)
        self.rounded_check = QCheckBox("Rounded caps")
        round_row.addWidget(self.rounded_check)
        self.silence_fade_check = QCheckBox("Fade on silence (3 s)")
        self.silence_fade_check.setToolTip(
            "Fade the effect to black when no audio is detected for 3 seconds"
        )
        round_row.addWidget(self.silence_fade_check)
        round_row.addStretch()
        eg.addLayout(round_row)

        # Custom text (used by text-based effects like Scrolling Text, Countdown, etc.)
        self._text_row_widget = QWidget()
        text_row = QHBoxLayout(self._text_row_widget); text_row.setSpacing(6); text_row.setContentsMargins(0, 0, 0, 0)
        text_row.addWidget(QLabel("Custom Text:"))
        self.custom_text_edit = QLineEdit()
        self.custom_text_edit.setPlaceholderText("Text for text-based effects")
        self.custom_text_edit.setMaxLength(200)
        text_row.addWidget(self.custom_text_edit, 1)
        self._text_row_widget.setVisible(False)  # hidden by default
        eg.addWidget(self._text_row_widget)

        # Colors + Button Color (compact row)
        colors_header = QHBoxLayout(); colors_header.setSpacing(6)
        colors_header.addWidget(QLabel("Colors:"))
        self.add_color_btn = QPushButton("+ Add")
        self.add_color_btn.setFixedWidth(60)
        self.add_color_btn.setStyleSheet("min-height: 22px; padding: 2px 6px;")
        self.add_color_btn.clicked.connect(self._add_color)
        self.clear_colors_btn = QPushButton("Reset")
        self.clear_colors_btn.setFixedWidth(60)
        self.clear_colors_btn.setStyleSheet("min-height: 22px; padding: 2px 6px;")
        self.clear_colors_btn.clicked.connect(self._clear_colors)
        colors_header.addWidget(self.add_color_btn)
        colors_header.addWidget(self.clear_colors_btn)
        colors_header.addStretch()
        colors_header.addWidget(QLabel("Btn:"))
        self.color_btn = QPushButton()
        self.color_btn.setFixedSize(36, 24)
        self.color_btn.clicked.connect(self._pick_button_color)
        self._button_color = self._item.color or "#c97a50"
        self.color_btn.setStyleSheet(f"background-color: {self._button_color}; border: 2px solid #666; border-radius: 4px; min-height: 0;")
        colors_header.addWidget(self.color_btn)
        eg.addLayout(colors_header)

        self.colors_widget = QWidget()
        self.colors_layout = QHBoxLayout(self.colors_widget)
        self.colors_layout.setContentsMargins(0, 2, 0, 2)
        self.colors_layout.setSpacing(4)
        eg.addWidget(self.colors_widget)

        layout.addWidget(self.effect_group)

        # -- Preview area ----------------------------------------------------
        preview_group = QGroupBox("Preview")
        pv = QVBoxLayout(preview_group)
        pv.setSpacing(4)
        self._preview_canvas = VisualizerCanvas()
        self._preview_canvas.setMinimumHeight(280)
        pv.addWidget(self._preview_canvas, 1)

        preview_btns = QHBoxLayout(); preview_btns.setSpacing(8)
        self._preview_play_btn = QPushButton("▶  Preview")
        self._preview_play_btn.clicked.connect(self._toggle_preview)
        self._preview_stop_btn = QPushButton("⏹  Stop")
        self._preview_stop_btn.clicked.connect(self._stop_preview)
        preview_btns.addWidget(self._preview_play_btn, 1)
        preview_btns.addWidget(self._preview_stop_btn, 1)
        pv.addLayout(preview_btns)
        layout.addWidget(preview_group, 1)

        # -- OK / Cancel (fixed at bottom, outside scroll) --------------------
        btn_bar = QWidget()
        btn_bar.setStyleSheet("background-color: #252526; border-top: 1px solid #3d3d3d;")
        bb = QHBoxLayout(btn_bar)
        bb.setContentsMargins(12, 6, 12, 6)
        bb.setSpacing(10)
        bb.addStretch()
        ok_btn = QPushButton("💾  Save")
        ok_btn.setStyleSheet("background-color: #c97a50; color: #ffffff; font-weight: bold;"
                             " min-width: 90px; min-height: 30px; font-size: 13px;")
        ok_btn.clicked.connect(self.accept)
        cancel_btn = QPushButton("Cancel")
        cancel_btn.setStyleSheet("min-width: 90px; min-height: 30px; font-size: 13px;")
        cancel_btn.clicked.connect(self.reject)
        bb.addWidget(ok_btn)
        bb.addWidget(cancel_btn)
        outer.addWidget(btn_bar)

        # Preview engine
        self._preview_engine = VisualizerEngine()
        self._preview_engine.set_preview_canvas(self._preview_canvas)
        # Provide project fixtures so fixture-aware effects work in preview
        gui = self._gui
        if gui and hasattr(gui, 'project') and gui.project and hasattr(gui.project, 'fixtures'):
            self._preview_engine.set_project_fixtures(gui.project.fixtures)
        self._previewing = False
        self._main_engine_connected = False  # tracks frame forwarding

        # Live-update preview when any parameter changes
        self.effect_combo.currentIndexChanged.connect(self._on_param_changed)
        self.effect_combo.currentIndexChanged.connect(self._update_text_visibility)
        # Auto-update name when effect type changes (only for new items)
        self.effect_combo.currentIndexChanged.connect(self._on_effect_type_changed)
        self.speed_slider.valueChanged.connect(self._on_param_changed)
        self.intensity_slider.valueChanged.connect(self._on_param_changed)
        self.direction_combo.currentIndexChanged.connect(self._on_param_changed)
        self.line_count_slider.valueChanged.connect(self._on_param_changed)
        self.line_thickness_slider.valueChanged.connect(self._on_param_changed)
        self.particle_slider.valueChanged.connect(self._on_param_changed)
        self.density_slider.valueChanged.connect(self._on_param_changed)
        self.scale_slider.valueChanged.connect(self._on_param_changed)
        self.rounded_check.toggled.connect(self._on_param_changed)
        self.custom_text_edit.textChanged.connect(self._on_param_changed)

        self._refresh_color_swatches()
        self._update_text_visibility()

    # -- Effect types that use the Custom Text field -------------------------
    _TEXT_EFFECTS = {
        'scrolling_text', 'countdown', 'text_wave', 'morse_code',
        'text_explode', 'digital_clock',
    }

    def _filter_effect_combo(self, text: str):
        """Rebuild the effect combo to show only items matching *text*."""
        prev_data = self.effect_combo.currentData()  # preserve selection
        self.effect_combo.blockSignals(True)
        self.effect_combo.clear()
        needle = text.strip().lower()
        for etype, display_name, _desc in self._all_effects:
            if needle and needle not in display_name.lower():
                continue
            self.effect_combo.addItem(display_name, etype)
        # Try to restore previous selection
        if prev_data:
            idx = self.effect_combo.findData(prev_data)
            if idx >= 0:
                self.effect_combo.setCurrentIndex(idx)
        self.effect_combo.blockSignals(False)

    def _update_text_visibility(self, *_args):
        """Show the Custom Text field only for effects that use it."""
        etype = self.effect_combo.currentData() or ''
        self._text_row_widget.setVisible(etype in self._TEXT_EFFECTS)

    def _auto_generate_name(self):
        """Set the name field to a generated name based on the current effect type."""
        display_name = self.effect_combo.currentText() or "Effect"
        existing = _get_existing_item_names(self._gui) if self._gui else set()
        name = _generate_effect_name(display_name, existing)
        self.name_edit.setText(name)
        # Track that we auto-generated so we know to re-generate on type change
        self._name_was_auto = True

    def _on_effect_type_changed(self, *_args):
        """Re-generate the name when the effect type combo changes, if the user
        hasn't manually edited the name field.  Also apply per-effect default speed."""
        # Apply per-effect default speed (e.g. LaserShowEffect.default_speed = 0)
        effect_key = self.effect_combo.currentData()
        if effect_key:
            try:
                from .visualizer_effects import VISUAL_EFFECT_REGISTRY
            except ImportError:
                from visualizer_effects import VISUAL_EFFECT_REGISTRY
            cls = VISUAL_EFFECT_REGISTRY.get(effect_key)
            ds = getattr(cls, 'default_speed', None) if cls else None
            if ds is not None:
                self.speed_slider.setValue(int(ds * 100))

        if not self._is_new:
            return
        # Only auto-update if the name still looks auto-generated
        if getattr(self, '_name_was_auto', False):
            self._auto_generate_name()

    def _on_name_manually_edited(self, text: str):
        """Called when the user types in the name field (not programmatic changes)."""
        self._name_was_auto = False

    @staticmethod
    def _section_label(text: str) -> QLabel:
        lbl = QLabel(text)
        lbl.setStyleSheet("color: #c97a50; font-weight: bold; font-size: 12px; padding-top: 2px;")
        return lbl

    def _load_from_item(self):
        """Populate UI from existing item."""
        self.name_edit.setText(self._item.name)
        _src_idx = {"effect": 0, "video": 1, "audio": 2}.get(self._item.source_type, 1)
        self.source_combo.setCurrentIndex(_src_idx)
        self.video_path_edit.setText(self._item.video_path)
        self.loop_check.setChecked(self._item.loop)
        self._button_color = self._item.color or "#c97a50"
        self.color_btn.setStyleSheet(f"background-color: {self._button_color}; border: 2px solid #666; border-radius: 6px; min-height: 0;")

        # Effect params
        if self._item.effect_params:
            p = self._item.effect_params
            etype = self._item.effect_type
            idx = self.effect_combo.findData(etype)
            if idx < 0 and etype and etype.startswith("fixture_") and not etype.startswith("fixture_aware_"):
                # Legacy key migration
                idx = self.effect_combo.findData(etype.replace("fixture_", "fixture_aware_", 1))
            if idx >= 0:
                self.effect_combo.setCurrentIndex(idx)
            self.speed_slider.setValue(int(p.speed * 100))
            self.intensity_slider.setValue(int(p.intensity * 100))
            dir_idx = self.direction_combo.findText(p.direction)
            if dir_idx >= 0:
                self.direction_combo.setCurrentIndex(dir_idx)
            self.line_count_slider.setValue(p.line_count)
            self.line_thickness_slider.setValue(p.line_thickness)
            self.particle_slider.setValue(p.particle_count)
            self.density_slider.setValue(int(p.density * 100))
            self.scale_slider.setValue(int(p.scale * 100))
            self.rounded_check.setChecked(p.rounded)
            self.silence_fade_check.setChecked(getattr(p, 'silence_fade', False))
            self.custom_text_edit.setText(p.custom.get('text', ''))
            self._colors = list(p.colors)
            self._refresh_color_swatches()

        self._on_source_changed()
        self._update_text_visibility()

    def _on_source_changed(self):
        idx = self.source_combo.currentIndex()
        is_file = idx in (1, 2)  # Video File or Audio File
        self.video_group.setVisible(is_file)
        self.effect_group.setVisible(not is_file)
        # Update the browse button label and placeholder to match
        if idx == 2:
            self.video_path_edit.setPlaceholderText("No audio file selected")
        else:
            self.video_path_edit.setPlaceholderText("No video selected")

    def _browse_video(self):
        import os
        start_dir = os.path.dirname(self.video_path_edit.text()) if self.video_path_edit.text() else ""
        if self.source_combo.currentIndex() == 2:
            # Audio item — show audio formats
            path, _ = QFileDialog.getOpenFileName(
                self, "Select Audio File", start_dir,
                "Audio Files (*.mp3 *.wav *.flac *.ogg *.aac *.m4a *.wma *.opus *.mp4 *.m4v);;All Files (*)"
            )
        else:
            path, _ = QFileDialog.getOpenFileName(
                self, "Select Video File", start_dir,
                "Video Files (*.mp4 *.avi *.mov *.mkv *.wmv *.webm *.flv *.ts *.m4v "
                "*.mpg *.mpeg *.3gp *.ogv *.vob);;All Files (*)"
            )
        if path:
            self.video_path_edit.setText(path)

    def _pick_button_color(self):
        color = QColorDialog.getColor(QColor(self._button_color), self, "Button Color")
        if color.isValid():
            self._button_color = color.name()
            self.color_btn.setStyleSheet(f"background-color: {self._button_color}; border: 2px solid #666; border-radius: 6px; min-height: 0;")

    def _add_color(self):
        color = QColorDialog.getColor(QColor("#ffffff"), self, "Add Color")
        if color.isValid():
            self._colors.append(color.name())
            self._refresh_color_swatches()

    def _clear_colors(self):
        self._colors = ["#ff0000", "#00ff00", "#0000ff"]
        self._refresh_color_swatches()

    def _refresh_color_swatches(self):
        # Clear existing
        while self.colors_layout.count():
            child = self.colors_layout.takeAt(0)
            if child.widget():
                child.widget().deleteLater()
        # Add swatches
        for i, c in enumerate(self._colors):
            swatch = QPushButton()
            swatch.setFixedSize(36, 36)
            swatch.setStyleSheet(f"background-color: {c}; border: 2px solid #666; border-radius: 6px; min-height: 0;")
            swatch.setToolTip(f"Click to change, right-click to remove")
            # Left click to edit
            swatch.clicked.connect(lambda checked, idx=i: self._edit_color(idx))
            # Context menu to remove
            swatch.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
            swatch.customContextMenuRequested.connect(lambda pos, idx=i: self._remove_color(idx))
            self.colors_layout.addWidget(swatch)
        self.colors_layout.addStretch()
        # Update live preview with new colors
        self._on_param_changed()

    def _edit_color(self, idx: int):
        if 0 <= idx < len(self._colors):
            color = QColorDialog.getColor(QColor(self._colors[idx]), self, "Edit Color")
            if color.isValid():
                self._colors[idx] = color.name()
                self._refresh_color_swatches()

    def _remove_color(self, idx: int):
        if 0 <= idx < len(self._colors) and len(self._colors) > 1:
            self._colors.pop(idx)
            self._refresh_color_swatches()

    def _toggle_preview(self):
        if self._previewing:
            self._stop_preview()
        else:
            self._start_preview()

    def _on_param_changed(self, *_args):
        """Re-start the preview with current settings when any parameter changes."""
        if self._previewing:
            item = self.get_item()
            self._preview_engine.play(item)

    def _start_preview(self):
        # Stop any currently playing visualizer effect so the preview can
        # take over the output without competing for NDI / stage overlay.
        gui = self.parent()
        if gui is not None:
            main_engine = getattr(gui, '_viz_engine', None)
            if main_engine is not None:
                main_engine.stop()
            # Also clear the active item so button highlights reset
            if hasattr(gui, '_viz_active_item_id'):
                gui._viz_active_item_id = None
            # Stop DMX effects that may be running (they fight with the preview)
            eff_engine = getattr(gui, 'effect_engine', None)
            if eff_engine:
                if eff_engine._active_effects:
                    eff_engine.stop_all_effects_htp(blackout=True, go_home=False)
                elif eff_engine._running:
                    eff_engine.stop_effect(blackout=True, send_home=False)
        item = self.get_item()
        self._preview_engine.play(item)
        self._previewing = True
        self._preview_play_btn.setText("⏸ Pause")
        # Forward frames to the main visualizer output (fullscreen / NDI / stage overlay)
        self._connect_main_engine()

    def _stop_preview(self):
        self._disconnect_main_engine()
        self._preview_engine.stop()
        self._previewing = False
        self._preview_play_btn.setText("▶ Preview")

    # -- Main-engine forwarding helpers ----------------------------------

    def _get_main_engine(self):
        """Return the main VisualizerEngine from the parent GUI, or None."""
        gui = self.parent()
        if gui is None:
            return None
        return getattr(gui, '_viz_engine', None)

    def _connect_main_engine(self):
        """Connect preview frames to the main engine's output chain."""
        if self._main_engine_connected:
            return
        engine = self._get_main_engine()
        if engine is None:
            return
        # Pause the main engine's NDI keepalive timer so it doesn't
        # interleave black frames with the preview frames we forward.
        engine._ndi_keepalive_timer.stop()
        self._preview_engine.frame_ready.connect(self._forward_frame_to_main)
        self._main_engine_connected = True

    def _disconnect_main_engine(self):
        """Stop forwarding preview frames to the main engine."""
        if not self._main_engine_connected:
            return
        try:
            self._preview_engine.frame_ready.disconnect(self._forward_frame_to_main)
        except (TypeError, RuntimeError):
            pass
        self._main_engine_connected = False
        # Send a black frame so the main output clears the preview
        engine = self._get_main_engine()
        if engine is not None:
            from PyQt6.QtGui import QImage, QColor
            black = QImage(engine._render_width, engine._render_height,
                           QImage.Format.Format_RGB32)
            black.fill(QColor(0, 0, 0))
            engine._distribute_frame(black)
            # Restart NDI keepalive timer so the stream stays alive while idle
            if (engine._ndi_sender is not None and engine._ndi_sender.is_active
                    and not engine._render_timer.isActive()):
                engine._ndi_keepalive_timer.start(
                    1000 // max(1, engine._target_fps))

    def _forward_frame_to_main(self, frame: 'QImage'):
        """Slot: push a preview frame through the main engine's outputs."""
        engine = self._get_main_engine()
        if engine is not None:
            engine._distribute_frame(frame)

    def get_item(self) -> VisualizerItem:
        """Return the configured VisualizerItem."""
        _src_map = {0: "effect", 1: "video", 2: "audio"}
        item = VisualizerItem(
            id=self._item.id,
            name=self.name_edit.text().strip() or "Untitled",
            color=self._button_color,
            source_type=_src_map.get(self.source_combo.currentIndex(), "effect"),
            video_path=self.video_path_edit.text(),
            loop=self.loop_check.isChecked(),
            effect_type=self.effect_combo.currentData() or "gradient_sweep",
            effect_params=VisualEffectParams(
                colors=list(self._colors),
                speed=self.speed_slider.value() / 100.0,
                intensity=self.intensity_slider.value() / 100.0,
                direction=self.direction_combo.currentText(),
                line_count=self.line_count_slider.value(),
                line_thickness=self.line_thickness_slider.value(),
                particle_count=self.particle_slider.value(),
                rounded=self.rounded_check.isChecked(),
                density=self.density_slider.value() / 100.0,
                scale=self.scale_slider.value() / 100.0,
                custom={'text': self.custom_text_edit.text()} if self.custom_text_edit.text() else {},
                silence_fade=self.silence_fade_check.isChecked(),
            ),
            # Preserve fields that are not exposed in this dialog.
            midi_channel=self._item.midi_channel,
            midi_note=self._item.midi_note,
            midi_cc=self._item.midi_cc,
            custom_thumbnail_b64=self._item.custom_thumbnail_b64,
            trim_start=getattr(self._item, 'trim_start', 0.0),
            trim_end=getattr(self._item, 'trim_end', 0.0),
            volume=getattr(self._item, 'volume', 100),
        )
        return item

    def closeEvent(self, event):
        self._stop_preview()
        self._preview_engine.shutdown()
        super().closeEvent(event)

    def reject(self):
        self._stop_preview()
        self._preview_engine.shutdown()
        super().reject()


# ---------------------------------------------------------------------------
#  Functions to build the Visualizer tab (called from gui.py)
# ---------------------------------------------------------------------------

def create_visualizer_tab(gui: 'LightingDesignerWindow', for_detached: bool = False) -> QWidget:
    """Create the complete Visualizer tab widget.
    
    `gui` is the main LightingDesignerWindow instance, used for accessing
    project data, artnet, mark_dirty, MIDI, etc.
    """
    widget = QWidget()
    main_layout = QVBoxLayout(widget)
    main_layout.setContentsMargins(8, 8, 8, 8)
    main_layout.setSpacing(8)

    # ---- Top: Header + controls ----
    header_row = QHBoxLayout()
    header = QLabel("Video Visualizer")
    header.setStyleSheet("font-size: 18px; font-weight: bold; color: #c97a50;")
    header_row.addWidget(header)
    header_row.addStretch()

    # Overlay on Stage toggle button
    overlay_toggle = QPushButton("📺 Overlay on Stage")
    overlay_toggle.setCheckable(True)
    # Don't set checked here — restored later via _restore_viz_overlay
    # to avoid triggering the signal before the stage layout is ready.
    overlay_toggle.setToolTip("Show the visualizer video/effect on the Stage Layout view.\nDrag and resize the overlay box to position it.")
    overlay_toggle.setStyleSheet("""
        QPushButton {
            background-color: #3d3d3d; color: #cccccc;
            border: 1px solid #4d4d4d; border-radius: 4px;
            padding: 6px 14px; font-weight: bold;
        }
        QPushButton:checked {
            background-color: #2a6e2a; color: #ffffff;
            border: 1px solid #4caf50;
        }
        QPushButton:hover { background-color: #4d4d4d; }
        QPushButton:checked:hover { background-color: #357a35; }
    """)
    overlay_toggle.toggled.connect(lambda checked: _on_overlay_toggle(gui, checked))
    header_row.addWidget(overlay_toggle)
    if for_detached:
        gui._viz_overlay_toggle_detached = overlay_toggle
        # Sync initial state from the setting so it matches the main toggle
        if getattr(gui, '_viz_stage_overlay', False):
            overlay_toggle.blockSignals(True)
            overlay_toggle.setChecked(True)
            overlay_toggle.blockSignals(False)
    else:
        gui._viz_overlay_toggle = overlay_toggle

    # Fullscreen output
    screen_combo = QComboBox()
    screen_combo.setFixedWidth(180)
    screen_combo.setStyleSheet("background-color: #2d2d2d; color: #ffffff; border: 1px solid #4d4d4d; padding: 4px;")
    _populate_screen_combo(screen_combo)
    # Restore saved monitor selection
    saved_screen_idx = getattr(gui, 'app_settings', {}).get('viz_fullscreen_screen_idx', 0)
    for i in range(screen_combo.count()):
        if screen_combo.itemData(i) == saved_screen_idx:
            screen_combo.setCurrentIndex(i)
            break
    # Save selection when user changes it
    def _on_screen_combo_changed(index):
        idx = screen_combo.itemData(index)
        if idx is not None and hasattr(gui, 'app_settings'):
            gui.app_settings['viz_fullscreen_screen_idx'] = idx
            gui._save_app_settings()
    screen_combo.currentIndexChanged.connect(_on_screen_combo_changed)
    header_row.addWidget(screen_combo)

    fs_btn = QPushButton("Fullscreen Output")
    fs_btn.setStyleSheet("background-color: #3d3d3d; color: #ffffff; border: 1px solid #4d4d4d; border-radius: 4px; padding: 6px 16px;")
    fs_btn.setToolTip("Open fullscreen output on the selected monitor")
    fs_btn.clicked.connect(lambda: _open_fullscreen(gui, screen_combo))
    header_row.addWidget(fs_btn)

    close_fs_btn = QPushButton("Close Fullscreen")
    close_fs_btn.setStyleSheet("background-color: #3d3d3d; color: #ffffff; border: 1px solid #4d4d4d; border-radius: 4px; padding: 6px 16px;")
    close_fs_btn.clicked.connect(lambda: _close_fullscreen(gui))
    header_row.addWidget(close_fs_btn)

    # NDI output toggle
    ndi_btn = QPushButton("NDI Output")
    ndi_btn.setCheckable(True)
    ndi_btn.setToolTip(
        "Send visualizer output as an NDI® source on the network.\n"
        "Requires NDI Tools (https://ndi.video/tools/) to be installed."
    )
    _NDI_OFF_STYLE = ("background-color: #3d3d3d; color: #cccccc; border: 1px solid #4d4d4d;"
                      " border-radius: 4px; padding: 6px 14px; font-weight: bold;")
    _NDI_ON_STYLE = ("background-color: #1a5276; color: #5dade2; border: 1px solid #5dade2;"
                     " border-radius: 4px; padding: 6px 14px; font-weight: bold;")
    ndi_btn.setStyleSheet(_NDI_OFF_STYLE)
    # Restore persisted state
    saved_ndi = getattr(gui, 'app_settings', {}).get('viz_ndi_active', False)

    def _toggle_ndi(checked):
        _ensure_engine(gui)
        if checked:
            # Apply saved resolution before starting NDI
            saved_res = getattr(gui, 'app_settings', {}).get('ndi_resolution', '1280x720')
            try:
                w, h = (int(x) for x in saved_res.split('x'))
                gui._viz_engine.render_size = (w, h)
            except (ValueError, AttributeError):
                pass
            ndi_bind_ip = getattr(gui, 'app_settings', {}).get('ndi_bind_ip', '')
            ndi_compress = getattr(gui, 'app_settings', {}).get('ndi_compression', 'none')
            ok = gui._viz_engine.start_ndi(bind_ip=ndi_bind_ip, compress=ndi_compress)
            if not ok:
                ndi_btn.setChecked(False)
                try:
                    from .ndi_sender import get_ndi_status_message, _ndi_search_log
                except ImportError:
                    from ndi_sender import get_ndi_status_message, _ndi_search_log
                from PyQt6.QtWidgets import QMessageBox
                status = get_ndi_status_message()
                init_err = getattr(gui._viz_engine, '_ndi_start_error', '')
                msg = QMessageBox(gui)
                msg.setIcon(QMessageBox.Icon.Warning)
                msg.setWindowTitle("NDI Not Available")
                if init_err:
                    msg.setText(f"NDI sender failed to start:\n{init_err}")
                else:
                    msg.setText(f"{status}")
                msg.setInformativeText(
                    "The NDI runtime DLL is bundled with this application "
                    "and should work without installing NDI Tools.\n\n"
                    "If this persists, check that your antivirus hasn't "
                    "quarantined the NDI DLL, or reinstall the application."
                )
                if _ndi_search_log:
                    msg.setDetailedText("\n".join(_ndi_search_log))
                msg.exec()
                return
            ndi_btn.setStyleSheet(_NDI_ON_STYLE)
            ndi_btn.setText("NDI ● ON")
        else:
            gui._viz_engine.stop_ndi()
            ndi_btn.setStyleSheet(_NDI_OFF_STYLE)
            ndi_btn.setText("NDI Output")
        if hasattr(gui, 'app_settings'):
            gui.app_settings['viz_ndi_active'] = checked
            gui._save_app_settings()

    def _sync_all_ndi_buttons(checked):
        """Keep all NDI buttons (main + detached) in sync."""
        for attr in ('_viz_ndi_btn', '_viz_detached_ndi_btn'):
            other = getattr(gui, attr, None)
            if other is not None and other is not ndi_btn:
                try:
                    try:
                        import sip
                    except ImportError:
                        from PyQt6 import sip
                    if sip.isdeleted(other):
                        setattr(gui, attr, None)
                        continue
                except Exception:
                    pass
                other.blockSignals(True)
                other.setChecked(checked)
                if checked:
                    other.setStyleSheet(_NDI_ON_STYLE)
                    other.setText("NDI ● ON")
                else:
                    other.setStyleSheet(_NDI_OFF_STYLE)
                    other.setText("NDI Output")
                other.blockSignals(False)

    def _toggle_ndi_synced(checked):
        _toggle_ndi(checked)
        _sync_all_ndi_buttons(checked)

    ndi_btn.toggled.connect(_toggle_ndi_synced)
    header_row.addWidget(ndi_btn)
    if for_detached:
        gui._viz_detached_ndi_btn = ndi_btn
    else:
        gui._viz_ndi_btn = ndi_btn

    # Restore current NDI state on this button (covers detached window created
    # after NDI was already toggled on in the main window)
    _ensure_engine(gui)
    current_ndi = getattr(gui, '_viz_engine', None) and gui._viz_engine.ndi_active
    if current_ndi:
        ndi_btn.blockSignals(True)
        ndi_btn.setChecked(True)
        ndi_btn.setStyleSheet(_NDI_ON_STYLE)
        ndi_btn.setText("NDI ● ON")
        ndi_btn.blockSignals(False)

    # Deferred NDI restore (only on first launch, from the main tab)
    if not for_detached and saved_ndi and not current_ndi:
        from PyQt6.QtCore import QTimer as _QT
        def _silent_ndi_restore():
            """Try to restore NDI silently — skip the error dialog on startup."""
            _ensure_engine(gui)
            # Apply saved resolution before starting NDI
            saved_res = getattr(gui, 'app_settings', {}).get('ndi_resolution', '1280x720')
            try:
                w, h = (int(x) for x in saved_res.split('x'))
                gui._viz_engine.render_size = (w, h)
            except (ValueError, AttributeError):
                pass
            ndi_bind_ip = getattr(gui, 'app_settings', {}).get('ndi_bind_ip', '')
            ndi_compress = getattr(gui, 'app_settings', {}).get('ndi_compression', 'none')
            ok = gui._viz_engine.start_ndi(bind_ip=ndi_bind_ip, compress=ndi_compress)
            if ok:
                ndi_btn.blockSignals(True)
                ndi_btn.setChecked(True)
                ndi_btn.blockSignals(False)
                ndi_btn.setStyleSheet(_NDI_ON_STYLE)
                ndi_btn.setText("NDI \u25cf ON")
                _sync_all_ndi_buttons(True)
            else:
                # NDI runtime not available — clear the saved setting so
                # the warning doesn't reappear every launch.
                print("[NDI] Runtime not found, disabling auto-restore")
                if hasattr(gui, 'app_settings'):
                    gui.app_settings['viz_ndi_active'] = False
                    gui._save_app_settings()
        _QT.singleShot(2000, _silent_ndi_restore)

    # Stop button
    stop_btn = QPushButton("⏹ Stop")
    stop_btn.setStyleSheet("background-color: #992222; color: #ffffff; border: 1px solid #cc4444; border-radius: 4px; padding: 6px 16px; font-weight: bold;")
    stop_btn.clicked.connect(lambda: _stop_visualizer(gui))
    header_row.addWidget(stop_btn)

    # Playback mode cycle button (Stop at End → Continuous Play → Repeat)
    _PLAYBACK_MODES = ['stop', 'continuous', 'repeat']
    _PLAYBACK_LABELS = {
        'stop': '⏹ Stop at End',
        'continuous': '⏭ Continuous Play',
        'repeat': '🔁 Repeat',
    }
    _PLAYBACK_STYLES = {
        'stop': ("background-color: #3d3d3d; color: #cccccc; border: 1px solid #4d4d4d;"
                 " border-radius: 4px; padding: 6px 14px; font-weight: bold;"),
        'continuous': ("background-color: #2a5a2a; color: #88ff88; border: 1px solid #4caf50;"
                       " border-radius: 4px; padding: 6px 14px; font-weight: bold;"),
        'repeat': ("background-color: #2a3a6a; color: #88bbff; border: 1px solid #5588cc;"
                   " border-radius: 4px; padding: 6px 14px; font-weight: bold;"),
    }
    saved_mode = getattr(gui, 'app_settings', {}).get('viz_playback_mode', 'stop')
    if saved_mode not in _PLAYBACK_MODES:
        saved_mode = 'stop'

    playback_mode_btn = QPushButton(_PLAYBACK_LABELS[saved_mode])
    playback_mode_btn.setToolTip(
        "Cycle playback mode for video presets:\n"
        "• Stop at End — video plays once and stops\n"
        "• Continuous Play — auto-advance to next video when done\n"
        "• Repeat — loop current video"
    )
    playback_mode_btn.setStyleSheet(_PLAYBACK_STYLES[saved_mode])
    playback_mode_btn.setProperty('_viz_mode', saved_mode)
    gui._viz_playback_mode = saved_mode

    def _cycle_playback_mode():
        cur = playback_mode_btn.property('_viz_mode') or 'stop'
        idx = _PLAYBACK_MODES.index(cur) if cur in _PLAYBACK_MODES else 0
        nxt = _PLAYBACK_MODES[(idx + 1) % len(_PLAYBACK_MODES)]
        playback_mode_btn.setProperty('_viz_mode', nxt)
        playback_mode_btn.setText(_PLAYBACK_LABELS[nxt])
        playback_mode_btn.setStyleSheet(_PLAYBACK_STYLES[nxt])
        gui._viz_playback_mode = nxt
        if hasattr(gui, 'app_settings'):
            gui.app_settings['viz_playback_mode'] = nxt
            gui._save_app_settings()

    playback_mode_btn.clicked.connect(_cycle_playback_mode)
    header_row.addWidget(playback_mode_btn)
    gui._viz_playback_mode_btn = playback_mode_btn

    main_layout.addLayout(header_row)

    # ---- Beat audio source row (right-aligned, below stop button) ----
    _BEAT_OFF_STYLE = ("background-color: #2d2d2d; color: #888888;"
                        " border: 1px solid #4d4d4d; border-radius: 4px;"
                        " padding: 4px 12px; font-size: 12px;")
    _BEAT_ON_MIC = ("background-color: #2a4a6a; color: #66ccff;"
                    " border: 1px solid #5599dd; border-radius: 4px;"
                    " padding: 4px 12px; font-weight: bold; font-size: 12px;")
    _BEAT_ON_SYS = ("background-color: #5a3a1a; color: #ffbb55;"
                    " border: 1px solid #cc8833; border-radius: 4px;"
                    " padding: 4px 12px; font-weight: bold; font-size: 12px;")
    _BEAT_ON_OFF = ("background-color: #3a1a1a; color: #ff6666;"
                    " border: 1px solid #cc3333; border-radius: 4px;"
                    " padding: 4px 12px; font-weight: bold; font-size: 12px;")

    beat_row = QHBoxLayout()
    beat_row.setContentsMargins(0, 0, 0, 0)
    beat_row.setSpacing(6)
    beat_row.addStretch()

    beat_label = QLabel("Beat Input:")
    beat_label.setStyleSheet("color: #999999; font-size: 11px;")
    beat_row.addWidget(beat_label)

    beat_off_btn = QPushButton("⏻ Off")
    beat_off_btn.setToolTip("Disable beat detection (effects run without audio reactivity)")
    beat_off_btn.setFixedHeight(26)
    beat_mic_btn = QPushButton("🎤 Mic")
    beat_mic_btn.setToolTip("Beat detection from microphone input")
    beat_mic_btn.setFixedHeight(26)
    beat_sys_btn = QPushButton("🔊 System")
    beat_sys_btn.setToolTip("Beat detection from system audio output (loopback)")
    beat_sys_btn.setFixedHeight(26)

    saved_beat_src = getattr(gui, 'app_settings', {}).get(
        'viz_beat_audio_source', 'microphone'
    )
    saved_beat_dev = getattr(gui, 'app_settings', {}).get(
        'viz_beat_audio_device', ''
    )
    if saved_beat_dev:
        MicBeatDetector.set_device(saved_beat_dev)
    MicBeatDetector.set_source(saved_beat_src)

    def _apply_beat_style(source):
        beat_off_btn.setStyleSheet(_BEAT_ON_OFF if source == 'off' else _BEAT_OFF_STYLE)
        beat_mic_btn.setStyleSheet(_BEAT_ON_MIC if source == 'microphone' else _BEAT_OFF_STYLE)
        beat_sys_btn.setStyleSheet(_BEAT_ON_SYS if source == 'system_audio' else _BEAT_OFF_STYLE)

    def _set_beat_source(source):
        MicBeatDetector.set_source(source)
        _apply_beat_style(source)
        if hasattr(gui, 'app_settings'):
            gui.app_settings['viz_beat_audio_source'] = source
            gui._save_app_settings()

    beat_off_btn.clicked.connect(lambda: _set_beat_source('off'))
    beat_mic_btn.clicked.connect(lambda: _set_beat_source('microphone'))
    beat_sys_btn.clicked.connect(lambda: _set_beat_source('system_audio'))
    _apply_beat_style(saved_beat_src)

    beat_row.addWidget(beat_off_btn)
    beat_row.addWidget(beat_mic_btn)
    beat_row.addWidget(beat_sys_btn)
    gui._viz_beat_off_btn = beat_off_btn
    gui._viz_beat_mic_btn = beat_mic_btn
    gui._viz_beat_sys_btn = beat_sys_btn

    main_layout.addLayout(beat_row)

    # ---- Splitter: Preview on top, buttons on bottom ----
    splitter = QSplitter(Qt.Orientation.Vertical)
    splitter.setHandleWidth(4)
    splitter.setStyleSheet("QSplitter::handle { background-color: #4d4d4d; }")

    # -- Top: Preview canvas --
    preview_container = QWidget()
    preview_container.setStyleSheet("background-color: #000000;")
    preview_layout = QVBoxLayout(preview_container)
    preview_layout.setContentsMargins(0, 0, 0, 0)

    canvas = VisualizerCanvas()
    canvas.setMinimumHeight(180)
    preview_layout.addWidget(canvas)
    splitter.addWidget(preview_container)

    # Store canvas reference on gui
    if for_detached:
        gui._viz_detached_canvas = canvas
    else:
        gui._viz_canvas = canvas

    # Connect canvas to engine
    _ensure_engine(gui)
    if not for_detached:
        gui._viz_engine.set_preview_canvas(canvas)
    else:
        # Feed frames to the detached canvas via the frame_ready signal
        def _update_detached_canvas(frame: QImage):
            try:
                try:
                    import sip
                except ImportError:
                    from PyQt6 import sip
                if sip.isdeleted(canvas):
                    # Canvas gone — disconnect
                    try:
                        gui._viz_engine.frame_ready.disconnect(_update_detached_canvas)
                    except Exception:
                        pass
                    return
            except Exception:
                pass
            canvas.set_frame(frame)
        gui._viz_engine.frame_ready.connect(_update_detached_canvas)
        gui._viz_detached_canvas_slot = _update_detached_canvas  # prevent GC

    # -- Transport controls + scrubber slider (main tab only) --
    if not for_detached:
        import logging as _scrub_logging
        _scrub_log = _scrub_logging.getLogger('viz_scrubber')
        _scrub_fh = _scrub_logging.FileHandler(
            os.path.join(os.path.expanduser('~'), 'viz_scrubber_debug.log'), mode='w')
        _scrub_fh.setFormatter(_scrub_logging.Formatter('%(asctime)s %(message)s'))
        _scrub_log.addHandler(_scrub_fh)
        _scrub_log.setLevel(_scrub_logging.DEBUG)
        _scrub_log.info("Scrubber module initialised")

        # -- Custom scrubber widget (avoids QSlider entirely) --
        class _ScrubberBar(QFrame):
            """A simple clickable progress bar that avoids all QSlider internals."""
            def __init__(self, parent=None):
                super().__init__(parent)
                self._value = 0.0        # 0.0 – 1.0
                self._dragging = False
                self.setFixedHeight(18)
                self.setMinimumWidth(80)
                self.setCursor(Qt.CursorShape.PointingHandCursor)
                self.setStyleSheet(
                    "QFrame { background: #2a2a2a; border: 1px solid #3d3d3d;"
                    " border-radius: 3px; }"
                )
                self.seek_requested = None   # callback(fraction)  set externally

            def setValue(self, fraction: float):
                self._value = max(0.0, min(1.0, fraction))
                self.update()

            def value(self) -> float:
                return self._value

            def paintEvent(self, ev):
                super().paintEvent(ev)
                from PyQt6.QtGui import QPainter, QColor
                p = QPainter(self)
                p.setRenderHint(QPainter.RenderHint.Antialiasing)
                # Filled portion
                r = self.contentsRect().adjusted(2, 4, -2, -4)
                fill_w = int(r.width() * self._value)
                if fill_w > 0:
                    p.setBrush(QColor("#3a6a9a"))
                    p.setPen(Qt.PenStyle.NoPen)
                    p.drawRoundedRect(r.x(), r.y(), fill_w, r.height(), 2, 2)
                # Handle dot
                hx = r.x() + fill_w
                hy = r.y() + r.height() // 2
                p.setBrush(QColor("#5599dd"))
                p.drawEllipse(hx - 5, hy - 5, 10, 10)
                p.end()

            def _fraction_from_event(self, event):
                r = self.contentsRect().adjusted(2, 0, -2, 0)
                x = event.position().x() if hasattr(event, 'position') else event.x()
                return max(0.0, min(1.0, (x - r.x()) / max(r.width(), 1)))

            def mousePressEvent(self, event):
                if event.button() == Qt.MouseButton.LeftButton:
                    _scrub_log.info("mousePressEvent")
                    self._dragging = True
                    frac = self._fraction_from_event(event)
                    self._value = frac
                    self.update()

            def mouseMoveEvent(self, event):
                if self._dragging:
                    frac = self._fraction_from_event(event)
                    self._value = frac
                    self.update()
                    # Update time label while dragging
                    if self.seek_requested:
                        pass  # only seek on release

            def mouseReleaseEvent(self, event):
                if event.button() == Qt.MouseButton.LeftButton and self._dragging:
                    _scrub_log.info(f"mouseReleaseEvent frac={self._value:.4f}")
                    self._dragging = False
                    frac = self._fraction_from_event(event)
                    self._value = frac
                    self.update()
                    if self.seek_requested:
                        _scrub_log.info(f"calling seek_requested({frac:.4f})")
                        self.seek_requested(frac)

        transport_row = QHBoxLayout()
        transport_row.setContentsMargins(4, 2, 4, 2)
        transport_row.setSpacing(6)

        _TRANSPORT_BTN_STYLE = (
            "QPushButton { background-color: #2d2d2d; color: #cccccc;"
            " border: 1px solid #4d4d4d; border-radius: 4px; padding: 4px 10px;"
            " font-size: 14px; font-weight: bold; min-width: 32px; }"
            "QPushButton:hover { background-color: #3d3d3d; }"
            "QPushButton:pressed { background-color: #1d1d1d; }"
        )

        prev_btn = QPushButton("⏮")
        prev_btn.setToolTip("Previous video/effect")
        prev_btn.setStyleSheet(_TRANSPORT_BTN_STYLE)
        prev_btn.setFixedSize(36, 28)
        transport_row.addWidget(prev_btn)

        play_pause_btn = QPushButton("▶")
        play_pause_btn.setToolTip("Play / Pause")
        play_pause_btn.setStyleSheet(_TRANSPORT_BTN_STYLE)
        play_pause_btn.setFixedSize(36, 28)
        transport_row.addWidget(play_pause_btn)

        next_btn = QPushButton("⏭")
        next_btn.setToolTip("Next video/effect")
        next_btn.setStyleSheet(_TRANSPORT_BTN_STYLE)
        next_btn.setFixedSize(36, 28)
        transport_row.addWidget(next_btn)

        pos_label = QLabel("0:00 / 0:00")
        pos_label.setStyleSheet("color: #999999; font-size: 11px; font-family: monospace;")
        pos_label.setFixedWidth(100)
        transport_row.addWidget(pos_label)

        scrubber = _ScrubberBar()
        transport_row.addWidget(scrubber, 1)

        preview_layout.addLayout(transport_row)

        # --- Transport logic ---
        gui._viz_scrubber = scrubber
        gui._viz_pos_label = pos_label
        gui._viz_play_pause_btn = play_pause_btn
        gui._viz_scrubber_user_active = False

        def _format_time(secs):
            m, s = divmod(int(max(0, secs)), 60)
            return f"{m}:{s:02d}"

        def _on_position_changed(pos, dur):
            if scrubber._dragging:
                return
            scrubber.setValue(pos / max(dur, 0.001))
            pos_label.setText(f"{_format_time(pos)} / {_format_time(dur)}")

        gui._viz_engine.position_changed.connect(_on_position_changed)

        def _on_scrub_seek(fraction):
            _scrub_log.info(f"_on_scrub_seek frac={fraction:.4f}")
            dur = gui._viz_engine.get_duration()
            if dur > 0:
                secs = fraction * dur
                _scrub_log.info(f"requesting seek to {secs:.2f}s (dur={dur:.2f})")
                pos_label.setText(f"{_format_time(secs)} / {_format_time(dur)}")
                QTimer.singleShot(0, lambda s=secs: gui._viz_engine.seek(s))
            else:
                _scrub_log.info("dur==0, no seek")

        scrubber.seek_requested = _on_scrub_seek

        def _viz_play_pause():
            import time as _time
            engine = gui._viz_engine
            if engine.is_playing:
                # Pause — stop render timer but remember position
                if not hasattr(engine, '_paused') or not engine._paused:
                    engine._paused = True
                    engine._pause_elapsed = _time.time() - engine._start_time
                    engine._render_timer.stop()
                    ap = getattr(engine, '_audio_player', None)
                    if ap is not None:
                        try:
                            ap.pause()
                        except Exception:
                            pass
                    play_pause_btn.setText("▶")
                else:
                    # Resume from paused position
                    engine._paused = False
                    engine._start_time = _time.time() - engine._pause_elapsed
                    engine._render_timer.start(1000 // engine._target_fps)
                    ap = getattr(engine, '_audio_player', None)
                    if ap is not None:
                        try:
                            ap.resume()
                        except Exception:
                            pass
                    play_pause_btn.setText("⏸")
            else:
                # Nothing playing — play the currently active/selected item
                active_id = getattr(gui, '_viz_active_item_id', None)
                if active_id:
                    items = getattr(gui, '_viz_items', [])
                    for it in items:
                        if it.id == active_id:
                            _play_item(gui, it)
                            play_pause_btn.setText("⏸")
                            return

        play_pause_btn.clicked.connect(_viz_play_pause)

        def _get_playable_items():
            """Return ordered list of video/effect items across all pages."""
            items_dict = _get_items_dict(gui)
            items = []
            pages = getattr(gui.project, '_visualizer_pages', [])
            for page in pages:
                for iid in page.item_ids:
                    it = items_dict.get(iid)
                    if it:
                        items.append(it)
            return items

        def _viz_prev():
            items = _get_playable_items()
            if not items:
                return
            active_id = getattr(gui, '_viz_active_item_id', None)
            idx = -1
            for i, it in enumerate(items):
                if it.id == active_id:
                    idx = i
                    break
            prev_idx = (idx - 1) % len(items) if idx >= 0 else len(items) - 1
            _play_item(gui, items[prev_idx])
            play_pause_btn.setText("⏸")
            if hasattr(gui._viz_engine, '_paused'):
                gui._viz_engine._paused = False

        def _viz_next():
            items = _get_playable_items()
            if not items:
                return
            active_id = getattr(gui, '_viz_active_item_id', None)
            idx = -1
            for i, it in enumerate(items):
                if it.id == active_id:
                    idx = i
                    break
            next_idx = (idx + 1) % len(items) if idx >= 0 else 0
            _play_item(gui, items[next_idx])
            play_pause_btn.setText("⏸")
            if hasattr(gui._viz_engine, '_paused'):
                gui._viz_engine._paused = False

        prev_btn.clicked.connect(_viz_prev)
        next_btn.clicked.connect(_viz_next)

        # MIDI right-click context menus for transport buttons
        for _tbtn, _tid, _tlabel, _tcb in [
            (prev_btn, 'viz_prev', '⏮ Previous', lambda: _viz_prev()),
            (play_pause_btn, 'viz_play_pause', '▶/⏸ Play/Pause', lambda: _viz_play_pause()),
            (next_btn, 'viz_next', '⏭ Next', lambda: _viz_next()),
        ]:
            _tbtn.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
            _tbtn.customContextMenuRequested.connect(
                lambda pos, b=_tbtn, tid=_tid, lbl=_tlabel, cb=_tcb:
                    _show_transport_context_menu(gui, pos, b, tid, lbl, cb)
            )

        # Update play/pause icon when engine starts/stops
        def _on_viz_engine_playing():
            play_pause_btn.setText("⏸")
            if hasattr(gui._viz_engine, '_paused'):
                gui._viz_engine._paused = False

        def _on_viz_engine_stopped(item_id):
            play_pause_btn.setText("▶")
            scrubber.setValue(0.0)
            pos_label.setText("0:00 / 0:00")

        gui._viz_engine.playback_finished.connect(_on_viz_engine_stopped)

        # Store transport buttons for MIDI assignment
        gui._viz_prev_btn = prev_btn
        gui._viz_next_btn = next_btn

    # -- Bottom: Paged button grid --
    bottom_widget = QWidget()
    bottom_layout = QVBoxLayout(bottom_widget)
    bottom_layout.setContentsMargins(0, 0, 0, 0)
    bottom_layout.setSpacing(4)

    # Toolbar: add effect, add video, add page
    toolbar = QHBoxLayout()
    toolbar.setSpacing(8)

    add_effect_btn = QPushButton("+ New Effect")
    add_effect_btn.setStyleSheet("background-color: #3d3d3d; color: #ffffff; border: 1px solid #4d4d4d; border-radius: 4px; padding: 6px 14px;")
    add_effect_btn.clicked.connect(lambda: _add_effect_item(gui))
    toolbar.addWidget(add_effect_btn)

    add_video_btn = QPushButton("+ Add Video")
    add_video_btn.setStyleSheet("background-color: #3d3d3d; color: #ffffff; border: 1px solid #4d4d4d; border-radius: 4px; padding: 6px 14px;")
    add_video_btn.clicked.connect(lambda: QTimer.singleShot(0, lambda: _add_video_item(gui)))
    toolbar.addWidget(add_video_btn)

    add_yt_btn = QPushButton("+ Add YouTube")
    add_yt_btn.setStyleSheet("background-color: #3d3d3d; color: #ff4444; border: 1px solid #4d4d4d; border-radius: 4px; padding: 6px 14px;")
    add_yt_btn.clicked.connect(lambda: QTimer.singleShot(0, lambda: _add_youtube_item(gui)))
    toolbar.addWidget(add_yt_btn)

    add_audio_btn = QPushButton("+ Add Audio")
    add_audio_btn.setStyleSheet("background-color: #3d3d3d; color: #88dd88; border: 1px solid #4d4d4d; border-radius: 4px; padding: 6px 14px;")
    add_audio_btn.clicked.connect(lambda: _add_audio_item(gui))
    toolbar.addWidget(add_audio_btn)

    toolbar.addStretch()

    # Clear Effect button — shown only when an effect is overlaid on a song
    clear_effect_btn = QPushButton("✕ Clear Effect")
    clear_effect_btn.setToolTip("Stop the effect overlay and return to the playing song video")
    clear_effect_btn.setStyleSheet(
        "QPushButton { background-color: #7a2a00; color: #ffaa55; border: 2px solid #c95a10;"
        " border-radius: 5px; padding: 6px 18px; font-weight: bold; font-size: 13px; }"
        "QPushButton:hover { background-color: #a03800; border-color: #ff8844; }"
        "QPushButton:pressed { background-color: #501800; }"
    )
    clear_effect_btn.setVisible(False)
    def _do_clear_effect():
        _ensure_engine(gui)
        gui._viz_engine.clear_effect()
    clear_effect_btn.clicked.connect(_do_clear_effect)
    toolbar.addWidget(clear_effect_btn)
    gui._viz_clear_effect_btn = clear_effect_btn

    # Show/hide the clear-effect button whenever the engine signals a change
    def _on_effect_overlay_changed(active: bool):
        btn = getattr(gui, '_viz_clear_effect_btn', None)
        if btn is not None:
            try:
                btn.setVisible(active)
            except Exception:
                pass
    _ensure_engine(gui)
    gui._viz_engine.effect_overlay_changed.connect(_on_effect_overlay_changed)

    add_page_btn = QPushButton("+ Add Page")
    add_page_btn.setStyleSheet("background-color: #3d3d3d; color: #c97a50; border: 1px solid #4d4d4d; border-radius: 4px; padding: 6px 14px;")
    add_page_btn.clicked.connect(lambda: _add_page(gui))
    toolbar.addWidget(add_page_btn)

    bottom_layout.addLayout(toolbar)

    # Search bar
    search_row = QHBoxLayout()
    search_row.setContentsMargins(0, 0, 0, 0)
    search_row.setSpacing(6)
    search_input = QLineEdit()
    search_input.setPlaceholderText("🔍  Search effects and videos...")
    search_input.setClearButtonEnabled(True)
    search_input.setFixedHeight(30)
    search_input.setStyleSheet(
        "QLineEdit { background-color: #2a2a2a; color: #ffffff; border: 1px solid #4d4d4d;"
        " border-radius: 4px; padding: 4px 8px; font-size: 12px; }"
        "QLineEdit:focus { border: 1px solid #5599dd; }"
    )

    def _on_search_changed(text):
        gui._viz_search_filter = text.strip().lower()
        # Rebuild current page to apply filter
        pts = gui._viz_page_tabs if not for_detached else getattr(gui, '_viz_detached_page_tabs', None)
        if pts is not None:
            _populate_page_tabs(gui, pts, is_main=not for_detached)

    search_input.textChanged.connect(_on_search_changed)
    gui._viz_search_filter = ""
    search_row.addWidget(search_input)
    bottom_layout.addLayout(search_row)

    # Page tabs
    page_tabs = QTabWidget()
    page_tabs.setStyleSheet("""
        QTabWidget::pane { border: 1px solid #4d4d4d; background-color: #1e1e1e; }
        QTabBar::tab { background-color: #2d2d2d; color: #cccccc; padding: 8px 16px;
                       border: 1px solid #4d4d4d; border-bottom: none; border-top-left-radius: 4px;
                       border-top-right-radius: 4px; margin-right: 2px; }
        QTabBar::tab:selected { background-color: #3d3d3d; color: #ffffff; }
        QTabBar::tab:hover { background-color: #454545; }
    """)
    page_tabs.setMovable(True)
    page_tabs.tabBar().setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
    page_tabs.tabBar().customContextMenuRequested.connect(
        lambda pos: _show_page_context_menu(gui, pos, page_tabs)
    )
    page_tabs.tabBar().tabMoved.connect(
        lambda from_idx, to_idx: _on_tab_moved(gui, page_tabs)
    )

    if for_detached:
        gui._viz_detached_page_tabs = page_tabs
    else:
        gui._viz_page_tabs = page_tabs

    _populate_page_tabs(gui, page_tabs, is_main=not for_detached)

    bottom_layout.addWidget(page_tabs, 1)
    splitter.addWidget(bottom_widget)

    # Splitter sizes: 40% preview, 60% buttons
    splitter.setSizes([300, 450])

    main_layout.addWidget(splitter, 1)

    # Store references
    if not for_detached:
        gui._viz_screen_combo = screen_combo
        gui._viz_stop_btn = stop_btn
        gui._viz_splitter = splitter

    # Auto-restore fullscreen output if it was active when settings were last saved
    if not for_detached:
        _restore_viz_fullscreen(gui, screen_combo)
        _restore_viz_overlay(gui)

    return widget


# ---------------------------------------------------------------------------
#  Engine lifecycle
# ---------------------------------------------------------------------------

def _ensure_engine(gui: 'LightingDesignerWindow'):
    """Lazily create the VisualizerEngine on the gui instance."""
    if not hasattr(gui, '_viz_engine') or gui._viz_engine is None:
        gui._viz_engine = VisualizerEngine(gui)
        if hasattr(gui, '_apply_visualizer_audio_volume'):
            gui._apply_visualizer_audio_volume()
        # Apply saved NDI resolution
        saved_res = getattr(gui, 'app_settings', {}).get('ndi_resolution', '1280x720')
        try:
            w, h = (int(x) for x in saved_res.split('x'))
            gui._viz_engine.render_size = (w, h)
        except (ValueError, AttributeError):
            pass
        # Apply saved NDI audio setting
        gui._viz_engine._ndi_audio_enabled = getattr(
            gui, 'app_settings', {}
        ).get('ndi_audio_enabled', False)
        # Connect auto-advance signal (once, at creation time)
        gui._viz_engine.playback_finished.connect(
            lambda item_id: _on_viz_playback_finished(gui, item_id)
        )
        # Provide project fixtures so fixture-aware effects can use them
        if hasattr(gui, 'project') and gui.project and hasattr(gui.project, 'fixtures'):
            gui._viz_engine.set_project_fixtures(gui.project.fixtures)
    # Ensure canvas is connected (may have been lost during tab detach/reattach)
    engine = gui._viz_engine
    if engine._preview_canvas is None:
        canvas = getattr(gui, '_viz_canvas', None)
        if canvas is not None:
            try:
                try:
                    import sip
                except ImportError:
                    from PyQt6 import sip
                if not sip.isdeleted(canvas):
                    engine.set_preview_canvas(canvas)
                    _viz_log("[VizTab] _ensure_engine: Reconnected preview canvas")
            except Exception:
                pass
    # Ensure items are synced
    _sync_items_to_engine(gui)


def _sync_items_to_engine(gui: 'LightingDesignerWindow'):
    """Sync project visualizer items/pages to the engine."""
    engine = gui._viz_engine
    items_dict = {}
    for item_data in getattr(gui.project, '_visualizer_items', []):
        if isinstance(item_data, VisualizerItem):
            items_dict[item_data.id] = item_data
        elif isinstance(item_data, dict):
            item = VisualizerItem.from_dict(item_data)
            items_dict[item.id] = item
    if not hasattr(gui.project, '_visualizer_items'):
        gui.project._visualizer_items = []
    engine.set_items(items_dict)
    engine.set_pages(getattr(gui.project, '_visualizer_pages', []))


def _get_items_dict(gui: 'LightingDesignerWindow') -> dict[str, VisualizerItem]:
    """Get items dict, initializing if needed."""
    if not hasattr(gui.project, '_visualizer_items'):
        gui.project._visualizer_items = []
    items_dict = {}
    for it in gui.project._visualizer_items:
        if isinstance(it, VisualizerItem):
            items_dict[it.id] = it
    return items_dict


def _get_pages(gui: 'LightingDesignerWindow') -> list[VisualizerPage]:
    """Get pages list, initializing if needed."""
    if not hasattr(gui.project, '_visualizer_pages'):
        gui.project._visualizer_pages = [VisualizerPage(name="Page 1")]
    return gui.project._visualizer_pages


# ---------------------------------------------------------------------------
#  Inputs tab — live NDI source discovery
# ---------------------------------------------------------------------------

def _create_inputs_tab(gui: 'LightingDesignerWindow', is_main: bool = True) -> QWidget:
    """Build the Inputs tab showing discovered NDI sources and USB capture devices."""
    try:
        from .ndi_receiver import NDIFinder, NDI_AVAILABLE as NDI_RX_AVAILABLE
        from .ndi_receiver import enumerate_usb_capture_devices, _CV2_AVAILABLE
    except ImportError:
        from ndi_receiver import NDIFinder, NDI_AVAILABLE as NDI_RX_AVAILABLE
        from ndi_receiver import enumerate_usb_capture_devices, _CV2_AVAILABLE
    try:
        from .gui import FlowLayout
    except ImportError:
        from gui import FlowLayout

    widget = QWidget()
    outer = QVBoxLayout(widget)
    outer.setContentsMargins(8, 8, 8, 8)
    outer.setSpacing(8)

    # Header
    hdr_row = QHBoxLayout()
    hdr_label = QLabel("Video Inputs")
    hdr_label.setStyleSheet("color: #aaaaaa; font-weight: bold; font-size: 13px;")
    hdr_row.addWidget(hdr_label)
    hdr_row.addStretch()

    status_label = QLabel("")
    status_label.setStyleSheet("color: #666666; font-size: 11px;")
    hdr_row.addWidget(status_label)

    refresh_btn = QPushButton("↻ Refresh")
    refresh_btn.setStyleSheet(
        "background-color: #3d3d3d; color: #cccccc; border: 1px solid #4d4d4d;"
        " border-radius: 4px; padding: 4px 12px;"
    )
    hdr_row.addWidget(refresh_btn)

    outer.addLayout(hdr_row)

    # Scroll area with source buttons
    scroll = QScrollArea()
    scroll.setWidgetResizable(True)
    scroll.setStyleSheet(
        "QScrollArea { border: none; background-color: #1e1e1e; }"
        " QScrollBar:vertical { width: 20px; }"
    )
    container = QWidget()
    flow = FlowLayout(container, margin=10, h_spacing=15, v_spacing=15)
    scroll.setWidget(container)
    outer.addWidget(scroll, 1)

    # Start NDI finder (shared on gui so it persists across tab rebuilds)
    if NDI_RX_AVAILABLE:
        if not hasattr(gui, '_ndi_finder') or gui._ndi_finder is None:
            gui._ndi_finder = NDIFinder(poll_interval=3.0)
            gui._ndi_finder.start()

    # Cache last USB device list on *gui* so it persists across tab rebuilds
    if not hasattr(gui, '_usb_device_cache'):
        gui._usb_device_cache = {"devices": [], "last_scan": 0.0}

    def _get_usb_devices(force_rescan: bool = False):
        """Return cached USB devices.  Hardware probing only happens when
        *force_rescan* is True (manual Refresh / initial load) so the
        laptop camera LED is not triggered by the auto-refresh timer."""
        import time as _time
        cache = gui._usb_device_cache
        if force_rescan or cache["last_scan"] == 0.0:
            # Determine which device index is currently in active capture
            exclude = set()
            engine = getattr(gui, '_viz_engine', None)
            if engine is not None:
                rcv = getattr(engine, '_usb_receiver', None)
                if rcv is not None and rcv.is_connected:
                    exclude.add(rcv._device.index)
            cache["devices"] = enumerate_usb_capture_devices(
                max_check=5, exclude_indices=exclude)
            cache["last_scan"] = _time.time()
        return cache["devices"]

    def _refresh_sources(force_usb_rescan: bool = False):
        """Rebuild the source button grid from all discovered inputs.
        USB device probing only runs when *force_usb_rescan* is True."""
        # Gather sources
        ndi_sources = gui._ndi_finder.sources if (NDI_RX_AVAILABLE and getattr(gui, '_ndi_finder', None)) else []
        usb_devices = _get_usb_devices(force_rescan=force_usb_rescan) if _CV2_AVAILABLE else []

        total = len(ndi_sources) + len(usb_devices)

        # Clear existing widgets
        while flow.count():
            item = flow.takeAt(0)
            w = item.widget()
            if w:
                w.deleteLater()

        active_item_id = getattr(gui, '_viz_active_item_id', None)

        # "Off" tile — always first; selected when nothing is playing
        off_is_active = (active_item_id is None)
        off_btn = _create_input_source_tile("\u23f9  OFF", "Stop Input", off_is_active, color="#cc3333")
        off_btn.clicked.connect(lambda: _stop_visualizer(gui))
        flow.addWidget(off_btn)

        # All sources appear in one flat grid — USB first, then NDI
        for dev in usb_devices:
            is_active = (active_item_id == f"usb_capture_{dev.index}" and active_item_id is not None)
            btn = _create_input_source_tile(dev.name, "\ud83c\udfa5 USB / HDMI Capture", is_active, color="#e67e22")
            btn.clicked.connect(lambda checked=False, d=dev: _play_usb_source(gui, d))
            flow.addWidget(btn)

        active_ndi_name = getattr(gui, '_viz_active_ndi_source', None)
        for src in ndi_sources:
            is_active = (active_ndi_name == src.name and active_item_id is not None)
            btn = _create_input_source_tile(src.name, "\ud83d\udce1 NDI Source", is_active, color="#5d9cec")
            btn.clicked.connect(lambda checked=False, s=src: _play_ndi_source(gui, s))
            flow.addWidget(btn)

        if total == 0:
            if not NDI_RX_AVAILABLE and not _CV2_AVAILABLE:
                msg = "No input backends available.\nInstall NDI Tools and/or OpenCV."
                color = "#ff8888"
            else:
                msg = "No sources found yet…\nSources will appear automatically."
                color = "#888888"
            empty = QLabel(msg)
            empty.setStyleSheet(f"color: {color}; font-size: 12px; padding: 20px;")
            empty.setAlignment(Qt.AlignmentFlag.AlignCenter)
            flow.addWidget(empty)
            status_label.setText("Scanning…")
        else:
            status_label.setText(f"{total} source{'s' if total != 1 else ''}")

    refresh_btn.clicked.connect(lambda: _refresh_sources(force_usb_rescan=True))

    # Auto-refresh every 4 seconds — only NDI discovery (lightweight).
    # USB device probing is skipped on the timer to avoid activating
    # camera hardware (which flashes the laptop camera LED).
    timer = QTimer(widget)
    timer.setTimerType(Qt.TimerType.CoarseTimer)
    timer.timeout.connect(lambda: _refresh_sources(force_usb_rescan=False))
    timer.start(4000)
    widget._ndi_refresh_timer = timer

    # Initial population — use cached USB devices if we already probed
    # once (cache is warm from a previous tab build), otherwise do a
    # one-time probe.  This prevents the camera from being re-probed
    # every time refresh_visualizer_tab rebuilds the Inputs tab after
    # pressing a preset button.
    first_load = gui._usb_device_cache["last_scan"] == 0.0
    if first_load:
        # Very first creation — probe USB devices once (deferred 500 ms)
        QTimer.singleShot(500, lambda: _refresh_sources(force_usb_rescan=True))
    else:
        # Cache is warm — just rebuild the button grid from it (instant)
        QTimer.singleShot(0, lambda: _refresh_sources(force_usb_rescan=False))

    # Auto-reconnect to last-used NDI input source on startup
    saved_ndi_input = getattr(gui, 'app_settings', {}).get('viz_ndi_input_source', '')
    if saved_ndi_input and first_load and NDI_RX_AVAILABLE:
        def _silent_ndi_input_restore(retries_left=3):
            """Try to reconnect to the last-used NDI input source."""
            if getattr(gui, '_viz_active_ndi_source', None):
                return  # Already connected
            finder = getattr(gui, '_ndi_finder', None)
            if not finder:
                return
            for src in finder.sources:
                if src.name == saved_ndi_input:
                    print(f"[NDI Input] Auto-connecting to saved source: {src.name}")
                    _play_ndi_source(gui, src)
                    return
            # Source not yet discovered — retry
            if retries_left > 0:
                QTimer.singleShot(3000, lambda: _silent_ndi_input_restore(retries_left - 1))
            else:
                print(f"[NDI Input] Source '{saved_ndi_input}' not found after retries, skipping auto-connect")
        # Wait 4 seconds for NDI finder to discover sources
        QTimer.singleShot(4000, _silent_ndi_input_restore)

    return widget


def _create_input_source_tile(name: str, source_type: str, is_active: bool = False,
                              color: str = "#5d9cec") -> QPushButton:
    """Create a styled tile for an input source, matching the other visualizer pages.

    The *name* is shown prominently; *source_type* appears as a smaller
    subtitle underneath.  Font sizes are computed independently so both
    lines fit inside the standard 160×120 tile without clipping.
    """
    # Build tile using just the name for the primary font-size calculation
    btn = _create_visualizer_tile(
        name=name,
        color=color,
        is_selected=is_active,
        has_midi=False,
        item_id="",
    )
    # Attach subtitle metadata — paintEvent will render it
    btn._input_subtitle = source_type
    return btn


def _play_ndi_source(gui: 'LightingDesignerWindow', source):
    """Start playing an NDI input source in the visualizer engine."""
    try:
        _viz_log(f"[VizTab] _play_ndi_source: {source.name}")
        _ensure_engine(gui)

        # Stop the default look (same as _play_item)
        if hasattr(gui, '_stop_default_look_if_active'):
            gui._stop_default_look_if_active()
        engine_eff = getattr(gui, 'effect_engine', None)
        if engine_eff:
            if engine_eff._active_effects:
                engine_eff.stop_all_effects_htp(blackout=True, go_home=False)
            if engine_eff._running:
                engine_eff.stop_effect(blackout=True, send_home=False)
        gui._default_look_suppressed = True
        gui._default_look_active = False

        # Build a synthetic VisualizerItem with source_type="ndi_input"
        item = VisualizerItem(
            id=f"ndi_input_{source.name}",
            name=source.name,
            source_type="ndi_input",
            loop=True,
        )
        # Attach NDI source details so the engine can connect
        item._ndi_source_obj_name = source.name
        item._ndi_source_obj_url = source.url

        gui._viz_active_item_id = item.id
        gui._viz_active_ndi_source = source.name

        # Persist last-used NDI source for auto-reconnect on next launch
        if hasattr(gui, 'app_settings'):
            gui.app_settings['viz_ndi_input_source'] = source.name
            gui._save_app_settings()

        engine = gui._viz_engine
        # Reconnect canvas if lost
        if engine._preview_canvas is None:
            canvas = getattr(gui, '_viz_canvas', None)
            if canvas is not None:
                try:
                    import sip
                except ImportError:
                    from PyQt6 import sip
                if not sip.isdeleted(canvas):
                    engine.set_preview_canvas(canvas)

        engine.play(item)

        refresh_visualizer_tab(gui)
    except Exception as e:
        _viz_log(f"[VizTab] EXCEPTION in _play_ndi_source: {e}")
        import traceback
        traceback.print_exc()


def _play_usb_source(gui: 'LightingDesignerWindow', device):
    """Start playing a USB/HDMI capture source in the visualizer engine."""
    try:
        _viz_log(f"[VizTab] _play_usb_source: {device.name} (index {device.index})")
        _ensure_engine(gui)

        # Stop the default look (same as _play_item)
        if hasattr(gui, '_stop_default_look_if_active'):
            gui._stop_default_look_if_active()
        engine_eff = getattr(gui, 'effect_engine', None)
        if engine_eff:
            if engine_eff._active_effects:
                engine_eff.stop_all_effects_htp(blackout=True, go_home=False)
            if engine_eff._running:
                engine_eff.stop_effect(blackout=True, send_home=False)
        gui._default_look_suppressed = True
        gui._default_look_active = False

        # Build a synthetic VisualizerItem with source_type="usb_capture"
        item = VisualizerItem(
            id=f"usb_capture_{device.index}",
            name=device.name,
            source_type="usb_capture",
            loop=True,
        )
        item._usb_device_index = device.index
        item._usb_device_name = device.name

        gui._viz_active_item_id = item.id

        engine = gui._viz_engine
        # Reconnect canvas if lost
        if engine._preview_canvas is None:
            canvas = getattr(gui, '_viz_canvas', None)
            if canvas is not None:
                try:
                    import sip
                except ImportError:
                    from PyQt6 import sip
                if not sip.isdeleted(canvas):
                    engine.set_preview_canvas(canvas)

        engine.play(item)

        refresh_visualizer_tab(gui)
    except Exception as e:
        _viz_log(f"[VizTab] EXCEPTION in _play_usb_source: {e}")
        import traceback
        traceback.print_exc()


# ---------------------------------------------------------------------------
#  Page population
# ---------------------------------------------------------------------------

def _populate_page_tabs(gui: 'LightingDesignerWindow', page_tabs: QTabWidget, is_main: bool = True):
    """Populate the page tab widget with visualizer pages."""
    # Preserve current tab index across rebuilds (e.g. during search)
    prev_idx = page_tabs.currentIndex()
    page_tabs.blockSignals(True)
    # Clear the button cache so stale refs don't accumulate
    if is_main:
        gui._viz_buttons = {}
        gui._viz_off_buttons_main = []
    else:
        gui._viz_detached_buttons = {}
        gui._viz_off_buttons_detached = []
    page_tabs.clear()

    pages = _get_pages(gui)
    for page in pages:
        page_widget = _create_page_widget(gui, page, is_main)
        page_tabs.addTab(page_widget, page.name)
        page_tabs.tabBar().setTabData(page_tabs.count() - 1, page.id)

    # -- Always-present "All Media" tab — shows every video/audio item --
    all_media_widget = _create_all_media_tab(gui, is_main)
    page_tabs.addTab(all_media_widget, "🎵 All Media")
    page_tabs.tabBar().setTabData(page_tabs.count() - 1, "__all_media__")

    # -- Always-present "Inputs" tab (NDI source discovery) — last in the row --
    inputs_widget = _create_inputs_tab(gui, is_main)
    page_tabs.addTab(inputs_widget, "📡 Inputs")
    page_tabs.tabBar().setTabData(page_tabs.count() - 1, "__inputs__")

    # -- Always-present "Cue List" tab --
    if is_main:
        # Reset stale refresh callbacks from the previous tab build so
        # _refresh_cue_tabs only ever drives the live widget.
        gui._cue_tab_refresh_callbacks = []
        cue_widget = _create_cue_tab(gui)
        page_tabs.addTab(cue_widget, "🎬 Cue List")
        page_tabs.tabBar().setTabData(page_tabs.count() - 1, "__cuelist__")

    if 0 <= prev_idx < page_tabs.count():
        page_tabs.setCurrentIndex(prev_idx)
    page_tabs.blockSignals(False)


def _create_all_media_tab(gui: 'LightingDesignerWindow', is_main: bool = True) -> QWidget:
    """Create the All Media tab — every video and audio item across all pages,
    sorted alphabetically.  Read-only view: clicking plays the item."""
    try:
        from .gui import FlowLayout, TouchScrollArea
    except ImportError:
        from gui import FlowLayout, TouchScrollArea

    widget = QWidget()
    layout = QVBoxLayout(widget)
    layout.setContentsMargins(0, 0, 0, 0)
    layout.setSpacing(0)

    # Header label
    header = QLabel("All video and audio items — click to play")
    header.setStyleSheet(
        "color: #888888; font-size: 11px; padding: 4px 10px;"
        "background-color: #252525; border-bottom: 1px solid #3a3a3a;"
    )
    layout.addWidget(header)

    scroll = TouchScrollArea()
    scroll.setWidgetResizable(True)
    scroll.setStyleSheet("""
        QScrollArea { border: none; background-color: #1e1e1e; }
        QScrollBar:vertical { width: 20px; }
        QScrollBar:horizontal { height: 20px; }
    """)

    container = QWidget()
    container.setStyleSheet("background-color: #1e1e1e;")
    flow = FlowLayout(container, margin=10, h_spacing=15, v_spacing=15)

    # Collect all video + audio items across all pages, de-duplicated
    items_dict = _get_items_dict(gui)
    seen: set[str] = set()
    media_items: list[VisualizerItem] = []
    pages = _get_pages(gui)
    for page in pages:
        for iid in page.item_ids:
            it = items_dict.get(iid)
            if it and it.source_type in ("video", "audio") and iid not in seen:
                seen.add(iid)
                media_items.append(it)
    # Also catch orphaned items not on any page
    for it in items_dict.values():
        if it.source_type in ("video", "audio") and it.id not in seen:
            seen.add(it.id)
            media_items.append(it)

    media_items.sort(key=lambda x: x.name.lower())

    # Apply search filter
    _search_filter = getattr(gui, '_viz_search_filter', '').strip().lower()
    if _search_filter:
        media_items = [it for it in media_items if _search_filter in it.name.lower()]

    active_id = getattr(gui, '_viz_active_item_id', None)

    # -- OFF button (always first) --
    is_nothing_playing = active_id is None
    off_btn = _create_visualizer_tile(
        name="⏹  OFF",
        color="#cc3333",
        is_selected=is_nothing_playing,
        has_midi=False,
        item_id="__off__",
    )
    off_btn.clicked.connect(lambda: _stop_visualizer(gui))
    off_btn.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
    off_btn.customContextMenuRequested.connect(
        lambda pos, b=off_btn: _show_off_context_menu(gui, pos, b)
    )
    flow.addWidget(off_btn)

    if not media_items:
        empty = QLabel("No video or audio items yet.\nUse + Add Video or + Add Audio to get started.")
        empty.setAlignment(Qt.AlignmentFlag.AlignCenter)
        empty.setStyleSheet("color: #666666; font-size: 13px; padding: 40px;")
        flow.addWidget(empty)
    else:
        for item in media_items:
            source_icon = "🎵" if item.source_type == "audio" else "🎬"
            display_name = f"{source_icon} {item.name}"
            thumb = _get_thumbnail(gui, item)
            btn = _create_visualizer_tile(
                name=display_name,
                color=item.color,
                is_selected=(active_id == item.id),
                has_midi=False,
                item_id=item.id,
                thumbnail=thumb,
            )
            btn.clicked.connect(lambda checked=False, it=item: _viz_on_button_click(gui, it))
            btn.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
            btn.customContextMenuRequested.connect(
                lambda pos, it=item, b=btn:
                    _show_item_context_menu(gui, pos, it, b, None, from_all_media=True)
            )
            flow.addWidget(btn)

    scroll.setWidget(container)
    layout.addWidget(scroll, 1)
    return widget


def _create_page_widget(gui: 'LightingDesignerWindow', page: VisualizerPage, is_main: bool = True) -> QWidget:
    """Create the widget for one visualizer page (scroll area with FlowLayout buttons)."""
    try:
        from .gui import FlowLayout, TouchScrollArea
    except ImportError:
        from gui import FlowLayout, TouchScrollArea

    widget = QWidget()
    layout = QVBoxLayout(widget)
    layout.setContentsMargins(0, 0, 0, 0)
    layout.setSpacing(0)

    scroll = TouchScrollArea()
    scroll.setWidgetResizable(True)
    scroll.setStyleSheet("""
        QScrollArea { border: none; background-color: #1e1e1e; }
        QScrollBar:vertical { width: 20px; }
        QScrollBar:horizontal { height: 20px; }
    """)

    container = VisualizerDropContainer(scroll, page, gui)
    container.setProperty("page_id", page.id)
    flow_layout = FlowLayout(container, margin=10, h_spacing=15, v_spacing=15)

    _populate_page_layout(gui, flow_layout, page, is_main)

    scroll.setWidget(container)
    layout.addWidget(scroll, 1)
    return widget


def _populate_page_layout(gui: 'LightingDesignerWindow', layout, page: VisualizerPage, is_main: bool = True):
    """Fill a page's FlowLayout with visualizer item buttons."""
    items_dict = _get_items_dict(gui)
    active_id = getattr(gui, '_viz_active_item_id', None)

    # Resolve items for this page and sort alphabetically by name
    _page_items = []
    for _iid in page.item_ids:
        _it = items_dict.get(_iid)
        if _it:
            _page_items.append(_it)
    _page_items.sort(key=lambda x: x.name.lower())

    # Apply search filter
    _search_filter = getattr(gui, '_viz_search_filter', '').strip().lower()
    if _search_filter:
        _page_items = [it for it in _page_items
                       if _search_filter in it.name.lower()
                       or _search_filter in (it.effect_type or '').lower()]

    # -- OFF button (always first, including during search) --
    off_has_midi = False
    try:
        try:
            from .gui import get_midi_manager
        except ImportError:
            from gui import get_midi_manager
        midi_mgr = get_midi_manager()
        off_has_midi = bool(midi_mgr.get_mappings_for_preset("viz_off"))
    except Exception:
        pass

    is_nothing_playing = active_id is None
    off_btn = _create_visualizer_tile(
        name="⏹  OFF",
        color="#cc3333",
        is_selected=is_nothing_playing,
        has_midi=off_has_midi,
        item_id="__off__",
    )
    off_btn.clicked.connect(lambda: _stop_visualizer(gui))
    off_btn.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
    off_btn.customContextMenuRequested.connect(
        lambda pos, b=off_btn: _show_off_context_menu(gui, pos, b)
    )
    if is_main:
        if not hasattr(gui, '_viz_buttons'):
            gui._viz_buttons = {}
        gui._viz_buttons["__off__"] = off_btn
        if not hasattr(gui, '_viz_off_buttons_main'):
            gui._viz_off_buttons_main = []
        gui._viz_off_buttons_main.append(off_btn)
    else:
        if not hasattr(gui, '_viz_detached_buttons'):
            gui._viz_detached_buttons = {}
        gui._viz_detached_buttons["__off__"] = off_btn
        if not hasattr(gui, '_viz_off_buttons_detached'):
            gui._viz_off_buttons_detached = []
        gui._viz_off_buttons_detached.append(off_btn)
    layout.addWidget(off_btn)

    for item in _page_items:
        is_selected = active_id == item.id
        # Check MIDI
        has_midi = False
        try:
            try:
                from .gui import get_midi_manager
            except ImportError:
                from gui import get_midi_manager
            midi_mgr = get_midi_manager()
            has_midi = bool(midi_mgr.get_mappings_for_preset(f"viz_{item.id}"))
        except Exception:
            pass

        source_icon = "🎬" if item.source_type == "video" else "✨"
        display_name = f"{source_icon} {item.name}"

        thumb = _get_thumbnail(gui, item)

        btn = _create_visualizer_tile(
            name=display_name,
            color=item.color,
            is_selected=is_selected,
            has_midi=has_midi,
            item_id=item.id,
            thumbnail=thumb,
        )
        btn.clicked.connect(lambda checked=False, it=item: _viz_on_button_click(gui, it))
        btn.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
        btn.customContextMenuRequested.connect(
            lambda pos, it=item, b=btn, pg=page: _show_item_context_menu(gui, pos, it, b, pg)
        )

        if is_main:
            if not hasattr(gui, '_viz_buttons'):
                gui._viz_buttons = {}
            gui._viz_buttons[item.id] = btn
        else:
            if not hasattr(gui, '_viz_detached_buttons'):
                gui._viz_detached_buttons = {}
            gui._viz_detached_buttons[item.id] = btn
        layout.addWidget(btn)


# ---------------------------------------------------------------------------
#  Actions
# ---------------------------------------------------------------------------

def _viz_on_button_click(gui: 'LightingDesignerWindow', item: VisualizerItem):
    """Handle button click — Ctrl+click toggles multi-select, plain click plays."""
    modifiers = QApplication.keyboardModifiers()
    if modifiers & Qt.KeyboardModifier.ControlModifier:
        _viz_toggle_select(gui, item.id)
        return
    # Stop any active cycling (viz Play All AND exec Play All)
    _stop_play_all(gui)
    if hasattr(gui, '_exec_stop_play_all'):
        gui._exec_stop_play_all()
    # Normal click: clear selection and play
    if hasattr(gui, '_viz_selected_item_ids'):
        gui._viz_selected_item_ids.clear()
        _viz_refresh_select_borders(gui)
    _play_item(gui, item)


def _viz_toggle_select(gui: 'LightingDesignerWindow', item_id: str):
    """Toggle an item in the multi-select set and update its border."""
    if not hasattr(gui, '_viz_selected_item_ids'):
        gui._viz_selected_item_ids = set()
    sel = gui._viz_selected_item_ids
    if item_id in sel:
        sel.discard(item_id)
    else:
        sel.add(item_id)
    _viz_refresh_select_borders(gui)


def _viz_refresh_select_borders(gui: 'LightingDesignerWindow'):
    """Update selection / active borders on all cached buttons.

    This only calls btn.update() (repaint) — never setStyleSheet — so
    it cannot trigger a FlowLayout relayout or visual flicker.
    """
    sel = getattr(gui, '_viz_selected_item_ids', set())
    active_id = getattr(gui, '_viz_active_item_id', None)
    Btn = DraggableVisualizerButton

    # Update ALL OFF buttons across every page (each page has its own OFF
    # button but the dict only stores the last one — use the dedicated lists).
    off_state = Btn.BORDER_ACTIVE if active_id is None else Btn.BORDER_NORMAL
    for off_btn in (*getattr(gui, '_viz_off_buttons_main', []),
                    *getattr(gui, '_viz_off_buttons_detached', [])):
        try:
            from PyQt6 import sip
            if sip.isdeleted(off_btn):
                continue
        except Exception:
            pass
        off_btn.set_border_state(off_state)

    for buttons in (getattr(gui, '_viz_buttons', {}),
                    getattr(gui, '_viz_detached_buttons', {})):
        for iid, btn in buttons.items():
            try:
                from PyQt6 import sip
                if sip.isdeleted(btn):
                    continue
            except Exception:
                pass
            if iid == "__off__":
                # Already handled above for all pages
                continue
            if iid in sel:
                btn.set_border_state(Btn.BORDER_SELECTED)
            elif iid == active_id:
                btn.set_border_state(Btn.BORDER_ACTIVE)
            else:
                btn.set_border_state(Btn.BORDER_NORMAL)


def _play_item(gui: 'LightingDesignerWindow', item: VisualizerItem):
    """Play a visualizer item."""
    try:
        _viz_log(f"[VizTab] _play_item called: id={item.id}, type={item.source_type}, video_path='{item.video_path}', effect={item.effect_type}")
        _ensure_engine(gui)

        # When cycling (viz already active), skip the effect-engine stop so
        # fader-controlled presets and other execute-tab effects keep running.
        # The overlay system already yields to active colour effects.
        already_playing = getattr(gui, '_viz_active_item_id', None) is not None

        if not already_playing:
            # First play — stop the default look AND any running effects so
            # the visualizer overlay can drive the fixtures from a clean state.
            effect_eng = getattr(gui, 'effect_engine', None)
            if effect_eng:
                if effect_eng._active_effects:
                    effect_eng.stop_all_effects_htp(blackout=True, go_home=False)
                elif effect_eng._running:
                    effect_eng.stop_effect(blackout=True, send_home=False)
        # Suppress automatic restore while the visualizer is active
        gui._default_look_suppressed = True
        gui._default_look_active = False

        # Reconnect canvas if engine lost its reference
        engine = gui._viz_engine
        if engine._preview_canvas is None:
            canvas = getattr(gui, '_viz_canvas', None)
            if canvas is not None:
                try:
                    import sip
                except ImportError:
                    from PyQt6 import sip
                if not sip.isdeleted(canvas):
                    engine.set_preview_canvas(canvas)
                    _viz_log("[VizTab] Reconnected preview canvas to engine")

        _viz_log(f"[VizTab] engine exists={engine is not None}, canvas={engine._preview_canvas is not None}")

        # Validate video items have a path
        if item.source_type == "video" and not item.video_path:
            _viz_log(f"[VizTab] ERROR: Video item '{item.name}' has no video_path!")
            from PyQt6.QtWidgets import QMessageBox
            QMessageBox.warning(
                gui, "Video Not Found",
                f"The video item '{item.name}' has no video file assigned.\n"
                "Right-click the button and choose 'Edit' to assign a video file."
            )
            return

        if item.source_type == "video" and item.video_path:
            import os
            if not os.path.isfile(item.video_path):
                _viz_log(f"[VizTab] ERROR: Video file not found: {item.video_path}")
                from PyQt6.QtWidgets import QMessageBox
                QMessageBox.warning(
                    gui, "Video Not Found",
                    f"Video file not found:\n{item.video_path}\n\n"
                    "The file may have been moved or deleted."
                )
                return

        gui._viz_active_item_id = item.id
        # Set loop behavior based on playback mode (video items only)
        if item.source_type == "video":
            mode = getattr(gui, '_viz_playback_mode', 'stop')
            # When a cue/playlist is driving playback, the CuePlayer manages
            # repeat/continuous by advancing through items itself.  If the
            # individual item also self-loops, it never emits playback_finished
            # and the cue gets stuck on the first song forever (video appears
            # to "stop" instead of switching to the next song).  Only allow a
            # single directly-played song to self-loop.
            cue_active = False
            cp = getattr(gui, '_cue_player', None)
            if cp is not None and getattr(cp, '_playing', False):
                cue_active = True
            item.loop = (mode == 'repeat') and not cue_active

        # Detect if this is an effect overlay (engine decides; don't clobber song id)
        is_overlay = (item.source_type == "effect"
                      and engine._song_layer_item is not None
                      and engine._playing)
        if is_overlay:
            # Keep _viz_active_item_id pointing to the song so song stays highlighted
            gui._viz_active_item_id = engine._active_item.id if engine._active_item else item.id
        engine.play(item)

        # Kick off song-timeline preset playback (no-op if item has no saved timeline).
        # This stops any other HTP effects and fires choreographed presets in sync
        # with engine playback.
        try:
            try:
                from .song_timeline import start_song_timeline_playback as _start_stl
            except ImportError:
                from song_timeline import start_song_timeline_playback as _start_stl
            _start_stl(gui, item)
        except Exception as _stl_exc:
            _viz_log(f"[VizTab] start_song_timeline_playback failed: {_stl_exc}")

        # Verify playback actually started (decoder/effect created)
        if item.source_type == "video" and engine._video_decoder is None:
            _viz_log(f"[VizTab] WARNING: Video decoder failed to initialize for: {item.video_path}")
            from PyQt6.QtWidgets import QMessageBox
            QMessageBox.warning(
                gui, "Video Error",
                f"Failed to open video file:\n{item.video_path}\n\n"
                "The file format may not be supported. Try MP4 (H.264)."
            )

        # Lightweight highlight update — only changes button borders,
        # avoids the full grid teardown/rebuild that causes a visual
        # flicker (duplicate button appearing for a split second).
        _viz_refresh_select_borders(gui)

        # Update transport play/pause button if it exists
        ppb = getattr(gui, '_viz_play_pause_btn', None)
        if ppb is not None:
            ppb.setText("⏸")
        if hasattr(engine, '_paused'):
            engine._paused = False

        # Reset scrubber to start-of-track and clear any stuck-drag state.
        # Without this, a cue-triggered song change while the user happens
        # to have started a drag (or any prior glitch left `_dragging=True`)
        # would freeze the bar and silently swallow subsequent seek clicks
        # because `_on_position_changed` bails out while `_dragging` is set.
        scrub = getattr(gui, '_viz_scrubber', None)
        if scrub is not None:
            try:
                scrub._dragging = False
                scrub.setValue(0.0)
            except Exception:
                pass
        plbl = getattr(gui, '_viz_pos_label', None)
        if plbl is not None:
            try:
                plbl.setText("0:00 / 0:00")
            except Exception:
                pass
    except Exception as e:
        _viz_log(f"[VizTab] EXCEPTION in _play_item: {e}")
        import traceback
        traceback.print_exc()
        try:
            from PyQt6.QtWidgets import QMessageBox
            QMessageBox.critical(gui._get_active_window(), "Playback Error", f"Error playing item:\n{e}")
        except Exception:
            pass


def _test_playback(gui: 'LightingDesignerWindow'):
    """Play a synthetic test pattern directly on the canvas to verify the pipeline.

    This bypasses file I/O — creates colored frames in memory and feeds them
    to the engine/canvas.  If the user sees moving colors, the rendering
    pipeline works; if not, something in the widget hierarchy is broken.
    """
    from PyQt6.QtWidgets import QMessageBox
    from PyQt6.QtGui import QImage, QColor, QPainter
    from PyQt6.QtCore import QTimer, QRectF
    import time as _time

    _viz_log("[VizTab] _test_playback: START")
    _ensure_engine(gui)
    engine = gui._viz_engine

    # Make sure canvas is connected
    canvas = getattr(gui, '_viz_canvas', None)
    _viz_log(f"[VizTab] _test_playback: canvas={canvas}, engine.canvas={engine._preview_canvas}")
    if canvas is None:
        QMessageBox.warning(gui._get_active_window(), "Test", "No preview canvas found.\nGo to the VISUALIZER tab first.")
        return
    if engine._preview_canvas is None:
        engine.set_preview_canvas(canvas)
        _viz_log("[VizTab] _test_playback: re-connected canvas")

    # Stop any existing playback
    engine.stop()

    # Log canvas state
    _viz_log(f"[VizTab] _test_playback: canvas visible={canvas.isVisible()}, "
             f"size={canvas.width()}x{canvas.height()}, "
             f"mapped={canvas.isVisible()}")

    # Generate and send 90 frames (3 seconds at 30fps)
    _frame_idx = [0]
    _total_frames = 90
    _colors = [
        QColor(255, 0, 0),       # red
        QColor(0, 255, 0),       # green
        QColor(0, 0, 255),       # blue
        QColor(255, 255, 0),     # yellow
        QColor(255, 0, 255),     # magenta
        QColor(0, 255, 255),     # cyan
    ]

    def _send_test_frame():
        idx = _frame_idx[0]
        if idx >= _total_frames:
            _test_timer.stop()
            _viz_log(f"[VizTab] _test_playback: DONE — sent {idx} frames, canvas.frame_count={canvas._frame_count}")
            canvas.set_status("Test complete!")
            QTimer.singleShot(2000, canvas.clear_status)
            return

        # Create a colorful image
        w, h = 640, 360
        img = QImage(w, h, QImage.Format.Format_RGB32)
        color = _colors[idx % len(_colors)]
        # Animate: draw a moving bar
        img.fill(QColor(0, 0, 0))
        painter = QPainter(img)
        painter.setBrush(color)
        bar_x = int((idx / _total_frames) * w)
        painter.drawRect(bar_x, 0, 60, h)
        # Draw frame number
        painter.setPen(QColor(255, 255, 255))
        font = painter.font()
        font.setPointSize(24)
        painter.setFont(font)
        painter.drawText(QRectF(0, 0, w, h), Qt.AlignmentFlag.AlignCenter,
                         f"TEST FRAME {idx}")
        painter.end()

        canvas.set_frame(img)
        _frame_idx[0] = idx + 1

    _test_timer = QTimer(gui)
    _test_timer.timeout.connect(_send_test_frame)
    _test_timer.start(33)  # ~30fps
    canvas.set_status("Running test pattern...")
    _viz_log("[VizTab] _test_playback: timer started, sending frames...")


def _on_viz_playback_finished(gui: 'LightingDesignerWindow', finished_item_id: str):
    """Handle video playback completion based on current playback mode."""
    mode = getattr(gui, '_viz_playback_mode', 'stop')
    _viz_log(f"[VizTab] _on_viz_playback_finished: item_id={finished_item_id}, mode={mode}")

    # Guard against duplicate / stale signals.  The engine defers the signal
    # via QTimer.singleShot(0, …) so it can arrive after a new video has
    # already started.  Ignore the signal if the finished item is no longer
    # the active one.
    active_id = getattr(gui, '_viz_active_item_id', None)
    if active_id is not None and active_id != finished_item_id:
        _viz_log(f"[VizTab] _on_viz_playback_finished: IGNORING stale signal "
                 f"(finished={finished_item_id}, active={active_id})")
        return

    # If a song cue is actively playing, let the CuePlayer drive advancement
    # (crossfade / next slot / end-of-cue mode).  Skip the tab's own
    # stop/continuous/repeat handling to avoid the two fighting each other.
    cue_player = getattr(gui, '_cue_player', None)
    if cue_player is not None and (cue_player.is_playing or cue_player.is_paused):
        _viz_log("[VizTab] _on_viz_playback_finished: deferring to active CuePlayer")
        return

    # If this video was driven by a fader, always treat as 'stop' —
    # fader-triggered videos should never auto-advance to next.
    viz_fader_states = getattr(gui, '_viz_fader_states', {})
    fader_driven = any(
        s.get('item_id') == finished_item_id and s.get('active')
        for s in viz_fader_states.values()
    )
    if fader_driven:
        mode = 'stop'

    if mode == 'stop':
        # Engine already stopped (via _render_tick → stop());
        # do full overlay/channel cleanup matching _stop_visualizer.
        gui._viz_active_item_id = None
        gui._viz_active_ndi_source = None
        # Spatial mapper channels already zeroed by engine.stop();
        # clear the effect engine's reference too.
        eff_engine = getattr(gui, 'effect_engine', None)
        if eff_engine and hasattr(eff_engine, '_viz_spatial_channels'):
            eff_engine._viz_spatial_channels = set()
        # Blackout overlay-driven fixtures and clear overlay state
        _viz_cleanup_overlay(gui)
        gui._default_look_suppressed = False
        if hasattr(gui, '_maybe_restore_default_look'):
            gui._maybe_restore_default_look()
        # Bring down any fader that was driving this video
        _reset_viz_fader_for_item(gui, finished_item_id)
        _viz_refresh_select_borders(gui)
        return

    if mode == 'repeat':
        # Repeat mode — should have been loop=True so signal shouldn't fire,
        # but guard just in case
        try:
            items_dict = _get_items_dict(gui)
            item = items_dict.get(finished_item_id)
            if item:
                _viz_log(f"[VizTab] Repeat: replaying {item.name}")
                _play_item(gui, item)
            else:
                _viz_log(f"[VizTab] Repeat: item {finished_item_id} not found in items_dict")
        except Exception as exc:
            _viz_log(f"[VizTab] Repeat advance error: {exc}")
            import traceback; traceback.print_exc()
        return

    if mode == 'continuous':
        # Find the next video item within the SAME page/tab, then loop back
        try:
            items_dict = _get_items_dict(gui)
            pages = _get_pages(gui)

            # Find which page contains the finished item
            active_page = None
            for page in pages:
                if finished_item_id in page.item_ids:
                    active_page = page
                    break

            if active_page is None:
                _viz_log(f"[VizTab] Continuous: finished item {finished_item_id} not found on any page")
                gui._viz_active_item_id = None
                gui._viz_active_ndi_source = None
                eff_engine = getattr(gui, 'effect_engine', None)
                if eff_engine and hasattr(eff_engine, '_viz_spatial_channels'):
                    eff_engine._viz_spatial_channels = set()
                _viz_cleanup_overlay(gui)
                gui._default_look_suppressed = False
                if hasattr(gui, '_maybe_restore_default_look'):
                    gui._maybe_restore_default_look()
                refresh_visualizer_tab(gui)
                return

            # Build ordered list of video items in this page only,
            # sorted alphabetically by name to match the visual display order
            video_items = []
            for item_id in active_page.item_ids:
                item = items_dict.get(item_id)
                if item and item.source_type == "video":
                    video_items.append(item)
            video_items.sort(key=lambda x: x.name.lower())
            video_ids = [it.id for it in video_items]

            # Log the playlist order for debugging
            order_names = [items_dict[vid].name for vid in video_ids if vid in items_dict]
            _viz_log(f"[VizTab] Continuous: playlist order = {order_names}")

            if not video_ids:
                _viz_log("[VizTab] Continuous: no video items on page")
                gui._viz_active_item_id = None
                gui._viz_active_ndi_source = None
                eff_engine = getattr(gui, 'effect_engine', None)
                if eff_engine and hasattr(eff_engine, '_viz_spatial_channels'):
                    eff_engine._viz_spatial_channels = set()
                _viz_cleanup_overlay(gui)
                gui._default_look_suppressed = False
                if hasattr(gui, '_maybe_restore_default_look'):
                    gui._maybe_restore_default_look()
                refresh_visualizer_tab(gui)
                return

            # Find position of finished item and advance to next
            finished_name = items_dict[finished_item_id].name if finished_item_id in items_dict else '?'
            try:
                idx = video_ids.index(finished_item_id)
                next_idx = idx + 1
            except ValueError:
                _viz_log(f"[VizTab] Continuous: finished item '{finished_name}' not in video_ids, starting from 0")
                next_idx = 0

            # If we reached the end, wrap to the first video to keep
            # continuous mode running as an endless playlist.
            if next_idx >= len(video_ids):
                _viz_log(f"[VizTab] Continuous: last video '{finished_name}' finished — wrapping to first")
                next_idx = 0

            next_item = items_dict.get(video_ids[next_idx])
            if next_item:
                _viz_log(f"[VizTab] Continuous: '{finished_name}' [{idx}] → '{next_item.name}' [{next_idx}/{len(video_ids)}]")
                _play_item(gui, next_item)
            else:
                _viz_log(f"[VizTab] Continuous: next item not found")
                gui._viz_active_item_id = None
                gui._viz_active_ndi_source = None
                eff_engine = getattr(gui, 'effect_engine', None)
                if eff_engine and hasattr(eff_engine, '_viz_spatial_channels'):
                    eff_engine._viz_spatial_channels = set()
                _viz_cleanup_overlay(gui)
                gui._default_look_suppressed = False
                if hasattr(gui, '_maybe_restore_default_look'):
                    gui._maybe_restore_default_look()
                refresh_visualizer_tab(gui)
        except Exception as exc:
            _viz_log(f"[VizTab] Continuous advance error: {exc}")
            import traceback; traceback.print_exc()


def _reset_viz_fader_for_item(gui: 'LightingDesignerWindow', item_id: str):
    """If a fader was driving this visualizer item, bring it to 0."""
    viz_fader_states = getattr(gui, '_viz_fader_states', {})
    for fader_id, state in list(viz_fader_states.items()):
        if state.get('item_id') == item_id and state.get('active'):
            state['active'] = False
            # Reset engine fader level
            engine = getattr(gui, '_viz_engine', None)
            if engine:
                engine._fader_level = 1.0
            # Bring the physical slider(s) to 0
            if hasattr(gui, '_set_fader_to_zero'):
                gui._set_fader_to_zero(fader_id)
            print(f"[Visualizer Fader] {fader_id} reset (video {item_id} ended)")


def _viz_cleanup_overlay(gui: 'LightingDesignerWindow'):
    """Shared helper: blackout overlay-driven fixtures, release overlay
    channels, clear stored overlay frame/bounds, and remove overlay pixmap
    items from all scenes."""
    # Blackout any fixtures the overlay was driving and release channel claims
    prev_driven = getattr(gui, '_viz_overlay_active_fixtures', set())
    if prev_driven and hasattr(gui, '_blackout_overlay_fixtures'):
        gui._blackout_overlay_fixtures(prev_driven)
        gui._viz_overlay_active_fixtures = set()
    if hasattr(gui, '_release_viz_overlay_channels'):
        gui._release_viz_overlay_channels()
    # Clear stored frame data so fixture-colour sampling stops immediately
    gui._viz_overlay_frame = None
    gui._viz_overlay_bounds = None
    # Remove overlay pixmap from main scene
    scene = getattr(gui, '_main_location_scene', None) or getattr(gui, 'location_scene', None)
    if hasattr(gui, '_viz_overlay_item') and gui._viz_overlay_item is not None:
        if scene:
            try:
                scene.removeItem(gui._viz_overlay_item)
            except Exception:
                pass
        gui._viz_overlay_item = None
    # Remove overlay pixmap from detached scenes
    for idx, view_data in enumerate(getattr(gui, '_detached_location_views', [])):
        attr_name = f'_viz_overlay_item_detached_{idx}'
        obj = getattr(gui, attr_name, None)
        if obj is not None:
            det_scene = view_data.get('scene')
            if det_scene:
                try:
                    det_scene.removeItem(obj)
                except Exception:
                    pass
            setattr(gui, attr_name, None)


def _stop_visualizer(gui: 'LightingDesignerWindow'):
    """Stop all visualizer playback."""
    # Stop Play All cycling if active
    _stop_play_all(gui)
    # Stop any song-timeline preset playback
    try:
        try:
            from .song_timeline import stop_song_timeline_playback as _stop_stl
        except ImportError:
            from song_timeline import stop_song_timeline_playback as _stop_stl
        _stop_stl(gui)
    except Exception:
        pass
    _ensure_engine(gui)
    gui._viz_active_item_id = None
    gui._viz_active_ndi_source = None
    gui._viz_engine.stop()
    # Zero and clear spatial mapper's controlled channels so the effect engine
    # is free to write to those channels again.
    gui._viz_engine.spatial_mapper.zero_channels()
    engine = getattr(gui, 'effect_engine', None)
    if engine and hasattr(engine, '_viz_spatial_channels'):
        engine._viz_spatial_channels = set()
    # Blackout overlay-driven fixtures, release overlay channels, remove pixmaps
    _viz_cleanup_overlay(gui)
    # Lift default-look suppression and restore it now that the visualizer
    # is no longer driving fixtures.
    gui._default_look_suppressed = False
    if hasattr(gui, '_maybe_restore_default_look'):
        gui._maybe_restore_default_look()
    _viz_refresh_select_borders(gui)
    # Reset transport controls
    ppb = getattr(gui, '_viz_play_pause_btn', None)
    if ppb is not None:
        ppb.setText("▶")
    scrub = getattr(gui, '_viz_scrubber', None)
    if scrub is not None:
        scrub.setValue(0.0)
    plbl = getattr(gui, '_viz_pos_label', None)
    if plbl is not None:
        plbl.setText("0:00 / 0:00")


# ---------------------------------------------------------------------------
#  Play All — cycle through every effect on a page
# ---------------------------------------------------------------------------

def _play_all_on_page(gui: 'LightingDesignerWindow', tab_idx: int):
    """Ask for duration, then cycle through every item on the given page."""
    pages = _get_pages(gui)
    if tab_idx < 0 or tab_idx >= len(pages):
        return
    page = pages[tab_idx]
    items_dict = _get_items_dict(gui)
    page_items = [items_dict[iid] for iid in page.item_ids if iid in items_dict]
    if not page_items:
        return

    # Stop any existing cycle first
    _stop_play_all(gui)

    seconds, ok = QInputDialog.getInt(
        gui, "Play All",
        "Seconds per effect:",
        value=10, min=1, max=600, step=1,
    )
    if not ok:
        return

    # Sort same as the button grid
    page_items.sort(key=lambda x: x.name.lower())

    # State stored on gui so the timer callback can advance
    gui._viz_play_all_items = page_items
    gui._viz_play_all_index = 0
    gui._viz_play_all_interval = seconds * 1000  # ms

    # Play the first item immediately
    _play_item(gui, page_items[0])

    # Create a timer that advances to the next item
    timer = QTimer(gui)
    timer.setInterval(seconds * 1000)
    timer.timeout.connect(lambda: _play_all_advance(gui))
    timer.start()
    gui._viz_play_all_timer = timer

    refresh_visualizer_tab(gui)


def _play_all_advance(gui: 'LightingDesignerWindow'):
    """Move to the next item in the Play All cycle."""
    items = getattr(gui, '_viz_play_all_items', None)
    if not items:
        _stop_play_all(gui)
        return
    idx = getattr(gui, '_viz_play_all_index', 0) + 1
    if idx >= len(items):
        idx = 0  # loop back to the start
    gui._viz_play_all_index = idx
    _play_item(gui, items[idx])


def _stop_play_all(gui: 'LightingDesignerWindow'):
    """Stop the Play All cycling timer (if running)."""
    timer = getattr(gui, '_viz_play_all_timer', None)
    if timer is not None:
        timer.stop()
        timer.deleteLater()
    gui._viz_play_all_timer = None
    gui._viz_play_all_items = None
    gui._viz_play_all_index = 0


def _play_selected_items(gui: 'LightingDesignerWindow'):
    """Cycle through Ctrl-selected items with a user-specified interval."""
    sel = getattr(gui, '_viz_selected_item_ids', set())
    if not sel:
        return
    items_dict = _get_items_dict(gui)
    selected = [items_dict[sid] for sid in sel if sid in items_dict]
    if not selected:
        return
    selected.sort(key=lambda x: x.name.lower())

    # Stop any existing cycle
    _stop_play_all(gui)

    seconds, ok = QInputDialog.getInt(
        gui, "Play Selected",
        f"Seconds per effect ({len(selected)} selected):",
        value=10, min=1, max=600, step=1,
    )
    if not ok:
        return

    gui._viz_play_all_items = selected
    gui._viz_play_all_index = 0

    _play_item(gui, selected[0])

    timer = QTimer(gui)
    timer.setInterval(seconds * 1000)
    timer.timeout.connect(lambda: _play_all_advance(gui))
    timer.start()
    gui._viz_play_all_timer = timer

    # Clear selection highlights after starting
    gui._viz_selected_item_ids.clear()
    _viz_refresh_select_borders(gui)


def _on_overlay_toggle(gui: 'LightingDesignerWindow', checked: bool):
    """Enable/disable visualizer overlay on the Stage Layout view."""
    _ensure_engine(gui)
    gui._viz_stage_overlay = checked
    # Persist setting
    if hasattr(gui, 'app_settings'):
        gui.app_settings['viz_stage_overlay'] = checked
        gui._save_app_settings()

    # Keep main + detached overlay toggle buttons visually in sync
    for attr in ('_viz_overlay_toggle', '_viz_overlay_toggle_detached'):
        btn = getattr(gui, attr, None)
        if btn is not None:
            try:
                btn.blockSignals(True)
                btn.setChecked(checked)
                btn.blockSignals(False)
            except RuntimeError:
                pass  # widget deleted

    if checked:
        # Show the draggable positioning rect on the stage
        if hasattr(gui, '_ensure_viz_overlay_rect'):
            gui._ensure_viz_overlay_rect()
        # Connect frame signal -> stage overlay updater
        try:
            gui._viz_engine.frame_ready.disconnect(gui._update_viz_stage_overlay)
        except (TypeError, RuntimeError):
            pass
        gui._viz_engine.frame_ready.connect(gui._update_viz_stage_overlay)
    else:
        # Disconnect and clear overlay + positioning rect
        try:
            gui._viz_engine.frame_ready.disconnect(gui._update_viz_stage_overlay)
        except (TypeError, RuntimeError):
            pass
        gui._clear_viz_stage_overlay()
        if hasattr(gui, '_remove_viz_overlay_rect'):
            gui._remove_viz_overlay_rect()


def _open_fullscreen(gui: 'LightingDesignerWindow', screen_combo: QComboBox):
    """Open fullscreen output on the selected monitor."""
    _ensure_engine(gui)
    screen_idx = screen_combo.currentData()
    if screen_idx is None:
        screen_idx = -1
    gui._viz_engine.open_fullscreen(screen_idx)
    # Hook the window's closed signal so Escape-key close also persists state
    fs_win = getattr(gui._viz_engine, '_fullscreen_window', None)
    if fs_win is not None:
        def _on_fs_closed():
            # Only clear when user closes (not on app shutdown / explicit _close_fullscreen)
            if not getattr(gui, '_closing_app', False):
                if hasattr(gui, 'app_settings'):
                    gui.app_settings['viz_fullscreen_active'] = False
                    gui._save_app_settings()
        try:
            fs_win.closed.connect(_on_fs_closed)
        except Exception:
            pass
    # Persist fullscreen state
    if hasattr(gui, 'app_settings'):
        gui.app_settings['viz_fullscreen_active'] = True
        gui.app_settings['viz_fullscreen_screen_idx'] = screen_idx
        gui._save_app_settings()


def _close_fullscreen(gui: 'LightingDesignerWindow'):
    """Close the fullscreen output window."""
    _ensure_engine(gui)
    gui._viz_engine.close_fullscreen()
    # Persist fullscreen state
    if hasattr(gui, 'app_settings'):
        gui.app_settings['viz_fullscreen_active'] = False
        gui._save_app_settings()


def _restore_viz_overlay(gui: 'LightingDesignerWindow'):
    """Restore the Overlay on Stage toggle if it was active when settings were last saved."""
    try:
        settings = getattr(gui, 'app_settings', {})
        if not settings.get('viz_stage_overlay', False):
            return

        def _do_restore_overlay():
            try:
                toggle = getattr(gui, '_viz_overlay_toggle', None)
                if toggle is not None:
                    toggle.setChecked(True)  # fires toggled → _on_overlay_toggle
                    _viz_log("[VizTab] Restored overlay on stage from saved settings")
            except Exception as e:
                _viz_log(f"[VizTab] Failed to restore overlay: {e}")

        from PyQt6.QtCore import QTimer
        QTimer.singleShot(1500, _do_restore_overlay)
    except Exception as e:
        _viz_log(f"[VizTab] Failed to schedule overlay restore: {e}")


def _restore_viz_fullscreen(gui: 'LightingDesignerWindow', screen_combo: QComboBox):
    """Restore fullscreen output if it was active when settings were last saved."""
    try:
        settings = getattr(gui, 'app_settings', {})
        if not settings.get('viz_fullscreen_active', False):
            return
        saved_idx = settings.get('viz_fullscreen_screen_idx', -1)

        def _do_restore():
            try:
                _ensure_engine(gui)
                # Use the saved screen index directly (more reliable than combo
                # which may not have finished layout yet).
                idx = saved_idx
                screens = QApplication.screens()
                if idx < 0 or idx >= len(screens):
                    idx = 1 if len(screens) > 1 else 0
                gui._viz_engine.open_fullscreen(idx)
                # Hook closed signal so Escape-key close persists state
                fs_win = getattr(gui._viz_engine, '_fullscreen_window', None)
                if fs_win is not None:
                    def _on_fs_closed():
                        if not getattr(gui, '_closing_app', False):
                            if hasattr(gui, 'app_settings'):
                                gui.app_settings['viz_fullscreen_active'] = False
                                gui._save_app_settings()
                    try:
                        fs_win.closed.connect(_on_fs_closed)
                    except Exception:
                        pass
                # Sync combo selection to match
                for i in range(screen_combo.count()):
                    if screen_combo.itemData(i) == idx:
                        screen_combo.setCurrentIndex(i)
                        break
                print(f"[Visualizer] Restored fullscreen on monitor {idx}")
            except Exception as e:
                print(f"[Visualizer] Failed to restore fullscreen: {e}")

        from PyQt6.QtCore import QTimer
        QTimer.singleShot(1200, _do_restore)
    except Exception as e:
        print(f"[Visualizer] Failed to schedule fullscreen restore: {e}")


def _populate_screen_combo(combo: QComboBox):
    """Populate the screen/monitor combo box."""
    combo.clear()
    screens = QApplication.screens()
    for i, screen in enumerate(screens):
        geo = screen.geometry()
        name = screen.name() or f"Screen {i + 1}"
        combo.addItem(f"{name} ({geo.width()}x{geo.height()})", i)


# ---------------------------------------------------------------------------
#  Add items
# ---------------------------------------------------------------------------

def _add_effect_item(gui: 'LightingDesignerWindow'):
    """Open dialog to create a new visual effect item."""
    dlg = EffectEditorDialog(gui)
    if dlg.exec() == QDialog.DialogCode.Accepted:
        item = dlg.get_item()
        _add_item_to_project(gui, item)
    dlg.deleteLater()


def _transcode_video_with_progress(gui, src_path: str, target_w: int = 1280,
                                    target_h: int = 720) -> str | None:
    """Transcode *src_path* in a background thread while showing a progress dialog.

    Returns the proxy path, or None if not needed / failed.
    """
    if not _needs_proxy(src_path, target_w, target_h):
        return None

    # Already cached?
    proxy = _proxy_cache.get(src_path)
    if proxy and os.path.isfile(proxy):
        return proxy

    from PyQt6.QtWidgets import QProgressDialog
    from PyQt6.QtCore import Qt, QTimer, QEventLoop
    import threading

    dlg = QProgressDialog("Optimizing video for smooth playback…",
                          None, 0, 0, gui)  # indeterminate
    dlg.setWindowModality(Qt.WindowModality.WindowModal)
    dlg.setWindowTitle("Importing Video")
    dlg.setMinimumDuration(0)
    dlg.setCancelButton(None)  # can't cancel
    dlg.setMinimumWidth(380)
    dlg.show()

    result: list = [None]
    def _worker():
        result[0] = _create_video_proxy(src_path, target_w, target_h)

    t = threading.Thread(target=_worker, daemon=True)
    t.start()

    # Use a proper QEventLoop + QTimer so the main thread's message pump
    # runs normally and Windows doesn't flag the app as "Not Responding"
    # during long transcodes.
    loop = QEventLoop(gui)
    poll_timer = QTimer()
    poll_timer.setInterval(200)
    def _check_done():
        if not t.is_alive():
            poll_timer.stop()
            loop.quit()
    poll_timer.timeout.connect(_check_done)
    poll_timer.start()
    loop.exec()

    dlg.close()
    return result[0]


def _add_video_item(gui: 'LightingDesignerWindow'):
    """Open file dialog to add one or more videos, then create items for them.

    Duplicate names (case-insensitive) are silently skipped.
    """
    paths, _ = QFileDialog.getOpenFileNames(
        gui, "Select Video File(s)", "",
        "Video Files (*.mp4 *.avi *.mov *.mkv *.wmv *.webm *.flv *.ts *.m4v "
        "*.mpg *.mpeg *.3gp *.ogv *.vob);;All Files (*)"
    )
    if not paths:
        return

    existing_names = _get_existing_item_names(gui)
    skipped: list[str] = []
    last_item: VisualizerItem | None = None

    for path in paths:
        name = os.path.splitext(os.path.basename(path))[0]

        # Skip if an item with this name already exists
        if name.lower() in {n.lower() for n in existing_names}:
            _viz_log(f"[VizTab] Skipping duplicate video name: '{name}'")
            skipped.append(name)
            continue

        _viz_log(f"[VizTab] _add_video_item: selected path='{path}'")

        # Validate using ffprobe (supports all codecs) with cv2 fallback
        err = _validate_video_file(path)
        if err:
            from PyQt6.QtWidgets import QMessageBox
            QMessageBox.warning(gui._get_active_window(), "Video Error",
                                f"Cannot use this video file:\n{path}\n\n{err}")
            continue
        _viz_log(f"[VizTab] Video validated OK: {path}")

        # Transcode to fast-decode proxy at import time (with progress UI)
        proxy = _transcode_video_with_progress(gui, path)
        _viz_log(f"[VizTab] Proxy result: {proxy}")

        item = VisualizerItem(
            name=name,
            source_type="video",
            video_path=path,
            proxy_path=proxy or "",
            loop=True,
            color="#4488cc",
        )
        _viz_log(f"[VizTab] Created video item: id={item.id}, name='{item.name}', proxy='{item.proxy_path}'")
        _add_item_to_project(gui, item)
        existing_names.add(name)
        last_item = item

    if skipped:
        from PyQt6.QtWidgets import QMessageBox
        QMessageBox.information(
            gui._get_active_window(), "Skipped Duplicates",
            f"The following videos were skipped because they already exist:\n\n"
            + "\n".join(skipped))

    # Auto-play the last successfully added video
    if last_item is not None:
        _play_item(gui, last_item)


def _youtube_download_options(download_dir, progress_hook):
    import imageio_ffmpeg
    import shutil
    options = {
        'format': ('bestvideo[height<=1080][ext=mp4]+bestaudio[ext=m4a]/'
                   'bestvideo[height<=1080]+bestaudio/best[height<=1080]/'
                   'bestvideo+bestaudio/best'),
        'ffmpeg_location': imageio_ffmpeg.get_ffmpeg_exe(),
        'outtmpl': os.path.join(download_dir, '%(title).150B [%(id)s].%(ext)s'),
        'progress_hooks': [progress_hook],
        'quiet': True,
        'no_warnings': False,
        'noplaylist': True,
    }
    runtimes = {}
    for name in ('deno', 'node'):
        executable = shutil.which(name)
        if executable:
            runtimes[name] = {'path': executable}
    if runtimes:
        options['js_runtimes'] = runtimes
    return options


def _add_youtube_item(gui: 'LightingDesignerWindow'):
    """Prompt for a YouTube (or compatible) URL, download via yt-dlp, then
    add the resulting video to the current page — same pipeline as Add Video.
    """
    try:
        import yt_dlp  # noqa: F401
    except ImportError:
        from PyQt6.QtWidgets import QMessageBox
        QMessageBox.warning(
            gui._get_active_window(), "Missing Dependency",
            "The <b>yt-dlp</b> package is required for YouTube downloads.\n\n"
            "Install it with:\n<code>pip install yt-dlp</code>")
        return

    # --- URL input dialog ---
    from PyQt6.QtWidgets import QMessageBox
    url, ok = QInputDialog.getText(
        gui._get_active_window(), "Add YouTube Video",
        "Paste a YouTube (or supported) URL:",
        QLineEdit.EchoMode.Normal, "")
    if not ok or not url.strip():
        return
    url = url.strip()

    # Basic sanity check — yt-dlp supports many sites, but reject obviously
    # invalid strings that would just cause confusing errors.
    if not url.startswith(("http://", "https://")):
        QMessageBox.warning(gui._get_active_window(), "Invalid URL",
                            "Please enter a full URL starting with http:// or https://")
        return

    # --- Ask which tab (page) to add the video to ---
    pages = _get_pages(gui)
    if len(pages) > 1:
        page_names = [p.name for p in pages]
        # Default to whichever tab is currently selected
        current_idx = 0
        detached_tabs = getattr(gui, '_viz_detached_page_tabs', None)
        if detached_tabs and detached_tabs.isVisible():
            current_idx = detached_tabs.currentIndex()
        elif hasattr(gui, '_viz_page_tabs') and gui._viz_page_tabs:
            current_idx = gui._viz_page_tabs.currentIndex()
        current_idx = max(0, min(current_idx, len(page_names) - 1))

        chosen, ok2 = QInputDialog.getItem(
            gui._get_active_window(), "Choose Tab",
            "Add the YouTube video to which tab?",
            page_names, current_idx, False)
        if not ok2:
            return
        # Switch to the chosen tab so _add_item_to_project picks it up
        chosen_idx = page_names.index(chosen)
        try:
            if detached_tabs and detached_tabs.isVisible():
                detached_tabs.setCurrentIndex(chosen_idx)
            elif hasattr(gui, '_viz_page_tabs') and gui._viz_page_tabs:
                gui._viz_page_tabs.setCurrentIndex(chosen_idx)
        except Exception:
            pass

    # --- Progress dialog ---
    from PyQt6.QtWidgets import QProgressDialog
    from PyQt6.QtCore import QEventLoop, QTimer
    import threading, tempfile, re as _re

    dlg = QProgressDialog("Fetching video information…", "Cancel", 0, 100,
                          gui._get_active_window())
    dlg.setWindowModality(Qt.WindowModality.WindowModal)
    dlg.setWindowTitle("Downloading YouTube Video")
    dlg.setMinimumDuration(0)
    dlg.setMinimumWidth(420)
    dlg.setValue(0)
    dlg.show()

    # Shared state between worker thread and main thread
    result: dict = {"path": None, "title": None, "error": None}
    cancelled = threading.Event()

    def _worker():
        import yt_dlp
        download_dir = os.path.join(tempfile.gettempdir(), "ld_youtube_downloads")
        os.makedirs(download_dir, exist_ok=True)

        def _progress_hook(d):
            if cancelled.is_set():
                raise yt_dlp.utils.DownloadCancelled()
            status = d.get("status", "")
            if status == "downloading":
                total = d.get("total_bytes") or d.get("total_bytes_estimate") or 0
                downloaded = d.get("downloaded_bytes", 0)
                if total > 0:
                    pct = int(downloaded * 100 / total)
                    result["_progress"] = min(pct, 99)

        ydl_opts = _youtube_download_options(download_dir, _progress_hook)
        try:
            with yt_dlp.YoutubeDL(ydl_opts) as ydl:
                info = ydl.extract_info(url, download=True)
                if cancelled.is_set():
                    return
                result["title"] = info.get("title", "YouTube Video")
                downloads = info.get('requested_downloads') or []
                result["path"] = (info.get('filepath')
                                  or next((entry.get('filepath') for entry in downloads if entry.get('filepath')), None)
                                  or ydl.prepare_filename(info))
                # yt-dlp may change extension after merge
                if not os.path.isfile(result["path"]):
                    base, _ = os.path.splitext(result["path"])
                    for ext in (".mp4", ".mkv", ".webm"):
                        candidate = base + ext
                        if os.path.isfile(candidate):
                            result["path"] = candidate
                            break
        except Exception as exc:
            if not cancelled.is_set():
                result["error"] = str(exc)

    result["_progress"] = 0
    t = threading.Thread(target=_worker, daemon=True)
    t.start()

    loop = QEventLoop(gui)
    poll_timer = QTimer()
    poll_timer.setInterval(250)

    def _poll():
        if dlg.wasCanceled():
            cancelled.set()
            poll_timer.stop()
            loop.quit()
            return
        pct = result.get("_progress", 0)
        dlg.setValue(pct)
        if pct > 0:
            dlg.setLabelText(f"Downloading… {pct}%")
        if not t.is_alive():
            poll_timer.stop()
            loop.quit()

    poll_timer.timeout.connect(_poll)
    poll_timer.start()
    loop.exec()
    dlg.close()

    if cancelled.is_set():
        return

    if result["error"]:
        QMessageBox.warning(gui._get_active_window(), "Download Failed",
                            f"Could not download the video:\n\n{result['error']}")
        return

    path = result["path"]
    if not path or not os.path.isfile(path):
        QMessageBox.warning(gui._get_active_window(), "Download Failed",
                            "Download completed but the video file was not found.")
        return

    # --- Feed into existing pipeline (validate → transcode → create item) ---
    title = result["title"] or os.path.splitext(os.path.basename(path))[0]
    existing_names = _get_existing_item_names(gui)
    if title.lower() in {n.lower() for n in existing_names}:
        QMessageBox.information(gui._get_active_window(), "Already Exists",
                                f"A video named '{title}' already exists.")
        return

    err = _validate_video_file(path)
    if err:
        QMessageBox.warning(gui._get_active_window(), "Video Error",
                            f"Downloaded video is not usable:\n{err}")
        return

    proxy = _transcode_video_with_progress(gui, path)

    item = VisualizerItem(
        name=title,
        source_type="video",
        video_path=path,
        proxy_path=proxy or "",
        source_url=url,
        loop=True,
        color="#cc4444",
    )
    _viz_log(f"[VizTab] Created YouTube item: id={item.id}, name='{item.name}', url='{url}'")
    _add_item_to_project(gui, item)
    refresh_visualizer_tab(gui)


def _add_audio_item(gui: 'LightingDesignerWindow'):
    """Open file dialog to add audio files to the visualizer page."""
    paths, _ = QFileDialog.getOpenFileNames(
        gui, "Select Audio File(s)", "",
        "Audio Files (*.mp3 *.wav *.flac *.ogg *.aac *.m4a *.wma *.opus);;All Files (*)"
    )
    if not paths:
        return

    existing_names = _get_existing_item_names(gui)
    skipped: list[str] = []
    last_item: VisualizerItem | None = None

    for path in paths:
        name = os.path.splitext(os.path.basename(path))[0]

        if name.lower() in {n.lower() for n in existing_names}:
            _viz_log(f"[VizTab] Skipping duplicate audio name: '{name}'")
            skipped.append(name)
            continue

        _viz_log(f"[VizTab] _add_audio_item: selected path='{path}'")

        item = VisualizerItem(
            name=name,
            source_type="audio",
            video_path=path,
            loop=False,
            color="#44aa44",
        )
        _viz_log(f"[VizTab] Created audio item: id={item.id}, name='{item.name}'")
        _add_item_to_project(gui, item)
        existing_names.add(name)
        last_item = item

    if skipped:
        from PyQt6.QtWidgets import QMessageBox
        QMessageBox.information(
            gui._get_active_window(), "Skipped Duplicates",
            f"The following audio files were skipped because they already exist:\n\n"
            + "\n".join(skipped))

    if last_item is not None:
        _play_item(gui, last_item)


def _add_item_to_project(gui: 'LightingDesignerWindow', item: VisualizerItem):
    """Add a visualizer item to the project and current page."""
    if not hasattr(gui.project, '_visualizer_items'):
        gui.project._visualizer_items = []
    # Ensure the name is unique across all existing items
    existing_names = _get_existing_item_names(gui)
    item.name = _make_unique_name(item.name, existing_names)
    gui.project._visualizer_items.append(item)

    pages = _get_pages(gui)
    # Add to the currently active page tab — prefer the detached window
    # if it exists and is visible, otherwise fall back to the embedded tabs.
    current_page_idx = 0
    detached_tabs = getattr(gui, '_viz_detached_page_tabs', None)
    if detached_tabs and detached_tabs.isVisible():
        current_page_idx = detached_tabs.currentIndex()
    elif hasattr(gui, '_viz_page_tabs') and gui._viz_page_tabs:
        current_page_idx = gui._viz_page_tabs.currentIndex()
    # Clamp to valid page range — special tabs (All Media, Inputs, Cue List)
    # have indices >= len(pages); fall back to page 0 in that case.
    if current_page_idx >= len(pages):
        current_page_idx = 0
    if 0 <= current_page_idx < len(pages):
        pages[current_page_idx].item_ids.append(item.id)
        _viz_log(f"[VizTab] Added item '{item.name}' (id={item.id}) to page '{pages[current_page_idx].name}' (idx={current_page_idx})")

    _sync_items_to_engine(gui)
    if hasattr(gui, '_mark_dirty'):
        gui._mark_dirty()
    # Defer UI refresh to the next event loop iteration.  Running
    # refresh_visualizer_tab() synchronously here can trigger
    # "SystemError: returned a result with an exception set" on
    # Python 3.12+ when _add_item_to_project is reached after a
    # QEventLoop.exec() inside a button-click slot (e.g. YouTube
    # import or video transcode).  The singleShot ensures we are in
    # a clean event-loop frame with no stale exception state.
    QTimer.singleShot(0, lambda: refresh_visualizer_tab(gui))


# ---------------------------------------------------------------------------
#  Tab reorder (drag-and-drop)
# ---------------------------------------------------------------------------

def _on_tab_moved(gui: 'LightingDesignerWindow', page_tabs: QTabWidget):
    """Sync the underlying page list after the user drags a tab."""
    tab_bar = page_tabs.tabBar()
    pages = _get_pages(gui)
    page_by_id = {p.id: p for p in pages}

    # If the Inputs tab is not last, move it back
    for i in range(tab_bar.count()):
        if tab_bar.tabData(i) == "__inputs__" and i != tab_bar.count() - 1:
            tab_bar.blockSignals(True)
            tab_bar.moveTab(i, tab_bar.count() - 1)
            tab_bar.blockSignals(False)
            break

    # Rebuild page list from current tab order
    new_pages = []
    for i in range(tab_bar.count()):
        pid = tab_bar.tabData(i)
        if pid and pid != "__inputs__" and pid in page_by_id:
            new_pages.append(page_by_id[pid])

    if new_pages and new_pages != pages:
        gui.project._visualizer_pages = new_pages
        if hasattr(gui, '_mark_dirty'):
            gui._mark_dirty()
        # Sync the other tab widget (detached / main) if it exists
        other = None
        if page_tabs is getattr(gui, '_viz_page_tabs', None):
            other = getattr(gui, '_viz_detached_page_tabs', None)
        elif page_tabs is getattr(gui, '_viz_detached_page_tabs', None):
            other = getattr(gui, '_viz_page_tabs', None)
        if other is not None:
            idx = other.currentIndex()
            other.blockSignals(True)
            _populate_page_tabs(gui, other, is_main=(other is getattr(gui, '_viz_page_tabs', None)))
            if 0 <= idx < other.count():
                other.setCurrentIndex(idx)
            other.blockSignals(False)


# ---------------------------------------------------------------------------
#  Page management
# ---------------------------------------------------------------------------

def _add_page(gui: 'LightingDesignerWindow'):
    """Add a new visualizer page."""
    pages = _get_pages(gui)
    name = f"Page {len(pages) + 1}"
    # Use the gui's input dialog if available
    if hasattr(gui, '_show_input_dialog'):
        result_name, ok = gui._show_input_dialog("Add Page", "Page name:", name)
        if not ok or not result_name.strip():
            return
        name = result_name.strip()

    page = VisualizerPage(name=name)
    pages.append(page)
    if hasattr(gui, '_mark_dirty'):
        gui._mark_dirty()
    refresh_visualizer_tab(gui)
    if hasattr(gui, '_viz_page_tabs') and gui._viz_page_tabs:
        gui._viz_page_tabs.setCurrentIndex(gui._viz_page_tabs.count() - 1)


def _rename_page(gui: 'LightingDesignerWindow', tab_idx: int):
    """Rename a visualizer page."""
    pages = _get_pages(gui)
    if 0 <= tab_idx < len(pages):
        old_name = pages[tab_idx].name
        if hasattr(gui, '_show_input_dialog'):
            name, ok = gui._show_input_dialog("Rename Page", "Page name:", old_name)
            if ok and name.strip():
                pages[tab_idx].name = name.strip()
                if hasattr(gui, '_mark_dirty'):
                    gui._mark_dirty()
                refresh_visualizer_tab(gui)


def _delete_page(gui: 'LightingDesignerWindow', tab_idx: int):
    """Delete a visualizer page."""
    pages = _get_pages(gui)
    if len(pages) <= 1:
        return
    if 0 <= tab_idx < len(pages):
        pages.pop(tab_idx)
        if hasattr(gui, '_mark_dirty'):
            gui._mark_dirty()
        refresh_visualizer_tab(gui)


# ---------------------------------------------------------------------------
#  Context menus
# ---------------------------------------------------------------------------

def _show_page_context_menu(gui: 'LightingDesignerWindow', pos, page_tabs: QTabWidget):
    """Context menu for page tab bar."""
    tab_bar = page_tabs.tabBar()
    tab_idx = tab_bar.tabAt(pos)

    menu = QMenu(tab_bar)
    menu.setStyleSheet(_get_menu_stylesheet())

    if tab_idx >= 0:
        rename_action = menu.addAction("✏️ Rename Page")
        rename_action.triggered.connect(lambda: _rename_page(gui, tab_idx))
        pages = _get_pages(gui)
        if len(pages) > 1:
            delete_action = menu.addAction("🗑️ Delete Page")
            delete_action.triggered.connect(lambda: _delete_page(gui, tab_idx))
        menu.addSeparator()
        # Play All effects on this page
        play_all_action = menu.addAction("▶️ Play All")
        play_all_action.triggered.connect(lambda: _play_all_on_page(gui, tab_idx))
        # Stop Play All (only visible when cycling)
        if getattr(gui, '_viz_play_all_timer', None) is not None:
            stop_all_action = menu.addAction("⏹ Stop Play All")
            stop_all_action.triggered.connect(lambda: _stop_play_all(gui))

    menu.addSeparator()
    add_action = menu.addAction("➕ Add Page")
    add_action.triggered.connect(lambda: _add_page(gui))

    menu.exec(tab_bar.mapToGlobal(pos))


def _add_cue_menu_items(gui: 'LightingDesignerWindow', menu: QMenu, item: VisualizerItem):
    """Add 'Add to Cue' and 'Play Next in Cue' items to a context menu."""
    try:
        from .cue_manager import SongCue, ensure_cue_player
    except ImportError:
        from cue_manager import SongCue, ensure_cue_player

    def _ensure_active_cue() -> SongCue | None:
        """Return the active cue, prompting to create one if none exists."""
        cues = getattr(getattr(gui, 'project', None), '_song_cues', [])
        aid = getattr(gui, '_active_cue_id', None)
        cue = next((c for c in cues if c.id == aid), None)
        if cue is None and cues:
            cue = cues[0]
        if cue is None:
            # Prompt to create a new cue
            name, ok = QInputDialog.getText(gui._get_active_window(),
                                            "Create Cue", "No cue selected. Name your new cue:")
            if not ok or not name.strip():
                return None
            cue = SongCue(name=name.strip())
            if not hasattr(gui.project, '_song_cues'):
                gui.project._song_cues = []
            gui.project._song_cues.append(cue)
            gui._active_cue_id = cue.id
            _refresh_cue_tabs(gui)
        return cue

    def _add_to_cue():
        cue = _ensure_active_cue()
        if cue is None:
            return
        if item.id not in cue.item_ids:
            cue.item_ids.append(item.id)
        else:
            # Allow duplicates — same song can appear multiple times
            cue.item_ids.append(item.id)
        _refresh_cue_tabs(gui)
        if hasattr(gui, '_mark_dirty'):
            gui._mark_dirty()

    def _play_next_in_cue():
        """Insert this song right after the currently playing slot."""
        cp = ensure_cue_player(gui)
        cp_active = cp.is_playing or cp.is_paused

        # Prefer the cue that is actually playing/paused over the UI selection,
        # so the insertion always targets the live cue regardless of which cue
        # is shown in the dropdown.
        if cp_active and cp.cue is not None:
            cue = cp.cue
        else:
            cue = _ensure_active_cue()
        if cue is None:
            return

        if cp_active and cp.cue and cp.cue.id == cue.id:
            insert_pos = cp.index + 1
        else:
            insert_pos = len(cue.item_ids)
        cue.item_ids.insert(insert_pos, item.id)

        # Restart the ETA / crossfade-check timer so it recalculates with the
        # updated list immediately (instead of waiting for the next 200 ms tick
        # which might have already captured the old next_idx).
        if cp_active:
            try:
                cp._stop_eta_timer()
                cp._schedule_crossfade_check()
            except Exception:
                pass

        _refresh_cue_tabs(gui)
        if hasattr(gui, '_mark_dirty'):
            gui._mark_dirty()

    add_cue_action = menu.addAction("🎬 Add to Cue")
    add_cue_action.triggered.connect(_add_to_cue)

    play_next_action = menu.addAction("🎬 Play Next in Cue")
    play_next_action.triggered.connect(_play_next_in_cue)


def _show_item_context_menu(gui: 'LightingDesignerWindow', pos, item: VisualizerItem, button, page, from_all_media: bool = False):
    """Context menu for a visualizer item button."""
    menu = QMenu(button)
    menu.setStyleSheet(_get_menu_stylesheet())

    # Play
    play_action = menu.addAction("\u25b6 Play")
    play_action.triggered.connect(lambda: _play_item(gui, item))

    # Play Selected (only if there's a multi-selection)
    sel = getattr(gui, '_viz_selected_item_ids', set())
    if sel:
        play_sel_action = menu.addAction("\u25b6 Play Selected")
        play_sel_action.triggered.connect(lambda: _play_selected_items(gui))

    menu.addSeparator()

    # Edit
    edit_action = menu.addAction("\u270f\ufe0f Edit")
    edit_action.triggered.connect(lambda: _edit_item(gui, item))

    # Change Video File (only for video items)
    if item.source_type == "video":
        change_video_action = menu.addAction("\U0001f3ac Change Video File...")
        change_video_action.triggered.connect(lambda: _change_video_file(gui, item))

    # Rename
    rename_action = menu.addAction("\U0001f4dd Rename")
    rename_action.triggered.connect(lambda: _rename_item(gui, item))

    # Change color
    recolor_action = menu.addAction("\U0001f3a8 Change Color")
    recolor_action.triggered.connect(lambda: _recolor_item(gui, item))

    # Capture Thumbnail from live preview
    capture_thumb_action = menu.addAction("📸 Capture Thumbnail")
    capture_thumb_action.setToolTip("Capture the current preview frame as this button's thumbnail")
    is_playing = getattr(gui, '_viz_active_item_id', None) is not None
    engine = getattr(gui, '_viz_engine', None)
    has_frame = engine is not None and getattr(engine, '_last_frame', None) is not None
    capture_thumb_action.setEnabled(is_playing and has_frame)
    capture_thumb_action.triggered.connect(lambda: _capture_thumbnail_from_preview(gui, item))

    # Song timeline (preset choreography per song)
    try:
        try:
            from .song_timeline import open_timeline_editor as _open_tl, clear_timeline as _clear_tl, has_timeline as _has_tl
        except ImportError:
            from song_timeline import open_timeline_editor as _open_tl, clear_timeline as _clear_tl, has_timeline as _has_tl
        menu.addSeparator()
        _has = _has_tl(gui, item)
        edit_tl_action = menu.addAction("⏱️ Edit Timeline…" + (" ✓" if _has else ""))
        edit_tl_action.setToolTip("Choreograph stored presets along this song's timeline")
        def _open_tl_safe():
            try:
                _open_tl(gui, item)
            except Exception as _e:
                import traceback as _tb
                print(f"[VizTab] open_timeline_editor error: {_e}")
                _tb.print_exc()
                from PyQt6.QtWidgets import QMessageBox as _MB
                _MB.critical(gui._get_active_window() if hasattr(gui, '_get_active_window') else None,
                             "Timeline Error", f"Could not open timeline editor:\n{_e}")
        edit_tl_action.triggered.connect(_open_tl_safe)
        if _has:
            clear_tl_action = menu.addAction("🗑️ Clear Timeline")
            clear_tl_action.setToolTip("Remove the saved preset choreography for this song")
            def _do_clear():
                from PyQt6.QtWidgets import QMessageBox as _MB
                if _MB.question(gui._get_active_window(), "Clear Timeline",
                                f"Remove the saved preset timeline for '{item.name}'?",
                                _MB.StandardButton.Yes | _MB.StandardButton.No) == _MB.StandardButton.Yes:
                    _clear_tl(gui, item)
            clear_tl_action.triggered.connect(_do_clear)
    except Exception as _tl_exc:
        print(f"[VizTab] song_timeline menu wiring failed: {_tl_exc}")

    menu.addSeparator()

    # MIDI Learn
    try:
        try:
            from .gui import get_midi_manager
        except ImportError:
            from gui import get_midi_manager
        midi_mgr = get_midi_manager()
        if midi_mgr.is_available:
            learn_action = menu.addAction("🎹 MIDI Learn")
            learn_action.triggered.connect(lambda: _midi_learn_item(gui, item))
            # Clear MIDI
            if midi_mgr.get_mappings_for_preset(f"viz_{item.id}"):
                clear_midi = menu.addAction("🎹 Clear MIDI")
                clear_midi.triggered.connect(lambda: _clear_midi_item(gui, item))
    except Exception:
        pass

    menu.addSeparator()

    # ---- Cue actions ----
    menu.addSeparator()
    _add_cue_menu_items(gui, menu, item)

    # Set start/end time (trim) for audio/video items
    if item.source_type in ("audio", "video"):
        trim_action = menu.addAction("✂️ Set Start/End Time…")
        trim_action.triggered.connect(lambda: _show_trim_dialog(gui, item))

    # Move / Add to page
    pages = _get_pages(gui)
    if from_all_media:
        # From All Media: "Add to Tab" copies the item reference onto a page
        # without removing it from any existing page.
        if len(pages) >= 1:
            add_menu = menu.addMenu("📤 Add to Tab")
            for pg in pages:
                act = add_menu.addAction(pg.name)
                act.triggered.connect(lambda checked=False, dst=pg: _add_item_to_page_tab(gui, item, dst))
    else:
        if len(pages) > 1:
            move_menu = menu.addMenu("📁 Move to Page")
            for pg in pages:
                if pg.id != page.id:
                    act = move_menu.addAction(pg.name)
                    act.triggered.connect(lambda checked=False, src=page, dst=pg: _move_item(gui, item, src, dst))

    # Duplicate
    dup_action = menu.addAction("📋 Duplicate")
    dup_action.triggered.connect(lambda: _duplicate_item(gui, item, page if page else (pages[0] if pages else None)))

    menu.addSeparator()

    # Delete
    delete_action = menu.addAction("🗑️ Delete")
    _del_page = page if page else (pages[0] if pages else None)
    delete_action.triggered.connect(lambda: _delete_item(gui, item, _del_page))

    menu.exec(button.mapToGlobal(pos))


# ---------------------------------------------------------------------------
#  Item actions
# ---------------------------------------------------------------------------

def _edit_item(gui: 'LightingDesignerWindow', item: VisualizerItem):
    """Open the editor dialog for an existing item."""
    dlg = EffectEditorDialog(gui, item)
    if dlg.exec() == QDialog.DialogCode.Accepted:
        updated = dlg.get_item()
        # If the video path changed, re-validate and re-transcode
        video_changed = (updated.source_type == "video"
                         and updated.video_path != item.video_path
                         and updated.video_path)
        if video_changed:
            err = _validate_video_file(updated.video_path)
            if err:
                from PyQt6.QtWidgets import QMessageBox
                QMessageBox.warning(gui._get_active_window(), "Video Error",
                                    f"Cannot use this video file:\n{updated.video_path}\n\n{err}")
                dlg.deleteLater()
                return
            proxy = _transcode_video_with_progress(gui, updated.video_path)
            item.proxy_path = proxy or ""
        # Copy updated fields back
        item.name = updated.name
        item.color = updated.color
        item.source_type = updated.source_type
        item.video_path = updated.video_path
        item.loop = updated.loop
        item.effect_type = updated.effect_type
        item.effect_params = updated.effect_params
        # volume is preserved through EffectEditorDialog.get_item() but copy
        # it explicitly so nothing is lost if the dialog is extended later.
        item.volume = updated.volume
        _invalidate_thumbnail(gui, item.id)
        _sync_items_to_engine(gui)
        if hasattr(gui, '_mark_dirty'):
            gui._mark_dirty()
        refresh_visualizer_tab(gui)
    dlg.deleteLater()


def _rename_item(gui: 'LightingDesignerWindow', item: VisualizerItem):
    """Rename a visualizer item."""
    if hasattr(gui, '_show_input_dialog'):
        name, ok = gui._show_input_dialog("Rename", "New name:", item.name)
        if ok and name.strip():
            item.name = name.strip()
            _sync_items_to_engine(gui)
            if hasattr(gui, '_mark_dirty'):
                gui._mark_dirty()
            refresh_visualizer_tab(gui)


def _recolor_item(gui: 'LightingDesignerWindow', item: VisualizerItem):
    """Change the button color of a visualizer item."""
    color = QColorDialog.getColor(QColor(item.color), gui, "Button Color")
    if color.isValid():
        item.color = color.name()
        if hasattr(gui, '_mark_dirty'):
            gui._mark_dirty()
        refresh_visualizer_tab(gui)


def _move_item(gui: 'LightingDesignerWindow', item: VisualizerItem, src_page: VisualizerPage, dst_page: VisualizerPage):
    """Move an item from one page to another."""
    if item.id in src_page.item_ids:
        src_page.item_ids.remove(item.id)
    if item.id not in dst_page.item_ids:
        dst_page.item_ids.append(item.id)
    if hasattr(gui, '_mark_dirty'):
        gui._mark_dirty()
    refresh_visualizer_tab(gui)


def _add_item_to_page_tab(gui: 'LightingDesignerWindow', item: VisualizerItem, dst_page: VisualizerPage):
    """Add item to a page tab without removing it from any other page."""
    if item.id not in dst_page.item_ids:
        dst_page.item_ids.append(item.id)
    if hasattr(gui, '_mark_dirty'):
        gui._mark_dirty()
    refresh_visualizer_tab(gui)


def _show_trim_dialog(gui: 'LightingDesignerWindow', item: VisualizerItem):
    """Show a simple dialog to set trim start/end time on an audio/video item."""
    from PyQt6.QtWidgets import QDialog, QDialogButtonBox, QFormLayout, QDoubleSpinBox, QLabel
    dlg = QDialog(gui)
    dlg.setWindowTitle(f"Start / End Time — {item.name}")
    dlg.setStyleSheet("""
        QDialog { background-color: #1e1e1e; color: #ffffff; }
        QLabel { color: #cccccc; }
        QDoubleSpinBox {
            background-color: #2d2d2d; color: #ffffff; border: 1px solid #4d4d4d;
            border-radius: 4px; padding: 3px 6px; min-height: 24px;
        }
    """)
    form = QFormLayout(dlg)
    form.setContentsMargins(16, 16, 16, 8)
    form.setSpacing(10)

    hint = QLabel("Set 0 to use the file's natural start/end.")
    hint.setStyleSheet("color: #888888; font-size: 11px;")
    form.addRow(hint)

    start_spin = QDoubleSpinBox()
    start_spin.setRange(0.0, 36000.0)
    start_spin.setDecimals(2)
    start_spin.setSuffix("  s")
    start_spin.setSingleStep(1.0)
    start_spin.setValue(float(getattr(item, 'trim_start', 0.0) or 0.0))
    form.addRow("Start time:", start_spin)

    end_spin = QDoubleSpinBox()
    end_spin.setRange(0.0, 36000.0)
    end_spin.setDecimals(2)
    end_spin.setSuffix("  s")
    end_spin.setSingleStep(1.0)
    end_spin.setValue(float(getattr(item, 'trim_end', 0.0) or 0.0))
    form.addRow("End time (0 = natural end):", end_spin)

    btns = QDialogButtonBox(QDialogButtonBox.StandardButton.Ok | QDialogButtonBox.StandardButton.Cancel)
    btns.accepted.connect(dlg.accept)
    btns.rejected.connect(dlg.reject)
    form.addRow(btns)

    if dlg.exec() == QDialog.DialogCode.Accepted:
        item.trim_start = start_spin.value()
        item.trim_end = end_spin.value()
        _sync_items_to_engine(gui)
        if hasattr(gui, '_mark_dirty'):
            gui._mark_dirty()



    """Quick-change the video file for a video item."""
    start_dir = os.path.dirname(item.video_path) if item.video_path else ""
    path, _ = QFileDialog.getOpenFileName(
        gui, "Select Video File", start_dir,
        "Video Files (*.mp4 *.avi *.mov *.mkv *.wmv *.webm *.flv *.ts *.m4v "
        "*.mpg *.mpeg *.3gp *.ogv *.vob);;All Files (*)"
    )
    if path:
        err = _validate_video_file(path)
        if err:
            from PyQt6.QtWidgets import QMessageBox
            QMessageBox.warning(gui._get_active_window(), "Video Error",
                                f"Cannot use this video file:\n{path}\n\n{err}")
            return

        # Transcode to fast-decode proxy at import time
        proxy = _transcode_video_with_progress(gui, path)

        item.video_path = path
        item.proxy_path = proxy or ""
        _viz_log(f"[VizTab] Changed video for '{item.name}': {path} (proxy={item.proxy_path})")
        _invalidate_thumbnail(gui, item.id)
        _sync_items_to_engine(gui)
        if hasattr(gui, '_mark_dirty'):
            gui._mark_dirty()
        refresh_visualizer_tab(gui)


def _duplicate_item(gui: 'LightingDesignerWindow', item: VisualizerItem, page: VisualizerPage):
    """Duplicate a visualizer item on the same page."""
    new_item = VisualizerItem.from_dict(item.to_dict())
    new_item.id = str(uuid.uuid4())
    # Generate a unique copy name
    existing_names = _get_existing_item_names(gui)
    new_item.name = _make_unique_name(f"{item.name} (Copy)", existing_names)
    if not hasattr(gui.project, '_visualizer_items'):
        gui.project._visualizer_items = []
    gui.project._visualizer_items.append(new_item)
    page.item_ids.append(new_item.id)
    _sync_items_to_engine(gui)
    if hasattr(gui, '_mark_dirty'):
        gui._mark_dirty()
    refresh_visualizer_tab(gui)


def _delete_item(gui: 'LightingDesignerWindow', item: VisualizerItem, page: VisualizerPage):
    """Delete a visualizer item."""
    # Remove from page
    if item.id in page.item_ids:
        page.item_ids.remove(item.id)
    # Remove from items list
    items_list = getattr(gui.project, '_visualizer_items', [])
    gui.project._visualizer_items = [it for it in items_list if it.id != item.id]
    # Stop if currently playing
    if getattr(gui, '_viz_active_item_id', None) == item.id:
        _stop_visualizer(gui)
    _sync_items_to_engine(gui)
    if hasattr(gui, '_mark_dirty'):
        gui._mark_dirty()
    refresh_visualizer_tab(gui)


# ---------------------------------------------------------------------------
#  MIDI support
# ---------------------------------------------------------------------------

def _midi_learn_item(gui: 'LightingDesignerWindow', item: VisualizerItem):
    """Start MIDI learn for a visualizer item."""
    try:
        try:
            from .gui import get_midi_manager
        except ImportError:
            from gui import get_midi_manager
        midi_mgr = get_midi_manager()
        if not midi_mgr.is_available:
            return

        # Simple modal MIDI learn dialog
        dlg = QDialog(gui._get_active_window())
        dlg.setWindowTitle("MIDI Learn")
        dlg.setFixedSize(300, 120)
        dlg.setStyleSheet("QDialog { background-color: #1e1e1e; color: #ffffff; }")
        layout = QVBoxLayout(dlg)
        label = QLabel(f"Press a MIDI key/CC to assign to:\n{item.name}")
        label.setAlignment(Qt.AlignmentFlag.AlignCenter)
        label.setStyleSheet("color: #cccccc; font-size: 14px;")
        layout.addWidget(label)
        cancel_btn = QPushButton("Cancel")
        cancel_btn.setStyleSheet("background-color: #3d3d3d; color: #ffffff;")
        cancel_btn.clicked.connect(dlg.reject)
        layout.addWidget(cancel_btn)

        midi_mgr._last_received_key = None
        midi_mgr.set_learn_mode(True)
        _check_timer = QTimer(dlg)
        _captured_key = [None]

        def check_midi():
            key = getattr(midi_mgr, '_last_received_key', None)
            if key:
                _captured_key[0] = key
                midi_mgr._last_received_key = None
                midi_mgr.set_learn_mode(False)
                _check_timer.stop()
                midi_mgr.add_mapping(key, f"viz_{item.id}", item.color)
                dlg.accept()

        _check_timer.timeout.connect(check_midi)
        _check_timer.start(50)

        result = dlg.exec()
        _check_timer.stop()
        midi_mgr._last_received_key = None
        midi_mgr.set_learn_mode(False)

        if result == QDialog.DialogCode.Accepted and _captured_key[0]:
            # Register the callback immediately so it works without a restart
            viz_preset_id = f"viz_{item.id}"
            midi_mgr.register_preset_callback(
                viz_preset_id,
                lambda it=item: _play_item(gui, it)
            )
            midi_mgr.set_preset_color(viz_preset_id, item.color or "#4488cc")
            if hasattr(gui, '_mark_dirty'):
                gui._mark_dirty()
            refresh_visualizer_tab(gui)
    except Exception:
        pass


def _clear_midi_item(gui: 'LightingDesignerWindow', item: VisualizerItem):
    """Clear MIDI mapping for a visualizer item."""
    try:
        try:
            from .gui import get_midi_manager
        except ImportError:
            from gui import get_midi_manager
        midi_mgr = get_midi_manager()
        midi_mgr.remove_mappings_for_preset(f"viz_{item.id}")
        if hasattr(gui, '_mark_dirty'):
            gui._mark_dirty()
        refresh_visualizer_tab(gui)
    except Exception:
        pass


# ---------------------------------------------------------------------------
#  Refresh
# ---------------------------------------------------------------------------

# ---------------------------------------------------------------------------
#  OFF button context menu & MIDI
# ---------------------------------------------------------------------------

def _show_off_context_menu(gui: 'LightingDesignerWindow', pos, button):
    """Context menu for the OFF button — supports MIDI learn/clear."""
    menu = QMenu(button)
    menu.setStyleSheet(_get_menu_stylesheet())

    stop_action = menu.addAction("⏹ Stop Visualizer")
    stop_action.triggered.connect(lambda: _stop_visualizer(gui))

    menu.addSeparator()

    try:
        try:
            from .gui import get_midi_manager
        except ImportError:
            from gui import get_midi_manager
        midi_mgr = get_midi_manager()
        if midi_mgr.is_available:
            learn_action = menu.addAction("🎹 MIDI Learn")
            learn_action.triggered.connect(lambda: _midi_learn_off(gui))
            if midi_mgr.get_mappings_for_preset("viz_off"):
                clear_midi = menu.addAction("🎹 Clear MIDI")
                clear_midi.triggered.connect(lambda: _clear_midi_off(gui))
    except Exception:
        pass

    menu.exec(button.mapToGlobal(pos))


def _midi_learn_off(gui: 'LightingDesignerWindow'):
    """Start MIDI learn for the visualizer OFF button."""
    try:
        try:
            from .gui import get_midi_manager
        except ImportError:
            from gui import get_midi_manager
        midi_mgr = get_midi_manager()
        if not midi_mgr.is_available:
            return

        dlg = QDialog(gui._get_active_window())
        dlg.setWindowTitle("MIDI Learn")
        dlg.setFixedSize(300, 120)
        dlg.setStyleSheet("QDialog { background-color: #1e1e1e; color: #ffffff; }")
        layout = QVBoxLayout(dlg)
        label = QLabel("Press a MIDI key/CC to assign to:\n⏹ OFF")
        label.setAlignment(Qt.AlignmentFlag.AlignCenter)
        label.setStyleSheet("color: #cccccc; font-size: 14px;")
        layout.addWidget(label)
        cancel_btn = QPushButton("Cancel")
        cancel_btn.setStyleSheet("background-color: #3d3d3d; color: #ffffff;")
        cancel_btn.clicked.connect(dlg.reject)
        layout.addWidget(cancel_btn)

        midi_mgr._last_received_key = None
        midi_mgr.set_learn_mode(True)
        _check_timer = QTimer(dlg)
        _captured_key = [None]

        def check_midi():
            key = getattr(midi_mgr, '_last_received_key', None)
            if key:
                _captured_key[0] = key
                midi_mgr._last_received_key = None
                midi_mgr.set_learn_mode(False)
                _check_timer.stop()
                midi_mgr.add_mapping(key, "viz_off", "#cc3333")
                dlg.accept()

        _check_timer.timeout.connect(check_midi)
        _check_timer.start(50)

        result = dlg.exec()
        _check_timer.stop()
        midi_mgr._last_received_key = None
        midi_mgr.set_learn_mode(False)

        if result == QDialog.DialogCode.Accepted and _captured_key[0]:
            midi_mgr.register_preset_callback(
                "viz_off",
                lambda: _stop_visualizer(gui)
            )
            midi_mgr.set_preset_color("viz_off", "#cc3333")
            if hasattr(gui, '_mark_dirty'):
                gui._mark_dirty()
            refresh_visualizer_tab(gui)
    except Exception:
        pass


def _clear_midi_off(gui: 'LightingDesignerWindow'):
    """Clear MIDI mapping for the visualizer OFF button."""
    try:
        try:
            from .gui import get_midi_manager
        except ImportError:
            from gui import get_midi_manager
        midi_mgr = get_midi_manager()
        midi_mgr.remove_mappings_for_preset("viz_off")
        if hasattr(gui, '_mark_dirty'):
            gui._mark_dirty()
        refresh_visualizer_tab(gui)
    except Exception:
        pass


# ---------------------------------------------------------------------------
#  Transport button context menu & MIDI
# ---------------------------------------------------------------------------

def _show_transport_context_menu(gui: 'LightingDesignerWindow', pos, button, preset_id: str, label: str, callback):
    """Context menu for a transport button (prev/play-pause/next) — supports MIDI learn/clear."""
    menu = QMenu(button)
    menu.setStyleSheet(_get_menu_stylesheet())

    try:
        try:
            from .gui import get_midi_manager
        except ImportError:
            from gui import get_midi_manager
        midi_mgr = get_midi_manager()
        if midi_mgr.is_available:
            learn_action = menu.addAction("🎹 MIDI Learn")
            learn_action.triggered.connect(lambda: _midi_learn_transport(gui, preset_id, label, callback))
            if midi_mgr.get_mappings_for_preset(preset_id):
                clear_midi = menu.addAction("🎹 Clear MIDI")
                clear_midi.triggered.connect(lambda: _clear_midi_transport(gui, preset_id))
    except Exception:
        pass

    menu.exec(button.mapToGlobal(pos))


def _midi_learn_transport(gui: 'LightingDesignerWindow', preset_id: str, label: str, callback):
    """Start MIDI learn for a visualizer transport button."""
    try:
        try:
            from .gui import get_midi_manager
        except ImportError:
            from gui import get_midi_manager
        midi_mgr = get_midi_manager()
        if not midi_mgr.is_available:
            return

        dlg = QDialog(gui._get_active_window())
        dlg.setWindowTitle("MIDI Learn")
        dlg.setFixedSize(300, 120)
        dlg.setStyleSheet("QDialog { background-color: #1e1e1e; color: #ffffff; }")
        layout = QVBoxLayout(dlg)
        lbl = QLabel(f"Press a MIDI key/CC to assign to:\n{label}")
        lbl.setAlignment(Qt.AlignmentFlag.AlignCenter)
        lbl.setStyleSheet("color: #cccccc; font-size: 14px;")
        layout.addWidget(lbl)
        cancel_btn = QPushButton("Cancel")
        cancel_btn.setStyleSheet("background-color: #3d3d3d; color: #ffffff;")
        cancel_btn.clicked.connect(dlg.reject)
        layout.addWidget(cancel_btn)

        midi_mgr._last_received_key = None
        midi_mgr.set_learn_mode(True)
        _check_timer = QTimer(dlg)
        _captured_key = [None]

        def check_midi():
            key = getattr(midi_mgr, '_last_received_key', None)
            if key:
                _captured_key[0] = key
                midi_mgr._last_received_key = None
                midi_mgr.set_learn_mode(False)
                _check_timer.stop()
                midi_mgr.add_mapping(key, preset_id, "#4488cc")
                dlg.accept()

        _check_timer.timeout.connect(check_midi)
        _check_timer.start(50)

        result = dlg.exec()
        _check_timer.stop()
        midi_mgr._last_received_key = None
        midi_mgr.set_learn_mode(False)

        if result == QDialog.DialogCode.Accepted and _captured_key[0]:
            midi_mgr.register_preset_callback(preset_id, callback)
            midi_mgr.set_preset_color(preset_id, "#4488cc")
            if hasattr(gui, '_mark_dirty'):
                gui._mark_dirty()
    except Exception:
        pass


def _clear_midi_transport(gui: 'LightingDesignerWindow', preset_id: str):
    """Clear MIDI mapping for a visualizer transport button."""
    try:
        try:
            from .gui import get_midi_manager
        except ImportError:
            from gui import get_midi_manager
        midi_mgr = get_midi_manager()
        midi_mgr.remove_mappings_for_preset(preset_id)
        if hasattr(gui, '_mark_dirty'):
            gui._mark_dirty()
    except Exception:
        pass


# ---------------------------------------------------------------------------
#  Refresh
# ---------------------------------------------------------------------------

def refresh_visualizer_tab(gui: 'LightingDesignerWindow'):
    """Refresh the visualizer tab button grid (both main and detached).

    Preserves both the active tab index *and* the vertical scroll position
    within each page tab so clicking a preset doesn't snap the view back
    to the top.
    """
    def _save_scroll_positions(page_tabs: QTabWidget) -> dict:
        """Return {tab_index: vertical_scroll_value} for every tab."""
        positions: dict = {}
        for i in range(page_tabs.count()):
            w = page_tabs.widget(i)
            if w is None:
                continue
            scroll = w.findChild(QScrollArea)
            if scroll is not None:
                positions[i] = scroll.verticalScrollBar().value()
        return positions

    def _restore_scroll_positions(page_tabs: QTabWidget, positions: dict):
        """Restore scroll positions after the tabs have been rebuilt."""
        for idx, val in positions.items():
            if 0 <= idx < page_tabs.count():
                w = page_tabs.widget(idx)
                if w is None:
                    continue
                scroll = w.findChild(QScrollArea)
                if scroll is not None:
                    scroll.verticalScrollBar().setValue(val)

    if hasattr(gui, '_viz_page_tabs') and gui._viz_page_tabs:
        current_idx = gui._viz_page_tabs.currentIndex()
        scroll_pos = _save_scroll_positions(gui._viz_page_tabs)
        _populate_page_tabs(gui, gui._viz_page_tabs, is_main=True)
        if 0 <= current_idx < gui._viz_page_tabs.count():
            gui._viz_page_tabs.setCurrentIndex(current_idx)
        # Restore scroll after Qt has finished laying out the new widgets
        if scroll_pos:
            _positions = scroll_pos
            _tabs = gui._viz_page_tabs
            QTimer.singleShot(0, lambda: _restore_scroll_positions(_tabs, _positions))

    if hasattr(gui, '_viz_detached_page_tabs') and gui._viz_detached_page_tabs:
        current_idx = gui._viz_detached_page_tabs.currentIndex()
        scroll_pos = _save_scroll_positions(gui._viz_detached_page_tabs)
        _populate_page_tabs(gui, gui._viz_detached_page_tabs, is_main=False)
        if 0 <= current_idx < gui._viz_detached_page_tabs.count():
            gui._viz_detached_page_tabs.setCurrentIndex(current_idx)
        if scroll_pos:
            _positions = scroll_pos
            _tabs = gui._viz_detached_page_tabs
            QTimer.singleShot(0, lambda: _restore_scroll_positions(_tabs, _positions))


# ---------------------------------------------------------------------------
#  Serialization helpers (called from project save/load)
# ---------------------------------------------------------------------------

def get_visualizer_data(gui: 'LightingDesignerWindow') -> dict:
    """Get serializable data for saving in the .lighting project file."""
    items = getattr(gui.project, '_visualizer_items', [])
    pages = getattr(gui.project, '_visualizer_pages', [])
    return {
        'items': [it.to_dict() if isinstance(it, VisualizerItem) else it for it in items],
        'pages': [pg.to_dict() if isinstance(pg, VisualizerPage) else pg for pg in pages],
    }


def _resolve_video_paths(gui: 'LightingDesignerWindow', items: list):
    """Resolve video paths relative to the project file directory.

    When a project is opened from a bundle folder the video_path may be
    a relative path like 'media/video.mp4'.  This helper resolves each
    item's video_path against the project directory so playback works
    regardless of where the bundle was copied.
    """
    project_dir = ''
    proj_path = getattr(gui, 'project_path', '')
    if proj_path:
        project_dir = os.path.dirname(os.path.abspath(proj_path))

    for item in items:
        if item.source_type != 'video' or not item.video_path:
            continue
        # Already absolute and exists — nothing to do
        if os.path.isabs(item.video_path) and os.path.isfile(item.video_path):
            continue
        # Try resolving relative to the project file location
        if project_dir:
            candidate = os.path.normpath(os.path.join(project_dir, item.video_path))
            if os.path.isfile(candidate):
                item.video_path = candidate
                continue
            # Also try just the filename in a media/ subfolder
            basename = os.path.basename(item.video_path)
            candidate2 = os.path.normpath(os.path.join(project_dir, 'media', basename))
            if os.path.isfile(candidate2):
                item.video_path = candidate2
                continue


def load_visualizer_data(gui: 'LightingDesignerWindow', data: dict):
    """Load visualizer data from a .lighting project file dict."""
    items = []
    for it_data in data.get('items', []):
        items.append(VisualizerItem.from_dict(it_data))

    # Resolve relative / broken video paths against the project directory
    _resolve_video_paths(gui, items)

    gui.project._visualizer_items = items

    pages = []
    for pg_data in data.get('pages', []):
        pages.append(VisualizerPage.from_dict(pg_data))
    if not pages:
        pages = [VisualizerPage(name="Page 1")]
    gui.project._visualizer_pages = pages

    _sync_items_to_engine(gui)


def shutdown_visualizer(gui: 'LightingDesignerWindow'):
    """Clean up visualizer resources."""
    if hasattr(gui, '_viz_engine') and gui._viz_engine:
        gui._viz_engine.shutdown()


# ---------------------------------------------------------------------------
#  Style helper
# ---------------------------------------------------------------------------

def _get_menu_stylesheet() -> str:
    return """
        QMenu {
            background-color: #2d2d2d; color: #ffffff; border: 1px solid #4d4d4d;
            padding: 4px; font-size: 13px;
        }
        QMenu::item { padding: 8px 24px 8px 16px; border-radius: 4px; }
        QMenu::item:selected { background-color: #c97a50; color: #ffffff; }
        QMenu::separator { height: 1px; background: #4d4d4d; margin: 4px 8px; }
    """


# ---------------------------------------------------------------------------
#  Song Cue tab
# ---------------------------------------------------------------------------

def _create_cue_tab(gui: 'LightingDesignerWindow') -> QWidget:
    """Build and return the Song Cue tab widget."""
    try:
        from .cue_manager import SongCue, ensure_cue_player, get_cue_data
    except ImportError:
        from cue_manager import SongCue, ensure_cue_player, get_cue_data

    cue_player = ensure_cue_player(gui)

    widget = QWidget()
    widget.setStyleSheet("background-color: #1e1e1e; color: #ffffff;")
    outer = QVBoxLayout(widget)
    outer.setContentsMargins(8, 8, 8, 8)
    outer.setSpacing(6)

    # ── Header row: cue selector + management buttons ──
    header_row = QHBoxLayout()
    header_row.setSpacing(6)

    cue_combo = QComboBox()
    cue_combo.setMinimumWidth(180)
    cue_combo.setStyleSheet("""
        QComboBox { background-color: #2d2d2d; color: #fff; border: 1px solid #555;
                    border-radius: 4px; padding: 4px 8px; font-size: 13px; }
        QComboBox::drop-down { border: none; }
        QComboBox QAbstractItemView { background: #2d2d2d; color: #fff; selection-background-color: #c97a50; }
    """)
    header_row.addWidget(cue_combo, 1)

    btn_style = ("QPushButton { background:#2d2d2d; color:#ccc; border:1px solid #555;"
                 " border-radius:4px; padding:4px 10px; font-size:12px; }"
                 "QPushButton:hover { background:#3d3d3d; }"
                 "QPushButton:pressed { background:#555; }")

    new_cue_btn = QPushButton("＋ New")
    new_cue_btn.setStyleSheet(btn_style)
    rename_cue_btn = QPushButton("✏ Rename")
    rename_cue_btn.setStyleSheet(btn_style)
    delete_cue_btn = QPushButton("🗑")
    delete_cue_btn.setToolTip("Delete cue")
    delete_cue_btn.setStyleSheet(btn_style)
    header_row.addWidget(new_cue_btn)
    header_row.addWidget(rename_cue_btn)
    header_row.addWidget(delete_cue_btn)
    outer.addLayout(header_row)

    # ── Overlap setting ──
    overlap_row = QHBoxLayout()
    overlap_row.setSpacing(6)
    overlap_label = QLabel("Crossfade:")
    overlap_label.setStyleSheet("color:#aaa; font-size:12px;")
    overlap_spin = QSpinBox()
    overlap_spin.setRange(0, 30000)
    overlap_spin.setSingleStep(100)
    overlap_spin.setSuffix(" ms")
    overlap_spin.setValue(2000)
    overlap_spin.setStyleSheet("""
        QSpinBox { background:#2d2d2d; color:#fff; border:1px solid #555;
                   border-radius:4px; padding:3px 6px; font-size:12px; }
    """)
    overlap_row.addWidget(overlap_label)
    overlap_row.addWidget(overlap_spin)
    overlap_row.addStretch()
    outer.addLayout(overlap_row)

    # ── Cue slot list ──
    from PyQt6.QtWidgets import QListWidget, QListWidgetItem, QAbstractItemView
    cue_list = QListWidget()
    cue_list.setDragDropMode(QAbstractItemView.DragDropMode.InternalMove)
    cue_list.setSelectionMode(QAbstractItemView.SelectionMode.SingleSelection)
    cue_list.setStyleSheet("""
        QListWidget { background:#252525; color:#ddd; border:1px solid #444;
                      border-radius:4px; font-size:13px; }
        QListWidget::item { padding:6px 10px; border-bottom:1px solid #333; }
        QListWidget::item:selected { background:#c97a50; color:#fff; }
        QListWidget::item:hover { background:#3d3d3d; }
    """)
    cue_list.setMinimumHeight(120)
    outer.addWidget(cue_list, 1)

    # ── Cue slot controls ──
    slot_ctrl_row = QHBoxLayout()
    slot_ctrl_row.setSpacing(4)
    remove_slot_btn = QPushButton("− Remove")
    remove_slot_btn.setStyleSheet(btn_style)
    move_up_btn = QPushButton("▲")
    move_up_btn.setStyleSheet(btn_style)
    move_down_btn = QPushButton("▼")
    move_down_btn.setStyleSheet(btn_style)
    slot_ctrl_row.addWidget(remove_slot_btn)
    slot_ctrl_row.addWidget(move_up_btn)
    slot_ctrl_row.addWidget(move_down_btn)
    slot_ctrl_row.addStretch()
    outer.addLayout(slot_ctrl_row)

    # ── Transport ──
    transport_row = QHBoxLayout()
    transport_row.setSpacing(6)

    play_btn = QPushButton("▶ Play")
    play_btn.setStyleSheet("""QPushButton { background:#2e7d2e; color:#fff; border:none;
        border-radius:6px; padding:8px 18px; font-size:14px; font-weight:bold; }
        QPushButton:hover { background:#3a9e3a; } QPushButton:pressed { background:#1f5f1f; }""")
    pause_btn = QPushButton("⏸")
    pause_btn.setStyleSheet(btn_style)
    stop_btn_cue = QPushButton("⏹")
    stop_btn_cue.setStyleSheet(btn_style)
    prev_btn = QPushButton("⏮")
    prev_btn.setStyleSheet(btn_style)
    next_btn = QPushButton("⏭")
    next_btn.setStyleSheet(btn_style)

    transport_row.addWidget(prev_btn)
    transport_row.addWidget(play_btn, 1)
    transport_row.addWidget(pause_btn)
    transport_row.addWidget(stop_btn_cue)
    transport_row.addWidget(next_btn)
    outer.addLayout(transport_row)

    # ── Now-playing label ──
    now_label = QLabel("—")
    now_label.setAlignment(Qt.AlignmentFlag.AlignCenter)
    now_label.setStyleSheet("color:#c97a50; font-size:12px; padding:2px;")
    outer.addWidget(now_label)

    # ---- Helpers ----

    def _get_cues() -> list:
        return getattr(getattr(gui, 'project', None), '_song_cues', [])

    def _active_cue() -> SongCue | None:
        cues = _get_cues()
        aid = cue_combo.currentData()
        return next((c for c in cues if c.id == aid), cues[0] if cues else None)

    def _refresh_combo():
        cue_combo.blockSignals(True)
        cue_combo.clear()
        for c in _get_cues():
            cue_combo.addItem(c.name, c.id)
        # Restore selection
        aid = getattr(gui, '_active_cue_id', None)
        idx = cue_combo.findData(aid) if aid else -1
        if idx >= 0:
            cue_combo.setCurrentIndex(idx)
        elif cue_combo.count():
            cue_combo.setCurrentIndex(0)
        cue_combo.blockSignals(False)
        _refresh_list()

    def _refresh_list():
        cue = _active_cue()
        cue_list.blockSignals(True)
        cue_list.clear()
        if cue is None:
            cue_list.blockSignals(False)
            overlap_spin.setValue(2000)
            return
        overlap_spin.setValue(cue.overlap_ms)
        items_dict = _get_items_dict(gui)
        for idx, iid in enumerate(cue.item_ids):
            it = items_dict.get(iid)
            name = it.name if it else f"(missing: {iid[:8]})"
            duration_str = ""
            if it and it.source_type == "video":
                engine = getattr(gui, '_viz_engine', None)
                # Duration not available without loading; skip for now
            lw_item = QListWidgetItem(f"{idx+1}.  {name}{duration_str}")
            lw_item.setData(Qt.ItemDataRole.UserRole, iid)
            if it is None:
                from PyQt6.QtGui import QColor as _QC
                lw_item.setForeground(_QC("#888"))
            cue_list.addItem(lw_item)
        cue_list.blockSignals(False)
        _update_transport_state()

    def _update_transport_state():
        is_active = cue_player.is_playing
        is_paused = cue_player.is_paused
        play_btn.setText("▶ Play" if not is_active else "▶ Restart")
        pause_btn.setEnabled(is_active or is_paused)
        stop_btn_cue.setEnabled(is_active or is_paused)
        prev_btn.setEnabled(is_active)
        next_btn.setEnabled(is_active)
        idx = cue_player.index
        if is_active and 0 <= idx:
            cue = cue_player.cue
            items_dict = _get_items_dict(gui)
            if cue and idx < len(cue.item_ids):
                it = items_dict.get(cue.item_ids[idx])
                now_label.setText(f"▶  {it.name if it else '?'}  (slot {idx+1}/{len(cue.item_ids)})")
                # Highlight row
                cue_list.blockSignals(True)
                cue_list.setCurrentRow(idx)
                cue_list.blockSignals(False)
            return
        now_label.setText("—")

    def _mark_dirty():
        if hasattr(gui, '_mark_dirty'):
            gui._mark_dirty()

    # ---- New cue ----
    def _new_cue():
        name, ok = QInputDialog.getText(widget, "New Cue", "Cue name:")
        if not ok or not name.strip():
            return
        cues = _get_cues()
        cue = SongCue(name=name.strip())
        if not hasattr(gui.project, '_song_cues'):
            gui.project._song_cues = []
        gui.project._song_cues.append(cue)
        gui._active_cue_id = cue.id
        _refresh_combo()
        _mark_dirty()

    # ---- Rename ----
    def _rename_cue():
        cue = _active_cue()
        if cue is None:
            return
        name, ok = QInputDialog.getText(widget, "Rename Cue", "New name:", text=cue.name)
        if ok and name.strip():
            cue.name = name.strip()
            _refresh_combo()
            _mark_dirty()

    # ---- Delete cue ----
    def _delete_cue():
        from PyQt6.QtWidgets import QMessageBox
        cue = _active_cue()
        if cue is None:
            return
        if QMessageBox.question(widget, "Delete Cue",
                                f"Delete cue '{cue.name}'?",
                                QMessageBox.StandardButton.Yes | QMessageBox.StandardButton.No
                                ) != QMessageBox.StandardButton.Yes:
            return
        gui.project._song_cues = [c for c in _get_cues() if c.id != cue.id]
        cues = _get_cues()
        gui._active_cue_id = cues[0].id if cues else ""
        _refresh_combo()
        _mark_dirty()

    # ---- Overlap changed ----
    def _overlap_changed(val: int):
        cue = _active_cue()
        if cue:
            cue.overlap_ms = val
            _mark_dirty()

    # ---- Cue combo changed ----
    def _combo_changed():
        cue = _active_cue()
        if cue:
            gui._active_cue_id = cue.id
        _refresh_list()

    # ---- Remove slot ----
    def _remove_slot():
        cue = _active_cue()
        if cue is None:
            return
        row = cue_list.currentRow()
        if row < 0 or row >= len(cue.item_ids):
            return
        del cue.item_ids[row]
        _refresh_list()
        _mark_dirty()

    # ---- Move up / down ----
    def _move_slot(direction: int):
        cue = _active_cue()
        if cue is None:
            return
        row = cue_list.currentRow()
        new_row = row + direction
        if new_row < 0 or new_row >= len(cue.item_ids):
            return
        cue.item_ids[row], cue.item_ids[new_row] = cue.item_ids[new_row], cue.item_ids[row]
        _refresh_list()
        cue_list.setCurrentRow(new_row)
        _mark_dirty()

    # ---- Drag-drop reorder ----
    def _on_list_drop():
        cue = _active_cue()
        if cue is None:
            return
        new_order = []
        for i in range(cue_list.count()):
            iid = cue_list.item(i).data(Qt.ItemDataRole.UserRole)
            if iid:
                new_order.append(iid)
        cue.item_ids = new_order
        _refresh_list()  # renumber the displayed rows after reorder
        _mark_dirty()

    # ---- Transport ----
    def _play():
        cue = _active_cue()
        if cue is None:
            return
        cue_player.play(cue)

    def _pause():
        if cue_player.is_paused:
            cue_player.resume()
            pause_btn.setText("⏸")
        else:
            cue_player.pause()
            pause_btn.setText("▶ Resume")

    def _stop():
        cue_player.stop()
        pause_btn.setText("⏸")
        _update_transport_state()

    def _next():
        cue_player.skip_next()

    def _prev():
        cue_player.skip_prev()

    # ---- Double-click to jump to cue slot ----
    def _on_item_double_clicked(lw_item):
        row = cue_list.row(lw_item)
        cue_player.play_index(row)

    # ---- Right-click context menu ----
    def _cue_list_context_menu(pos):
        lw_item = cue_list.itemAt(pos)
        if lw_item is None:
            return
        iid = lw_item.data(Qt.ItemDataRole.UserRole)
        if not iid:
            return
        items_dict = _get_items_dict(gui)
        viz_item = items_dict.get(iid)
        if viz_item is None or viz_item.source_type not in ("audio", "video"):
            return
        try:
            try:
                from .song_timeline import open_timeline_editor as _open_tl, has_timeline as _has_tl
            except ImportError:
                from song_timeline import open_timeline_editor as _open_tl, has_timeline as _has_tl
        except Exception:
            return
        from PyQt6.QtWidgets import QMenu
        menu = QMenu(cue_list)
        menu.setStyleSheet("""
            QMenu { background: #2b2b2b; color: #e0e0e0; border: 1px solid #555; }
            QMenu::item:selected { background: #4a6a9f; }
        """)
        _has = _has_tl(gui, viz_item)
        act = menu.addAction("⏱️ Edit Timeline…" + (" ✓" if _has else ""))
        def _do_open(_checked=False, _it=viz_item):
            try:
                _open_tl(gui, _it)
            except Exception as _e:
                import traceback as _tb; _tb.print_exc()
                from PyQt6.QtWidgets import QMessageBox as _MB
                _MB.critical(None, "Timeline Error", f"Could not open timeline editor:\n{_e}")
        act.triggered.connect(_do_open)
        menu.exec(cue_list.viewport().mapToGlobal(pos))

    # ---- Wire up ----
    new_cue_btn.clicked.connect(_new_cue)
    rename_cue_btn.clicked.connect(_rename_cue)
    delete_cue_btn.clicked.connect(_delete_cue)
    overlap_spin.valueChanged.connect(_overlap_changed)
    cue_combo.currentIndexChanged.connect(_combo_changed)
    remove_slot_btn.clicked.connect(_remove_slot)
    move_up_btn.clicked.connect(lambda: _move_slot(-1))
    move_down_btn.clicked.connect(lambda: _move_slot(1))
    play_btn.clicked.connect(_play)
    pause_btn.clicked.connect(_pause)
    stop_btn_cue.clicked.connect(_stop)
    prev_btn.clicked.connect(_prev)
    next_btn.clicked.connect(_next)
    cue_list.model().rowsMoved.connect(lambda *_: _on_list_drop())
    cue_list.itemDoubleClicked.connect(_on_item_double_clicked)
    cue_list.setContextMenuPolicy(Qt.ContextMenuPolicy.CustomContextMenu)
    cue_list.customContextMenuRequested.connect(_cue_list_context_menu)

    # ---- CuePlayer signals ----
    cue_player.state_changed.connect(_update_transport_state)
    cue_player.position_changed.connect(lambda _idx: _update_transport_state())

    # ---- Store refresh callback so external code can trigger it ----
    if not hasattr(gui, '_cue_tab_refresh_callbacks'):
        gui._cue_tab_refresh_callbacks = []
    gui._cue_tab_refresh_callbacks.append(_refresh_combo)

    # Initial populate
    _refresh_combo()
    return widget


def _refresh_cue_tabs(gui: 'LightingDesignerWindow'):
    """Trigger a refresh of all open cue tab widgets (e.g. after adding an item)."""
    for cb in getattr(gui, '_cue_tab_refresh_callbacks', []):
        try:
            cb()
        except Exception:
            pass
