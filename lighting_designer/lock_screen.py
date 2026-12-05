"""Lock screen for the Lighting Designer.

A modern, touch-friendly PIN lock that overlays every monitor while the
application keeps running normally underneath. Playback, DMX/Art-Net,
visualizer rendering, OSC and MIDI listeners all continue while locked —
the lock only blocks UI input.

On Windows a low-level keyboard hook is installed while locked to swallow
``Win``, ``Alt+Tab``, ``Alt+Esc``, ``Ctrl+Esc`` and ``Alt+F4`` so other
applications cannot be reached. ``Ctrl+Alt+Del`` is a Windows-protected
Secure Attention Sequence and cannot be intercepted by user-mode code.

PIN storage uses SHA-256 over a per-PIN random salt. To recover from a
forgotten PIN, edit ``~/.lighting_designer_settings.json`` and clear
``lock_pin_hash`` / ``lock_pin_salt``.
"""

from __future__ import annotations

import hashlib
import logging
import os
import secrets
import sys
import time
from typing import Callable, List, Optional, Tuple

from PyQt6.QtCore import (
    QEasingCurve,
    QPoint,
    QPropertyAnimation,
    QObject,
    QTimer,
    Qt,
    pyqtSignal,
)
from PyQt6.QtGui import (
    QCursor,
    QGuiApplication,
    QKeyEvent,
    QMouseEvent,
    QPixmap,
)
from PyQt6.QtWidgets import (
    QCheckBox,
    QDialog,
    QDialogButtonBox,
    QFileDialog,
    QFormLayout,
    QGridLayout,
    QHBoxLayout,
    QLabel,
    QLineEdit,
    QMessageBox,
    QPushButton,
    QVBoxLayout,
    QWidget,
)

logger = logging.getLogger(__name__)


# ---------------------------------------------------------------------------
# PIN hashing helpers
# ---------------------------------------------------------------------------

def make_pin_hash(pin: str) -> Tuple[str, str]:
    """Return ``(hex_hash, hex_salt)`` for a PIN."""
    salt = secrets.token_hex(16)
    h = hashlib.sha256((salt + pin).encode("utf-8")).hexdigest()
    return h, salt


def verify_pin(pin: str, stored_hash: str, salt: str) -> bool:
    """Constant-time PIN verification."""
    if not pin or not stored_hash or not salt:
        return False
    h = hashlib.sha256((salt + pin).encode("utf-8")).hexdigest()
    return secrets.compare_digest(h, stored_hash)


# ---------------------------------------------------------------------------
# Windows keyboard hook
# ---------------------------------------------------------------------------

class _WinKeyHook:
    """Low-level keyboard hook that swallows window-switching keys.

    Catches Win, Alt+Tab, Alt+Esc, Alt+F4, Ctrl+Esc while installed.
    Cannot block Ctrl+Alt+Del (Windows Secure Attention Sequence).
    No-op on non-Windows platforms.
    """

    def __init__(self) -> None:
        self._hook = None
        self._proc = None  # keep callable alive for ctypes
        self._user32 = None

    def install(self) -> bool:
        if sys.platform != "win32":
            return False
        if self._hook is not None:
            return True
        try:
            import ctypes
            from ctypes import wintypes

            WH_KEYBOARD_LL = 13
            VK_LWIN = 0x5B
            VK_RWIN = 0x5C
            VK_TAB = 0x09
            VK_ESCAPE = 0x1B
            VK_F4 = 0x73
            VK_CONTROL = 0x11
            LLKHF_ALTDOWN = 0x20

            class KBDLLHOOKSTRUCT(ctypes.Structure):
                _fields_ = [
                    ("vkCode", wintypes.DWORD),
                    ("scanCode", wintypes.DWORD),
                    ("flags", wintypes.DWORD),
                    ("time", wintypes.DWORD),
                    ("dwExtraInfo", ctypes.c_void_p),
                ]

            HOOKPROC = ctypes.WINFUNCTYPE(
                ctypes.c_long, ctypes.c_int, wintypes.WPARAM, wintypes.LPARAM
            )
            user32 = ctypes.windll.user32
            kernel32 = ctypes.windll.kernel32
            user32.SetWindowsHookExW.argtypes = [
                ctypes.c_int, HOOKPROC, wintypes.HINSTANCE, wintypes.DWORD
            ]
            user32.SetWindowsHookExW.restype = wintypes.HHOOK
            user32.CallNextHookEx.argtypes = [
                wintypes.HHOOK, ctypes.c_int, wintypes.WPARAM, wintypes.LPARAM
            ]
            user32.CallNextHookEx.restype = ctypes.c_long
            user32.UnhookWindowsHookEx.argtypes = [wintypes.HHOOK]
            user32.UnhookWindowsHookEx.restype = wintypes.BOOL
            user32.GetAsyncKeyState.argtypes = [ctypes.c_int]
            user32.GetAsyncKeyState.restype = ctypes.c_short

            def handler(nCode, wParam, lParam):
                try:
                    if nCode == 0:
                        kb = ctypes.cast(lParam, ctypes.POINTER(KBDLLHOOKSTRUCT))[0]
                        vk = kb.vkCode
                        is_alt = bool(kb.flags & LLKHF_ALTDOWN)
                        ctrl_down = bool(user32.GetAsyncKeyState(VK_CONTROL) & 0x8000)
                        if vk in (VK_LWIN, VK_RWIN):
                            return 1
                        if is_alt and vk in (VK_TAB, VK_ESCAPE, VK_F4):
                            return 1
                        if ctrl_down and vk == VK_ESCAPE:
                            return 1
                except Exception:
                    pass
                return user32.CallNextHookEx(self._hook, nCode, wParam, lParam)

            self._proc = HOOKPROC(handler)
            self._hook = user32.SetWindowsHookExW(
                WH_KEYBOARD_LL, self._proc,
                kernel32.GetModuleHandleW(None), 0
            )
            self._user32 = user32
            if not self._hook:
                self._hook = None
                self._proc = None
                logger.warning("[LOCK] SetWindowsHookExW returned NULL")
                return False
            logger.info("[LOCK] Keyboard hook installed")
            return True
        except Exception as e:  # pragma: no cover - platform specific
            logger.warning(f"[LOCK] Keyboard hook install failed: {e}")
            self._hook = None
            self._proc = None
            return False

    def uninstall(self) -> None:
        try:
            if self._hook and self._user32 is not None:
                self._user32.UnhookWindowsHookEx(self._hook)
                logger.info("[LOCK] Keyboard hook uninstalled")
        except Exception:
            pass
        self._hook = None
        self._proc = None


# ---------------------------------------------------------------------------
# Numeric keypad
# ---------------------------------------------------------------------------

_KEYPAD_QSS = """
#LockKeypad { background: transparent; }
QLabel#KeypadTitle  { color: #f5f5f5; font: 600 26px 'Segoe UI'; background: transparent; }
QLabel#KeypadStatus { color: #ff6b7d; font: 600 15px 'Segoe UI'; min-height: 22px; background: transparent; }
QLabel#KeypadDots   { color: #f5f5f5; font: 700 56px 'Segoe UI'; letter-spacing: 18px;
                       min-height: 70px; background: transparent; }
QPushButton#KeypadKey {
    background: rgba(255,255,255,0.07);
    color: #ffffff;
    border: 1px solid rgba(255,255,255,0.18);
    border-radius: 50px;
    font: 600 28px 'Segoe UI';
    min-width: 100px; min-height: 100px;
    max-width: 100px; max-height: 100px;
}
QPushButton#KeypadKey:hover  { background: rgba(255,255,255,0.18); }
QPushButton#KeypadKey:pressed { background: rgba(255,255,255,0.32); }
QPushButton#KeypadAction {
    background: rgba(255,255,255,0.04);
    color: #cccccc;
    border: 1px solid rgba(255,255,255,0.12);
    border-radius: 50px;
    font: 500 14px 'Segoe UI';
    min-width: 100px; min-height: 100px;
    max-width: 100px; max-height: 100px;
}
QPushButton#KeypadAction:hover { background: rgba(255,255,255,0.12); }
"""


class _NumericKeypad(QWidget):
    """4-digit PIN keypad with shake-on-error."""

    pin_entered = pyqtSignal(str)
    cancelled = pyqtSignal()

    PIN_LENGTH = 4

    def __init__(self, parent: Optional[QWidget] = None) -> None:
        super().__init__(parent)
        self._buffer = ""
        self.setObjectName("LockKeypad")
        self.setStyleSheet(_KEYPAD_QSS)

        outer = QVBoxLayout(self)
        outer.setContentsMargins(0, 0, 0, 0)
        outer.setSpacing(10)
        outer.setAlignment(Qt.AlignmentFlag.AlignCenter)

        self._title = QLabel("Enter unlock code")
        self._title.setObjectName("KeypadTitle")
        self._title.setAlignment(Qt.AlignmentFlag.AlignCenter)

        self._dots = QLabel()
        self._dots.setObjectName("KeypadDots")
        self._dots.setAlignment(Qt.AlignmentFlag.AlignCenter)

        self._status = QLabel(" ")
        self._status.setObjectName("KeypadStatus")
        self._status.setAlignment(Qt.AlignmentFlag.AlignCenter)

        outer.addWidget(self._title)
        outer.addWidget(self._dots)
        outer.addWidget(self._status)

        grid = QGridLayout()
        grid.setSpacing(14)
        grid.setAlignment(Qt.AlignmentFlag.AlignCenter)

        keys = [
            ("1", 0, 0), ("2", 0, 1), ("3", 0, 2),
            ("4", 1, 0), ("5", 1, 1), ("6", 1, 2),
            ("7", 2, 0), ("8", 2, 1), ("9", 2, 2),
            ("\u232B", 3, 0), ("0", 3, 1), ("Cancel", 3, 2),  # ⌫
        ]
        for label, r, c in keys:
            btn = QPushButton(label)
            if label.isdigit():
                btn.setObjectName("KeypadKey")
                btn.clicked.connect(lambda _=False, d=label: self._on_digit(d))
            else:
                btn.setObjectName("KeypadAction")
                if label == "Cancel":
                    btn.clicked.connect(self._on_cancel)
                else:
                    btn.clicked.connect(self._on_backspace)
            grid.addWidget(btn, r, c, alignment=Qt.AlignmentFlag.AlignCenter)
        outer.addLayout(grid)

        self._update_dots()

    # public API ----------------------------------------------------------

    def reset(self) -> None:
        self._buffer = ""
        self._status.setText(" ")
        self._update_dots()

    def show_error(self, msg: str) -> None:
        self._status.setText(msg)
        self._buffer = ""
        self._update_dots()
        self._shake()

    def feed_digit(self, d: str) -> None:
        """Programmatic digit entry (for physical keyboard fallback)."""
        if d.isdigit():
            self._on_digit(d)

    def feed_backspace(self) -> None:
        self._on_backspace()

    # internals -----------------------------------------------------------

    def _on_digit(self, d: str) -> None:
        if len(self._buffer) < self.PIN_LENGTH:
            self._buffer += d
            self._update_dots()
            self._status.setText(" ")
            if len(self._buffer) == self.PIN_LENGTH:
                pin = self._buffer
                # Defer slightly so the last dot paints before the overlay teardown
                QTimer.singleShot(80, lambda: self.pin_entered.emit(pin))

    def _on_backspace(self) -> None:
        if self._buffer:
            self._buffer = self._buffer[:-1]
            self._update_dots()
            self._status.setText(" ")

    def _on_cancel(self) -> None:
        self.reset()
        self.cancelled.emit()

    def _update_dots(self) -> None:
        n = len(self._buffer)
        self._dots.setText(
            " ".join("\u25CF" if i < n else "\u25CB" for i in range(self.PIN_LENGTH))
        )

    def _shake(self) -> None:
        anim = QPropertyAnimation(self, b"pos", self)
        start = self.pos()
        anim.setDuration(380)
        anim.setKeyValueAt(0.0, start)
        anim.setKeyValueAt(0.15, start + QPoint(-14, 0))
        anim.setKeyValueAt(0.30, start + QPoint(14, 0))
        anim.setKeyValueAt(0.45, start + QPoint(-10, 0))
        anim.setKeyValueAt(0.60, start + QPoint(10, 0))
        anim.setKeyValueAt(0.80, start + QPoint(-4, 0))
        anim.setKeyValueAt(1.0, start)
        anim.setEasingCurve(QEasingCurve.Type.OutCubic)
        anim.start(QPropertyAnimation.DeletionPolicy.DeleteWhenStopped)


# ---------------------------------------------------------------------------
# Lock overlay (one per screen)
# ---------------------------------------------------------------------------

_OVERLAY_BG_QSS = "#LockBg { background: #07080c; }"


class _LockOverlay(QWidget):
    """Frameless full-screen overlay for one monitor."""

    unlock_requested = pyqtSignal(str)
    overlay_clicked = pyqtSignal(object)

    def __init__(self, manager: "LockManager", screen, *, show_keypad: bool) -> None:
        super().__init__()
        self._manager = manager
        self._target_screen = screen

        flags = (
            Qt.WindowType.FramelessWindowHint
            | Qt.WindowType.WindowStaysOnTopHint
            | Qt.WindowType.Tool
        )
        self.setWindowFlags(flags)
        self.setCursor(Qt.CursorShape.PointingHandCursor)
        self.setObjectName("LockOverlay")
        self.setMouseTracking(True)
        self.setFocusPolicy(Qt.FocusPolicy.StrongFocus)

        self._bg = QWidget(self)
        self._bg.setObjectName("LockBg")
        self._bg.setStyleSheet(_OVERLAY_BG_QSS)

        # Idle layout
        self._idle_widget = QWidget(self)
        self._idle_widget.setStyleSheet("background: transparent;")
        idle_layout = QVBoxLayout(self._idle_widget)
        idle_layout.setContentsMargins(40, 40, 40, 40)
        idle_layout.setSpacing(10)
        idle_layout.setAlignment(Qt.AlignmentFlag.AlignCenter)

        self._logo_label = QLabel()
        self._logo_label.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self._logo_label.setStyleSheet("background: transparent;")

        self._lock_icon = QLabel("\U0001F512")  # 🔒
        self._lock_icon.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self._lock_icon.setStyleSheet(
            "color: rgba(255,255,255,0.85); font: 600 96px 'Segoe UI Emoji';"
            " background: transparent;"
        )

        self._clock_label = QLabel("--:--")
        self._clock_label.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self._clock_label.setStyleSheet(
            "color: #f8fafc; font: 200 96px 'Segoe UI Light'; background: transparent;"
        )

        self._date_label = QLabel("")
        self._date_label.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self._date_label.setStyleSheet(
            "color: rgba(248,250,252,0.55); font: 400 18px 'Segoe UI';"
            " background: transparent;"
        )

        self._song_label = QLabel("")
        self._song_label.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self._song_label.setWordWrap(True)
        self._song_label.setStyleSheet(
            "color: rgba(190,225,255,0.85); font: 500 22px 'Segoe UI';"
            " background: transparent;"
        )

        self._hint_label = QLabel("TAP ANYWHERE TO UNLOCK")
        self._hint_label.setAlignment(Qt.AlignmentFlag.AlignCenter)
        self._hint_label.setStyleSheet(
            "color: rgba(255,255,255,0.40); font: 300 14px 'Segoe UI';"
            " letter-spacing: 4px; background: transparent;"
        )

        idle_layout.addStretch(1)
        idle_layout.addWidget(self._logo_label)
        idle_layout.addWidget(self._lock_icon)
        idle_layout.addSpacing(16)
        idle_layout.addWidget(self._clock_label)
        idle_layout.addWidget(self._date_label)
        idle_layout.addSpacing(28)
        idle_layout.addWidget(self._song_label)
        idle_layout.addStretch(1)
        idle_layout.addWidget(self._hint_label)
        idle_layout.addSpacing(40)

        # Keypad
        self._keypad = _NumericKeypad(self)
        self._keypad.pin_entered.connect(self.unlock_requested)
        self._keypad.cancelled.connect(self._show_idle)
        self._keypad.hide()

        self._show_keypad_default = bool(show_keypad)

        self._tick = QTimer(self)
        self._tick.setInterval(1000)
        self._tick.timeout.connect(self._update_idle)
        self._tick.start()

    # geometry ------------------------------------------------------------

    def _layout_children(self) -> None:
        w, h = self.width(), self.height()
        self._bg.setGeometry(0, 0, w, h)
        self._idle_widget.setGeometry(0, 0, w, h)
        kw, kh = 460, 600
        self._keypad.setGeometry((w - kw) // 2, (h - kh) // 2, kw, kh)

    def resizeEvent(self, ev) -> None:  # noqa: N802 - Qt signature
        self._layout_children()
        super().resizeEvent(ev)

    # show/hide -----------------------------------------------------------

    def show_locked(self) -> None:
        if self._target_screen is not None:
            geom = self._target_screen.geometry()
            self.setGeometry(geom)
        self._update_branding()
        self._update_idle()
        self._layout_children()
        if self._show_keypad_default:
            self._show_keypad()
        else:
            self._show_idle()
        self.showFullScreen()
        self.raise_()
        self.activateWindow()

    def hide_locked(self) -> None:
        self.hide()
        self._keypad.reset()

    def _show_idle(self) -> None:
        self._idle_widget.show()
        self._keypad.hide()

    def _show_keypad(self) -> None:
        self._idle_widget.hide()
        self._keypad.reset()
        self._keypad.show()
        self._keypad.raise_()

    def show_keypad_with_error(self, msg: str) -> None:
        self._show_keypad()
        self._keypad.show_error(msg)

    # branding & live status ---------------------------------------------

    def _update_branding(self) -> None:
        opts = self._manager.options
        path = (opts.get("logo_path") or "").strip()
        if path and os.path.exists(path):
            pm = QPixmap(path)
            if not pm.isNull():
                pm = pm.scaledToHeight(140, Qt.TransformationMode.SmoothTransformation)
                self._logo_label.setPixmap(pm)
                self._logo_label.show()
                self._lock_icon.hide()
                return
        self._logo_label.clear()
        self._logo_label.hide()
        self._lock_icon.show()

    def _update_idle(self) -> None:
        opts = self._manager.options
        if opts.get("show_clock", True):
            now = time.localtime()
            self._clock_label.setText(time.strftime("%H:%M", now))
            self._date_label.setText(time.strftime("%A, %B %d", now))
            self._clock_label.show()
            self._date_label.show()
        else:
            self._clock_label.hide()
            self._date_label.hide()
        if opts.get("show_song", True):
            song = self._manager.current_song()
            if song:
                self._song_label.setText(f"\u266A  {song}")
                self._song_label.show()
            else:
                self._song_label.hide()
        else:
            self._song_label.hide()

    # input ---------------------------------------------------------------

    def mousePressEvent(self, ev: QMouseEvent) -> None:  # noqa: N802
        self.overlay_clicked.emit(self)
        super().mousePressEvent(ev)

    def keyPressEvent(self, ev: QKeyEvent) -> None:  # noqa: N802
        if ev.key() == Qt.Key.Key_Escape:
            self._show_idle()
            ev.accept()
            return
        if ev.key() == Qt.Key.Key_Backspace:
            if not self._keypad.isVisible():
                self._show_keypad()
            self._keypad.feed_backspace()
            ev.accept()
            return
        text = ev.text()
        if text and text.isdigit():
            if not self._keypad.isVisible():
                self._show_keypad()
            self._keypad.feed_digit(text)
            ev.accept()
            return
        ev.accept()

    def closeEvent(self, ev) -> None:  # noqa: N802
        if self._manager.is_locked():
            ev.ignore()
            return
        super().closeEvent(ev)


# ---------------------------------------------------------------------------
# LockManager
# ---------------------------------------------------------------------------

class LockManager(QObject):
    """Coordinates the locked state across all monitors."""

    locked = pyqtSignal()
    unlocked = pyqtSignal()

    def __init__(
        self,
        parent: Optional[QObject] = None,
        *,
        options_provider: Optional[Callable[[], dict]] = None,
        current_song_provider: Optional[Callable[[], str]] = None,
        verify_pin_func: Optional[Callable[[str], bool]] = None,
    ) -> None:
        super().__init__(parent)
        self._locked = False
        self._overlays: List[_LockOverlay] = []
        self._key_hook = _WinKeyHook()
        self._options_provider = options_provider or (lambda: {})
        self._current_song_provider = current_song_provider or (lambda: "")
        self._verify_pin_func = verify_pin_func or (lambda _: False)
        self._enforce_timer = QTimer(self)
        self._enforce_timer.setInterval(500)
        self._enforce_timer.timeout.connect(self._enforce_topmost)

    # public API ----------------------------------------------------------

    @property
    def options(self) -> dict:
        try:
            return dict(self._options_provider() or {})
        except Exception:
            return {}

    def current_song(self) -> str:
        try:
            return str(self._current_song_provider() or "")
        except Exception:
            return ""

    def is_locked(self) -> bool:
        return self._locked

    def lock(self) -> None:
        if self._locked:
            return
        self._locked = True
        try:
            self._build_overlays()
            self._key_hook.install()
            self._enforce_timer.start()
            logger.info("[LOCK] System locked")
            self.locked.emit()
        except Exception as e:
            logger.exception(f"[LOCK] Failed to lock: {e}")
            self._teardown_overlays()
            self._locked = False

    def unlock(self, *, pin: str = "", forced: bool = False) -> bool:
        if not self._locked:
            return True
        if not forced:
            if not self._verify_pin_func(pin):
                for ov in self._overlays:
                    if ov.isVisible():
                        ov.show_keypad_with_error("Wrong code")
                return False
        self._enforce_timer.stop()
        self._key_hook.uninstall()
        self._teardown_overlays()
        self._locked = False
        logger.info("[LOCK] System unlocked")
        self.unlocked.emit()
        return True

    # internals -----------------------------------------------------------

    def _build_overlays(self) -> None:
        screens = QGuiApplication.screens()
        if not screens:
            return
        cursor_pos = QCursor.pos()
        cursor_screen = QGuiApplication.screenAt(cursor_pos)
        for sc in screens:
            ov = _LockOverlay(self, sc, show_keypad=(sc is cursor_screen))
            ov.unlock_requested.connect(self._on_unlock_requested)
            ov.overlay_clicked.connect(self._on_overlay_clicked)
            ov.show_locked()
            self._overlays.append(ov)

    def _teardown_overlays(self) -> None:
        for ov in self._overlays:
            try:
                ov.hide()
                ov.deleteLater()
            except Exception:
                pass
        self._overlays = []

    def _on_unlock_requested(self, pin: str) -> None:
        self.unlock(pin=pin)

    def _on_overlay_clicked(self, overlay: _LockOverlay) -> None:
        for ov in self._overlays:
            if ov is overlay:
                ov._show_keypad()
            else:
                ov._show_idle()

    def _enforce_topmost(self) -> None:
        if not self._locked:
            return
        for ov in self._overlays:
            try:
                if not ov.isVisible():
                    ov.show_locked()
                    continue
                ov.raise_()
            except Exception:
                pass


# ---------------------------------------------------------------------------
# Preferences dialog
# ---------------------------------------------------------------------------

class LockPreferencesDialog(QDialog):
    """Configure the lock screen: PIN, hotkey, branding, on-screen options.

    Persists into ``app_settings`` on the parent window via ``_save_app_settings``.
    """

    SETTINGS_KEYS = (
        "lock_pin_hash",
        "lock_pin_salt",
        "lock_hotkey_enabled",
        "lock_logo_path",
        "lock_show_clock",
        "lock_show_current_song",
    )

    def __init__(self, parent, *, force_setup: bool = False) -> None:
        super().__init__(parent)
        self._main = parent
        self._force_setup = force_setup
        self.setWindowTitle("Lock Screen Preferences")
        self.setModal(True)
        self.setMinimumWidth(440)

        s = getattr(parent, "app_settings", {}) or {}
        self._has_pin = bool(s.get("lock_pin_hash") and s.get("lock_pin_salt"))

        layout = QVBoxLayout(self)
        layout.setContentsMargins(16, 16, 16, 16)
        layout.setSpacing(10)

        # --- PIN section -------------------------------------------------
        pin_form = QFormLayout()
        pin_form.setContentsMargins(0, 0, 0, 0)
        pin_form.setSpacing(8)

        self._pin_status = QLabel(
            "PIN is set." if self._has_pin else "No PIN set yet — required before locking."
        )
        self._pin_status.setStyleSheet(
            "color: #4caf50;" if self._has_pin else "color: #ff9800;"
        )

        self._pin1 = QLineEdit()
        self._pin1.setEchoMode(QLineEdit.EchoMode.Password)
        self._pin1.setMaxLength(4)
        self._pin1.setPlaceholderText("4-digit PIN")
        self._pin1.setInputMask("9999" if force_setup else "")

        self._pin2 = QLineEdit()
        self._pin2.setEchoMode(QLineEdit.EchoMode.Password)
        self._pin2.setMaxLength(4)
        self._pin2.setPlaceholderText("Confirm PIN")
        self._pin2.setInputMask("9999" if force_setup else "")

        pin_form.addRow(self._pin_status)
        pin_form.addRow("New PIN:", self._pin1)
        pin_form.addRow("Confirm:", self._pin2)

        if self._has_pin:
            clear_btn = QPushButton("Remove PIN")
            clear_btn.clicked.connect(self._clear_pin)
            pin_form.addRow("", clear_btn)

        layout.addLayout(pin_form)

        # --- Display options --------------------------------------------
        layout.addSpacing(8)
        self._chk_clock = QCheckBox("Show clock on lock screen")
        self._chk_clock.setChecked(bool(s.get("lock_show_clock", True)))
        self._chk_song = QCheckBox("Show current song on lock screen")
        self._chk_song.setChecked(bool(s.get("lock_show_current_song", True)))
        self._chk_hotkey = QCheckBox("Enable Ctrl+Shift+L hotkey to lock instantly")
        self._chk_hotkey.setChecked(bool(s.get("lock_hotkey_enabled", True)))
        layout.addWidget(self._chk_clock)
        layout.addWidget(self._chk_song)
        layout.addWidget(self._chk_hotkey)

        # --- Logo --------------------------------------------------------
        layout.addSpacing(6)
        logo_row = QHBoxLayout()
        self._logo_edit = QLineEdit(s.get("lock_logo_path", ""))
        self._logo_edit.setPlaceholderText("Optional: path to logo image (PNG/JPG)")
        browse = QPushButton("Browse…")
        browse.clicked.connect(self._browse_logo)
        clear_logo = QPushButton("Clear")
        clear_logo.clicked.connect(lambda: self._logo_edit.setText(""))
        logo_row.addWidget(QLabel("Logo:"))
        logo_row.addWidget(self._logo_edit, 1)
        logo_row.addWidget(browse)
        logo_row.addWidget(clear_logo)
        layout.addLayout(logo_row)

        # --- Caveat ------------------------------------------------------
        caveat = QLabel(
            "Note: while locked, the application keeps playing and outputting DMX, "
            "OSC and MIDI normally — only the user interface is blocked. Win, "
            "Alt+Tab, Alt+Esc, Ctrl+Esc and Alt+F4 are also blocked. "
            "Ctrl+Alt+Del is reserved by Windows and cannot be intercepted. "
            "If you forget your PIN, edit %USERPROFILE%\\.lighting_designer_settings.json "
            "and clear lock_pin_hash and lock_pin_salt."
        )
        caveat.setWordWrap(True)
        caveat.setStyleSheet("color: #888; font-size: 11px;")
        layout.addWidget(caveat)

        # --- Buttons -----------------------------------------------------
        btns = QDialogButtonBox()
        self._lock_now_btn = btns.addButton(
            "Save && Lock Now", QDialogButtonBox.ButtonRole.ActionRole
        )
        self._lock_now_btn.clicked.connect(self._save_and_lock)
        save_btn = btns.addButton(QDialogButtonBox.StandardButton.Save)
        save_btn.clicked.connect(self._save_only)
        cancel_btn = btns.addButton(QDialogButtonBox.StandardButton.Cancel)
        cancel_btn.clicked.connect(self.reject)
        layout.addWidget(btns)

    # actions -------------------------------------------------------------

    def _browse_logo(self) -> None:
        path, _ = QFileDialog.getOpenFileName(
            self, "Choose lock-screen logo", "",
            "Images (*.png *.jpg *.jpeg *.bmp *.gif *.svg);;All files (*.*)",
        )
        if path:
            self._logo_edit.setText(path)

    def _clear_pin(self) -> None:
        if QMessageBox.question(
            self, "Remove PIN",
            "Remove the saved PIN? You will not be able to lock the screen "
            "until a new PIN is set."
        ) != QMessageBox.StandardButton.Yes:
            return
        s = self._main.app_settings
        s.pop("lock_pin_hash", None)
        s.pop("lock_pin_salt", None)
        self._main._save_app_settings()
        self._has_pin = False
        self._pin_status.setText("No PIN set yet — required before locking.")
        self._pin_status.setStyleSheet("color: #ff9800;")

    def _collect_and_save(self) -> bool:
        s = self._main.app_settings
        p1 = self._pin1.text().strip()
        p2 = self._pin2.text().strip()

        # PIN handling
        if p1 or p2 or not self._has_pin:
            if not (p1.isdigit() and len(p1) == 4):
                QMessageBox.warning(self, "Invalid PIN",
                                    "Enter exactly 4 digits for the PIN.")
                return False
            if p1 != p2:
                QMessageBox.warning(self, "Mismatch",
                                    "PIN and confirmation do not match.")
                return False
            h, salt = make_pin_hash(p1)
            s["lock_pin_hash"] = h
            s["lock_pin_salt"] = salt
            self._has_pin = True

        s["lock_show_clock"] = self._chk_clock.isChecked()
        s["lock_show_current_song"] = self._chk_song.isChecked()
        s["lock_hotkey_enabled"] = self._chk_hotkey.isChecked()
        s["lock_logo_path"] = self._logo_edit.text().strip()

        try:
            self._main._save_app_settings()
        except Exception as e:
            QMessageBox.critical(self, "Save failed", f"Could not save settings:\n{e}")
            return False

        # Refresh hotkey wiring
        try:
            self._main._refresh_lock_hotkey()
        except Exception:
            pass
        return True

    def _save_only(self) -> None:
        if self._collect_and_save():
            self.accept()

    def _save_and_lock(self) -> None:
        if not self._collect_and_save():
            return
        self.accept()
        try:
            self._main._lock_now()
        except Exception as e:
            QMessageBox.critical(self, "Lock failed", str(e))
