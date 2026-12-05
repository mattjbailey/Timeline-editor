"""
Shared licensing helpers for all apps in the Lighting Design Suite.

Each app passes its own API key.  The module provides:
    • ``check_is_licensed()`` — returns True/False
    • ``show_license_dialog_tk()`` — Tkinter registration/activation dialog
    • ``show_license_dialog_qt()`` — PyQt6 registration/activation dialog
    • ``require_license_tk()`` — guard that shows the dialog if unlicensed
"""

from __future__ import annotations

import json
import os
import time
import datetime
from typing import Optional

# ---------------------------------------------------------------------------
#  Core helpers (framework-agnostic)
# ---------------------------------------------------------------------------

_clients: dict[str, object] = {}  # cache per api key


def _get_client(api_key: str):
    """Return a cached AppertiniClient instance (or None if SDK missing)."""
    if api_key in _clients:
        return _clients[api_key]
    try:
        from appertini import AppertiniClient
        client = AppertiniClient(api_key)
        client._app_info = None
        try:
            client.get_app_info()
        except Exception:
            pass  # network error is fine, client still usable
        _clients[api_key] = client
        return client
    except ImportError:
        return None
    except Exception:
        return None


def check_is_licensed(api_key: str) -> bool:
    """Quick boolean check — is the current machine licensed (non-trial)?"""
    client = _get_client(api_key)
    if client is None:
        return True  # graceful: if SDK missing, don't block
    try:
        status = client.check_license()
        return status.is_active and not status.is_trial
    except Exception:
        return True  # graceful on network error


# ---------------------------------------------------------------------------
#  Update check (uses Appertini /app/info — server must expose fields below)
# ---------------------------------------------------------------------------

def _parse_version_tuple(v: str) -> tuple:
    """Best-effort version parser. Accepts 'YYYY.MM.DD.HHMM' or semver-ish.

    Returns a tuple suitable for direct comparison. Non-numeric segments
    fall back to lexicographic comparison.
    """
    if not v:
        return ()
    parts = []
    for seg in str(v).strip().lstrip("vV").split("."):
        try:
            parts.append((0, int(seg)))
        except ValueError:
            parts.append((1, seg))
    return tuple(parts)


def _read_current_version() -> str:
    """Read the local build version from the bundled build_info.json files.

    Tries each app's build_info.json in order. Returns "" if none are found.
    """
    import sys
    from pathlib import Path
    bases = []
    # Frozen PyInstaller: _MEIPASS contains the bundled data
    if getattr(sys, "frozen", False):
        meipass = getattr(sys, "_MEIPASS", None)
        if meipass:
            bases.append(Path(meipass))
    # Source tree: repo root
    here = Path(__file__).resolve().parent.parent
    bases.append(here)
    for base in bases:
        for sub in ("lighting_designer", "timeline", "player"):
            f = base / sub / "build_info.json"
            try:
                if f.exists():
                    data = json.loads(f.read_text())
                    v = data.get("version")
                    if v:
                        return str(v)
            except Exception:
                continue
    return ""


def check_for_update(api_key: str, current_version: Optional[str] = None) -> dict:
    """Ask Appertini for the latest available version.

    Reads ``/app/info`` (cached after first call by the SDK) and looks for any
    of these optional server-provided fields:
        - ``latest_version``        — newest released version string
        - ``download_url``          — direct download or downloads page
        - ``release_notes_url``     — what's-new page
        - ``min_required_version``  — force-upgrade floor (warn only)

    Returns a dict::

        {
            "available":    bool,   # newer version exists
            "required":     bool,   # local version below min_required_version
            "current":      str,
            "latest":       str,
            "download_url": str,
            "release_notes_url": str,
            "min_required": str,
        }

    Fails closed (``available=False``) on network errors or when the server
    has not yet been updated to expose these fields. Safe to call at startup.
    """
    result = {
        "available": False,
        "required": False,
        "current": current_version or _read_current_version(),
        "latest": "",
        "download_url": "",
        "release_notes_url": "",
        "release_notes": "",
        "min_required": "",
        "file_name": "",
        "file_sha256": "",
        "file_size_bytes": 0,
        "platform": "",
    }
    # Force a fresh fetch so we don't show stale cached metadata after the
    # server publishes a new release while the app is running.
    client = _get_client(api_key)
    if client is None:
        return result
    try:
        try:
            client._app_info = None  # bust SDK cache
        except Exception:
            pass
        info = client.get_app_info() or {}
    except Exception:
        return result

    latest = str(info.get("latest_version") or "").strip()
    min_req = str(info.get("min_required_version") or "").strip()
    result["latest"] = latest
    result["download_url"] = str(info.get("download_url") or "").strip()
    result["release_notes_url"] = str(info.get("release_notes_url") or "").strip()
    result["release_notes"] = str(info.get("release_notes") or "").strip()
    result["min_required"] = min_req
    result["file_name"] = str(info.get("file_name") or "").strip()
    result["file_sha256"] = str(info.get("file_sha256") or "").strip().lower()
    try:
        result["file_size_bytes"] = int(info.get("file_size_bytes") or 0)
    except (TypeError, ValueError):
        result["file_size_bytes"] = 0
    result["platform"] = str(info.get("platform") or "").strip().lower()

    # Both sides use date-based versions (YYYY.MM.DD.HHMM). Use strict
    # greater-than tuple comparison so that older or equal server versions
    # don't trigger spurious "update available" prompts. Fall back to plain
    # inequality if either side fails to parse as a numeric tuple.
    cur = (result["current"] or "").strip()
    if latest and cur:
        cur_tuple = _parse_version_tuple(cur)
        latest_tuple = _parse_version_tuple(latest)
        try:
            if cur_tuple and latest_tuple and latest_tuple > cur_tuple:
                result["available"] = True
        except TypeError:
            # Mixed/non-numeric segments — fall back to inequality.
            if latest != cur:
                result["available"] = True
    elif latest and not cur:
        # No local version detected — treat any server version as available.
        result["available"] = True

    # Min-required uses the same approach.
    if min_req and cur:
        cur_tuple = _parse_version_tuple(cur)
        min_tuple = _parse_version_tuple(min_req)
        try:
            if cur_tuple and min_tuple and min_tuple > cur_tuple:
                result["required"] = True
        except TypeError:
            if min_req != cur:
                result["required"] = True
    return result


def download_update(
    url: str,
    dest_path: str,
    expected_sha256: str = "",
    expected_size: int = 0,
    api_key: str = "",
    progress_cb=None,
    cancel_cb=None,
) -> str:
    """Download an installer to ``dest_path``, verifying size + sha256.

    Args:
        url: Direct download URL from ``check_for_update()``.
        dest_path: Where to write the file (will be overwritten).
        expected_sha256: Optional hex digest to verify; raises on mismatch.
        expected_size: Optional byte count to verify; raises on mismatch.
        api_key: Optional API key to send as ``X-API-Key`` (harmless if the
            endpoint is public; required if the server ever locks it down).
        progress_cb: Optional callable ``(downloaded_bytes, total_bytes)``.
            ``total_bytes`` may be 0 if the server omits Content-Length.
        cancel_cb: Optional callable returning ``True`` to abort the download.

    Returns the absolute path to the downloaded file.
    Raises ``RuntimeError`` on cancellation, size mismatch, or sha256 mismatch.
    """
    import hashlib
    import urllib.request
    from pathlib import Path

    if not url:
        raise RuntimeError("No download URL provided.")

    headers = {"User-Agent": "LightingDesignSuite-Updater/1.0"}
    if api_key:
        headers["X-API-Key"] = api_key
    req = urllib.request.Request(url, headers=headers)

    dest = Path(dest_path)
    dest.parent.mkdir(parents=True, exist_ok=True)
    tmp = dest.with_suffix(dest.suffix + ".part")

    h = hashlib.sha256()
    downloaded = 0
    try:
        with urllib.request.urlopen(req, timeout=60) as r:
            try:
                total = int(r.headers.get("Content-Length") or 0)
            except (TypeError, ValueError):
                total = 0
            if expected_size and total and total != expected_size:
                raise RuntimeError(
                    f"Server reported size {total} bytes, expected {expected_size}."
                )
            with open(tmp, "wb") as out:
                while True:
                    if cancel_cb and cancel_cb():
                        raise RuntimeError("Download cancelled.")
                    chunk = r.read(1024 * 256)
                    if not chunk:
                        break
                    out.write(chunk)
                    h.update(chunk)
                    downloaded += len(chunk)
                    if progress_cb:
                        try:
                            progress_cb(downloaded, total or expected_size)
                        except Exception:
                            pass
        if expected_size and downloaded != expected_size:
            raise RuntimeError(
                f"Downloaded {downloaded} bytes, expected {expected_size}."
            )
        digest = h.hexdigest().lower()
        if expected_sha256 and digest != expected_sha256.lower():
            raise RuntimeError(
                f"SHA256 mismatch: got {digest}, expected {expected_sha256}."
            )
        # Atomic-ish replace (best effort on Windows).
        try:
            if dest.exists():
                dest.unlink()
        except Exception:
            pass
        os.replace(tmp, dest)
        return str(dest)
    except Exception:
        try:
            if tmp.exists():
                tmp.unlink()
        except Exception:
            pass
        raise


def _gather_license_details(client):
    """Collect all available license information from the SDK + server."""
    status = client.check_license()
    cached_key = client._load_cached_key()
    key_last4 = f"****-{cached_key[-4:]}" if cached_key else None

    activated_at = None
    hardware_locked = None
    server_tier = None
    server_expires = None
    extra_features = []

    if cached_key:
        try:
            raw = client._request("POST", "/license/validate", {
                "license_key": cached_key,
                "machine_fingerprint": client._default_fingerprint(),
            })
            activated_at = raw.get("activated_at")
            hardware_locked = raw.get("hardware_locked")
            server_tier = raw.get("tier_name")
            server_expires = raw.get("expires_at")
            extra_features = raw.get("features") or []
        except Exception:
            pass

    saved_at_str = None
    if cached_key:
        try:
            cache_path = client._cached_key_file()
            if cache_path.exists():
                cache_data = json.loads(cache_path.read_text())
                ts = cache_data.get("saved_at")
                if ts:
                    dt = datetime.datetime.fromtimestamp(ts)
                    saved_at_str = dt.strftime("%Y-%m-%d %H:%M")
        except Exception:
            pass

    app_info = client.get_app_info() or {}
    return {
        "status": status,
        "app_info": app_info,
        "key_last4": key_last4,
        "activated_at": activated_at,
        "hardware_locked": hardware_locked,
        "server_tier": server_tier,
        "server_expires": server_expires,
        "extra_features": extra_features,
        "saved_at_str": saved_at_str,
    }


# ---------------------------------------------------------------------------
#  Tkinter dialog (Timeline Editor + Player)
# ---------------------------------------------------------------------------

def show_license_dialog_tk(api_key: str, parent=None, app_label: str = "App",
                           *, on_activated=None,
                           unlicensed_message: str = ""):
    """Show a Tkinter license-information / activation dialog.

    Parameters
    ----------
    api_key : str
        Appertini API key for this app.
    parent : tk.Tk | tk.Toplevel | None
        Parent window (for transient placement).
    app_label : str
        Human-readable app name shown in the dialog title.
    on_activated : callable | None
        Optional callback invoked (no args) after successful activation
        so the caller can update its own state.
    unlicensed_message : str
        App-specific message describing what restrictions apply when
        unlicensed.  Shown in the banner area instead of generic trial text.

    Returns
    -------
    bool
        True if the user is now licensed, False otherwise.
    """
    import tkinter as tk
    from tkinter import messagebox

    client = _get_client(api_key)
    if client is None:
        messagebox.showinfo("License", "Licensing module not available.")
        return False

    info = _gather_license_details(client)
    status = info["status"]
    app_info = info["app_info"]

    is_licensed = status.is_active and not status.is_trial

    dlg = tk.Toplevel(parent)
    dlg.title(f"{app_label} — License Information")
    dlg.geometry("480x520")
    dlg.resizable(False, False)
    if parent:
        dlg.transient(parent)
    dlg.grab_set()
    dlg.configure(bg="#1e1e1e")

    # Fonts / colours
    lbl_font = ("Segoe UI", 10)
    val_font = ("Segoe UI", 10, "bold")
    dim_fg = "#888"
    fg = "#ddd"
    accent = "#5dadec"
    green = "#4caf50"
    orange = "#e09040"
    red = "#e05050"

    # Title
    tk.Label(dlg, text="License Information", font=("Segoe UI", 14, "bold"),
             bg="#1e1e1e", fg="#fff").pack(pady=(16, 2))
    display_name = app_info.get("app_name", app_label) if app_info else app_label
    tk.Label(dlg, text=display_name, font=("Segoe UI", 10),
             bg="#1e1e1e", fg=dim_fg).pack(pady=(0, 10))

    # Status banner
    if status.is_active and not status.is_trial:
        banner_bg, banner_fg = "#1b3a1b", green
        banner_text = f"✓  Licensed — {status.tier_name or info['server_tier'] or 'Active'}"
    else:
        banner_bg, banner_fg = "#3a1515", red
        if unlicensed_message:
            banner_text = f"✗  Unregistered\n{unlicensed_message}"
        else:
            banner_text = f"✗  {status.message or 'No active license'}"

    banner = tk.Frame(dlg, bg=banner_bg, padx=12, pady=8)
    banner.pack(fill="x", padx=20, pady=(0, 10))
    tk.Label(banner, text=banner_text, font=("Segoe UI", 11, "bold"),
             bg=banner_bg, fg=banner_fg, wraplength=420, justify="center").pack()

    # Detail rows
    details_frame = tk.Frame(dlg, bg="#1e1e1e")
    details_frame.pack(fill="x", padx=28, pady=(0, 6))

    def add_row(label_text, value_text, value_color=fg):
        row = tk.Frame(details_frame, bg="#1e1e1e")
        row.pack(fill="x", pady=2)
        tk.Label(row, text=label_text, font=lbl_font, bg="#1e1e1e",
                 fg=dim_fg, width=20, anchor="w").pack(side="left")
        tk.Label(row, text=value_text, font=val_font, bg="#1e1e1e",
                 fg=value_color, anchor="w").pack(side="left", fill="x", expand=True)

    if info["key_last4"]:
        add_row("License Key:", info["key_last4"], accent)
    tier = status.tier_name or info["server_tier"]
    if tier and tier != "Trial":
        add_row("Tier:", tier)
    status_str = "Unregistered" if not is_licensed else (status.status.replace("_", " ").title() if status.status else "Unknown")
    s_color = green if is_licensed else red
    add_row("Status:", status_str, s_color)
    exp = status.expires_at or info["server_expires"]
    if exp:
        add_row("Expires:", str(exp))
    if info["activated_at"]:
        add_row("Activated:", str(info["activated_at"]))
    if info["saved_at_str"]:
        add_row("Registered On:", info["saved_at_str"])
    if info["hardware_locked"] is not None:
        lock_text = "Yes — locked to this machine" if info["hardware_locked"] else "No"
        add_row("Hardware Lock:", lock_text)
    feats = info["extra_features"] or (status.features if hasattr(status, "features") and status.features else [])
    if feats:
        add_row("Features:", ", ".join(feats))

    # Separator
    tk.Frame(dlg, bg="#444", height=1).pack(fill="x", padx=20, pady=(10, 10))

    # Key entry
    entry_frame = tk.Frame(dlg, bg="#1e1e1e")
    entry_frame.pack(fill="x", padx=28)
    tk.Label(entry_frame, text="Enter License Key:", font=("Segoe UI", 9),
             bg="#1e1e1e", fg=dim_fg).pack(anchor="w")
    key_var = tk.StringVar()
    key_entry = tk.Entry(entry_frame, textvariable=key_var, width=50,
                         font=("Segoe UI", 10), bg="#2a2a2a", fg="#fff",
                         insertbackground="#fff", relief="flat",
                         highlightthickness=1, highlightcolor=accent)
    key_entry.pack(fill="x", pady=(2, 8))

    btn_frame = tk.Frame(dlg, bg="#1e1e1e")
    btn_frame.pack(pady=(4, 14))
    btn_style = dict(font=("Segoe UI", 9), relief="flat", padx=10, pady=4,
                     cursor="hand2", bg="#333", fg="#ddd",
                     activebackground="#555", activeforeground="#fff")

    result_holder = {"licensed": is_licensed}

    def do_activate():
        key = key_var.get().strip()
        if not key:
            messagebox.showwarning("License", "Please enter a license key.", parent=dlg)
            return
        try:
            res = client.activate(key)
            if res.valid:
                msg = f"License activated!\n\nStatus: {res.status}"
                if res.tier_name:
                    msg += f"\nTier: {res.tier_name}"
                if res.features:
                    msg += f"\nFeatures: {', '.join(res.features)}"
                if res.expires_at:
                    msg += f"\nExpires: {res.expires_at}"
                messagebox.showinfo("License", msg, parent=dlg)
                result_holder["licensed"] = True
                if on_activated:
                    on_activated()
                dlg.destroy()
            else:
                msg = f"Activation failed.\n\nStatus: {res.status}"
                if res.message:
                    msg += f"\n{res.message}"
                messagebox.showerror("License", msg, parent=dlg)
        except Exception as e:
            messagebox.showerror("License", f"Error contacting license server:\n\n{e}", parent=dlg)

    def do_purchase():
        client.open_purchase_page()

    def do_account():
        client.open_account_page()

    tk.Button(btn_frame, text="Activate", width=11, command=do_activate,
              bg="#2a6a2a", fg="#fff", activebackground="#3a8a3a",
              activeforeground="#fff", font=("Segoe UI", 9, "bold"),
              relief="flat", padx=10, pady=4, cursor="hand2").pack(side="left", padx=4)
    tk.Button(btn_frame, text="Purchase...", width=11, command=do_purchase,
              **btn_style).pack(side="left", padx=4)
    tk.Button(btn_frame, text="My Account...", width=11, command=do_account,
              **btn_style).pack(side="left", padx=4)
    tk.Button(btn_frame, text="Close", width=11, command=dlg.destroy,
              **btn_style).pack(side="left", padx=4)

    dlg.wait_window()
    return result_holder["licensed"]


def require_license_tk(api_key: str, parent=None, app_label: str = "App",
                       action_description: str = "save or open files",
                       unlicensed_message: str = "") -> bool:
    """Check license; if unlicensed, show the dialog. Returns True if licensed."""
    if check_is_licensed(api_key):
        return True
    from tkinter import messagebox
    messagebox.showinfo(
        app_label,
        f"A license is required to {action_description}.\n\n"
        "Please register your copy.",
        parent=parent,
    )
    return show_license_dialog_tk(api_key, parent=parent, app_label=app_label,
                                  unlicensed_message=unlicensed_message)


# ---------------------------------------------------------------------------
#  PyQt6 dialog (Lighting Designer)
# ---------------------------------------------------------------------------

def show_license_dialog_qt(api_key: str, parent=None, app_label: str = "App",
                           *, on_activated=None,
                           unlicensed_message: str = "") -> bool:
    """Show a PyQt6 license-information / activation dialog.

    Returns True if the user is now licensed.
    """
    from PyQt6.QtWidgets import (
        QDialog, QVBoxLayout, QHBoxLayout, QLabel, QLineEdit,
        QPushButton, QFrame, QMessageBox,
    )
    from PyQt6.QtCore import Qt

    client = _get_client(api_key)
    if client is None:
        QMessageBox.information(parent, "License", "Licensing module not available.")
        return False

    info = _gather_license_details(client)
    status = info["status"]
    app_info = info["app_info"]
    is_licensed = status.is_active and not status.is_trial

    dlg = QDialog(parent)
    dlg.setWindowTitle(f"{app_label} — License Information")
    dlg.setFixedSize(500, 540)
    dlg.setStyleSheet("background:#1e1e1e; color:#ddd;")

    layout = QVBoxLayout(dlg)
    layout.setContentsMargins(24, 16, 24, 16)

    green = "#4caf50"
    orange = "#e09040"
    red = "#e05050"
    accent = "#5dadec"

    # Title
    title = QLabel("License Information")
    title.setStyleSheet("font-size:16px; font-weight:bold; color:#fff;")
    title.setAlignment(Qt.AlignmentFlag.AlignCenter)
    layout.addWidget(title)

    display_name = app_info.get("app_name", app_label) if app_info else app_label
    sub = QLabel(display_name)
    sub.setStyleSheet("font-size:11px; color:#888;")
    sub.setAlignment(Qt.AlignmentFlag.AlignCenter)
    layout.addWidget(sub)
    layout.addSpacing(8)

    # Status banner
    if is_licensed:
        b_bg, b_fg = "#1b3a1b", green
        b_text = f"✓  Licensed — {status.tier_name or info['server_tier'] or 'Active'}"
    else:
        b_bg, b_fg = "#3a1515", red
        if unlicensed_message:
            b_text = f"✗  Unregistered\n{unlicensed_message}"
        else:
            b_text = f"✗  {status.message or 'No active license'}"

    banner = QLabel(b_text)
    banner.setWordWrap(True)
    banner.setAlignment(Qt.AlignmentFlag.AlignCenter)
    banner.setStyleSheet(
        f"background:{b_bg}; color:{b_fg}; font-size:12px; font-weight:bold;"
        f" padding:10px; border-radius:4px;")
    layout.addWidget(banner)
    layout.addSpacing(8)

    # Detail rows
    def add_row(label_text, value_text, color="#ddd"):
        row = QHBoxLayout()
        lbl = QLabel(label_text)
        lbl.setFixedWidth(160)
        lbl.setStyleSheet("color:#888; font-size:11px;")
        val = QLabel(str(value_text))
        val.setStyleSheet(f"color:{color}; font-size:11px; font-weight:bold;")
        row.addWidget(lbl)
        row.addWidget(val, 1)
        layout.addLayout(row)

    if info["key_last4"]:
        add_row("License Key:", info["key_last4"], accent)
    tier = status.tier_name or info["server_tier"]
    if tier and tier != "Trial":
        add_row("Tier:", tier)
    status_str = "Unregistered" if not is_licensed else (status.status.replace("_", " ").title() if status.status else "Unknown")
    s_color = green if is_licensed else red
    add_row("Status:", status_str, s_color)
    exp = status.expires_at or info["server_expires"]
    if exp:
        add_row("Expires:", str(exp))
    if info["activated_at"]:
        add_row("Activated:", str(info["activated_at"]))
    if info["saved_at_str"]:
        add_row("Registered On:", info["saved_at_str"])
    if info["hardware_locked"] is not None:
        lock_text = "Yes — locked to this machine" if info["hardware_locked"] else "No"
        add_row("Hardware Lock:", lock_text)
    feats = info["extra_features"] or (status.features if hasattr(status, "features") and status.features else [])
    if feats:
        add_row("Features:", ", ".join(feats))

    # Separator
    sep = QFrame()
    sep.setFrameShape(QFrame.Shape.HLine)
    sep.setStyleSheet("color:#444;")
    layout.addSpacing(8)
    layout.addWidget(sep)
    layout.addSpacing(8)

    # Key entry
    key_label = QLabel("Enter License Key:")
    key_label.setStyleSheet("font-size:10px; color:#888;")
    layout.addWidget(key_label)
    key_edit = QLineEdit()
    key_edit.setStyleSheet(
        "background:#2a2a2a; color:#fff; border:1px solid #555; border-radius:3px;"
        " padding:6px; font-size:11px;")
    key_edit.setPlaceholderText("XXXX-XXXX-XXXX-XXXX")
    layout.addWidget(key_edit)
    layout.addSpacing(10)

    btn_ss = ("QPushButton { background:#333; color:#ddd; border:none; border-radius:3px;"
              " padding:6px 14px; font-size:10px; }"
              " QPushButton:hover { background:#555; }")
    activate_ss = ("QPushButton { background:#2a6a2a; color:#fff; border:none; border-radius:3px;"
                   " padding:6px 14px; font-size:10px; font-weight:bold; }"
                   " QPushButton:hover { background:#3a8a3a; }")

    result_holder = {"licensed": is_licensed}

    def do_activate():
        key = key_edit.text().strip()
        if not key:
            QMessageBox.warning(dlg, "License", "Please enter a license key.")
            return
        try:
            res = client.activate(key)
            if res.valid:
                msg = f"License activated!\n\nStatus: {res.status}"
                if res.tier_name:
                    msg += f"\nTier: {res.tier_name}"
                if res.features:
                    msg += f"\nFeatures: {', '.join(res.features)}"
                if res.expires_at:
                    msg += f"\nExpires: {res.expires_at}"
                QMessageBox.information(dlg, "License", msg)
                result_holder["licensed"] = True
                if on_activated:
                    on_activated()
                dlg.accept()
            else:
                msg = f"Activation failed.\n\nStatus: {res.status}"
                if res.message:
                    msg += f"\n{res.message}"
                QMessageBox.critical(dlg, "License", msg)
        except Exception as e:
            QMessageBox.critical(dlg, "License", f"Error contacting license server:\n\n{e}")

    def do_purchase():
        client.open_purchase_page()

    def do_account():
        client.open_account_page()

    btn_row = QHBoxLayout()
    btn_activate = QPushButton("Activate")
    btn_activate.setStyleSheet(activate_ss)
    btn_activate.setCursor(Qt.CursorShape.PointingHandCursor)
    btn_activate.clicked.connect(do_activate)
    btn_row.addWidget(btn_activate)

    btn_purchase = QPushButton("Purchase...")
    btn_purchase.setStyleSheet(btn_ss)
    btn_purchase.setCursor(Qt.CursorShape.PointingHandCursor)
    btn_purchase.clicked.connect(do_purchase)
    btn_row.addWidget(btn_purchase)

    btn_account = QPushButton("My Account...")
    btn_account.setStyleSheet(btn_ss)
    btn_account.setCursor(Qt.CursorShape.PointingHandCursor)
    btn_account.clicked.connect(do_account)
    btn_row.addWidget(btn_account)

    btn_close = QPushButton("Close")
    btn_close.setStyleSheet(btn_ss)
    btn_close.setCursor(Qt.CursorShape.PointingHandCursor)
    btn_close.clicked.connect(dlg.reject)
    btn_row.addWidget(btn_close)

    layout.addLayout(btn_row)

    dlg.exec()
    return result_holder["licensed"]


def require_license_qt(api_key: str, parent=None, app_label: str = "App",
                       action_description: str = "save or open files",
                       unlicensed_message: str = "") -> bool:
    """Check license; if unlicensed, show the dialog. Returns True if licensed."""
    if check_is_licensed(api_key):
        return True
    from PyQt6.QtWidgets import QMessageBox
    QMessageBox.information(
        parent, app_label,
        f"A license is required to {action_description}.\n\n"
        "Please register your copy.",
    )
    return show_license_dialog_qt(api_key, parent=parent, app_label=app_label,
                                  unlicensed_message=unlicensed_message)
