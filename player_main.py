"""
Timeline Player - Main Entry Point

A cue-based playback system for Timeline files with support for:
- Cue lists with theater-style numbering
- OSC, MIDI, and Timecode triggers
- Primary/Backup redundancy mode
- Professional show control features
"""

import sys
import os
import logging
import traceback
import threading
from datetime import datetime

# Add parent directory to path for imports
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from player.gui import TimelinePlayerGUI

# Set up file logging
_log_path = os.path.join(os.path.expanduser("~"), ".timeline_player.log")
logging.basicConfig(
    filename=_log_path,
    level=logging.INFO,
    format="%(asctime)s [%(levelname)s] %(message)s",
    datefmt="%Y-%m-%d %H:%M:%S",
)
_logger = logging.getLogger("TimelinePlayer")

_TP_API_KEY = "aptr_bI8N53HlCy_BkGoESUlHV4y17J4Y4x_2CW_QqT99oK4"
_CRASH_LOG = os.path.join(os.path.expanduser("~"), "timeline_player_crash.log")

# Appertini client — initialised in main(), used by crash handlers
_appertini_client = None


def _report_to_appertini(exc_type, exc_value, exc_tb, *, action="uncaught_exception", thread_name=None):
    """Send an error report to Appertini on a background daemon thread.

    `AppertiniClient.report_error` performs a synchronous HTTP POST with a
    10-second timeout — never invoke it on the UI thread or the app will
    appear to freeze whenever an exception is reported.
    """
    if _appertini_client is None:
        return
    try:
        tb_text = "".join(traceback.format_exception(exc_type, exc_value, exc_tb))
    except Exception:
        tb_text = ""
    ctx = {
        "action": action,
        "error_type": getattr(exc_type, "__name__", str(exc_type)),
        "error_message": str(exc_value),
        "traceback": tb_text,
    }
    if thread_name:
        ctx["thread_name"] = thread_name

    def _send():
        try:
            _appertini_client.report_error(
                exc_value,
                severity="high",
                extra_context=ctx,
            )
        except Exception:
            pass

    try:
        threading.Thread(target=_send, name="appertini-report", daemon=True).start()
    except Exception:
        pass


def _write_crash(exc_type, exc_value, exc_tb):
    """Global exception handler: write crash log and report to Appertini."""
    timestamp = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    tb_text = "".join(traceback.format_exception(exc_type, exc_value, exc_tb))
    entry = f"\n{'='*60}\n[CRASH] {timestamp}\n{'='*60}\n{tb_text}\n"
    try:
        with open(_CRASH_LOG, "a", encoding="utf-8") as f:
            f.write(entry)
    except Exception:
        pass
    _logger.error(f"Uncaught exception: {exc_value}", exc_info=(exc_type, exc_value, exc_tb))
    _report_to_appertini(exc_type, exc_value, exc_tb)
    sys.__excepthook__(exc_type, exc_value, exc_tb)


def _thread_exception_handler(args):
    """Catch exceptions in background threads and report to Appertini."""
    _logger.error(
        f"Thread exception in {getattr(args.thread, 'name', 'unknown')}: {args.exc_value}",
        exc_info=(args.exc_type, args.exc_value, args.exc_traceback),
    )
    _report_to_appertini(
        args.exc_type, args.exc_value, args.exc_traceback,
        action="thread_exception",
        thread_name=args.thread.name if args.thread else "unknown",
    )


def main():
    """Launch Timeline Player."""
    # Install crash handlers BEFORE anything else (they no-op if client is None)
    sys.excepthook = _write_crash
    threading.excepthook = _thread_exception_handler

    # Initialise Appertini error reporting (best-effort)
    global _appertini_client
    _is_licensed = False
    try:
        from appertini import AppertiniClient
        _appertini_client = AppertiniClient(_TP_API_KEY)
        status = _appertini_client.check_license()
        _is_licensed = status.is_active and not status.is_trial
        _logger.info(f"License check: status={status.status} active={status.is_active} licensed={_is_licensed}")
        try:
            _appertini_client.log(f"License check: status={status.status}", level="INFO", metadata={"category": "LICENSE"})
        except Exception:
            pass
    except ImportError:
        _logger.info("Appertini SDK not available, skipping license check")
        _is_licensed = True  # graceful: don't block if SDK missing
    except Exception as e:
        _logger.error(f"License check / Appertini init error: {e}")
        _is_licensed = True  # graceful on error

    _logger.info("Starting Timeline Player")

    app = TimelinePlayerGUI()
    app._appertini_client = _appertini_client
    app._is_licensed = _is_licensed
    app._logger = _logger

    app.run()
    _logger.info("Timeline Player closed")


if __name__ == "__main__":
    main()
