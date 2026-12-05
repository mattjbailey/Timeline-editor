from timeline.gui import TimelineEditorGUI
import tkinter as tk
import sys
import os
import ctypes
import traceback
import threading
from datetime import datetime
from tkinter import messagebox

_CRASH_LOG = os.path.join(os.path.expanduser("~"), "timeline_editor_crash.log")
_TE_API_KEY = "aptr_vcqVcXZ5YRL-x7FAhLaIW6OXXTgQZKP5zd14wDMCJOE"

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
            _appertini_client.report_error(exc_value, severity="high", extra_context=ctx)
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
    _report_to_appertini(exc_type, exc_value, exc_tb)
    sys.__excepthook__(exc_type, exc_value, exc_tb)


def _thread_exception_handler(args):
    """Catch exceptions in background threads and report to Appertini."""
    _report_to_appertini(
        args.exc_type, args.exc_value, args.exc_traceback,
        action="thread_exception",
        thread_name=args.thread.name if args.thread else "unknown",
    )


def _tk_callback_exception(exc_type, exc_value, exc_tb):
    """Catch exceptions raised inside Tkinter callbacks and report to Appertini."""
    _write_crash(exc_type, exc_value, exc_tb)


def main():
    # Install crash handlers BEFORE anything else (they no-op if client is None)
    sys.excepthook = _write_crash
    threading.excepthook = _thread_exception_handler

    # Initialise Appertini error reporting (best-effort)
    global _appertini_client
    try:
        from appertini import AppertiniClient
        _appertini_client = AppertiniClient(_TE_API_KEY)
        try:
            _appertini_client.get_app_info()
        except Exception:
            pass
    except ImportError:
        _appertini_client = None
    except Exception:
        _appertini_client = None

    # Check for file argument
    initial_file = None
    if len(sys.argv) > 1:
        file_arg = sys.argv[1]
        if os.path.exists(file_arg):
            initial_file = os.path.abspath(file_arg)
    
    # Single instance check using Windows mutex
    try:
        kernel32 = ctypes.windll.kernel32
        ERROR_ALREADY_EXISTS = 183
        
        # Create a named mutex unique to this application
        mutex_name = "Global\\TimelineEditor_SingleInstance_Mutex"
        mutex = kernel32.CreateMutexW(None, False, mutex_name)
        
        if kernel32.GetLastError() == ERROR_ALREADY_EXISTS:
            # Another instance is already running
            root = tk.Tk()
            root.withdraw()  # Hide the main window
            messagebox.showerror(
                "TimelineEditor Already Running",
                "Another instance of TimelineEditor is already running.\n\n"
                "Only one instance can run at a time to prevent MIDI device conflicts.\n\n"
                "Please close the other instance first."
            )
            root.destroy()
            sys.exit(1)
    except Exception as e:
        # If mutex check fails, continue anyway (better than blocking user)
        print(f"Single instance check failed: {e}")
    
    root = tk.Tk()
    # Route Tkinter callback exceptions (button clicks, bindings, after() calls)
    # through the same crash handler so they reach Appertini.
    root.report_callback_exception = _tk_callback_exception
    app = TimelineEditorGUI(root, initial_file=initial_file)
    root.mainloop()
    # Ensure Tk is fully destroyed so native libraries (PortAudio etc.) release cleanly
    try:
        root.destroy()
    except Exception:
        pass

if __name__ == "__main__":
    main()