## Purpose
This document gives AI coding agents the compact, repo-specific knowledge needed to be productive with TimelineEditor. Focus on targeted edits, respecting lazy imports, and preserving runtime artifacts produced by packaging.

## Quick Architecture
- TimelineEditor is a Tkinter-based DMX timeline recorder/player. The GUI and main orchestration live in timeline/gui.py; `main.py` constructs `TimelineEditorGUI`.
- Timeline events are plain dicts appended to `self.timeline_data`: {"t": <seconds>, "universe": <int>, "opcode": <int>, "session": <id>, "payload": <base64 DMX>}. Normalization and session merging live in `timeline/gui.py`.
- Serialization: timeline files use `timeline/format.py`; a sidecar `.meta` stores audio bindings, markers, presets, and `session_priorities`.

## Key files to inspect
- `timeline/gui.py` — GUI, transport, capture, playback, settings, SMPTE orchestration.
- `timeline/format.py` — timeline serialization.
- `timeline/ltc_decoder_*.py` — available decoders; fallback ordering is implemented in `timeline/gui.py`.
- `timeline/player.py`, `timeline/recorder.py` — playback/record helpers.
- `tools/write_build_info.py` — rewrites `timeline/build_info.json` at launch (telemetry-like).

## Developer workflows & commands
- Create virtualenv and install deps: `python -m venv .venv && .venv\Scripts\pip install -r requirements.txt` (Windows).
- Run GUI locally: `python main.py`.
- Build (PyInstaller onedir): use the workspace task `Build TimelineEditor (PyInstaller onedir)` or run the command from the task definition directly (it calls pyinstaller with data entries `timeline;timeline`, `dmx_filter_config.json;.` and `assets\icon.ico`).
- Packaging helper: `scripts/build_windows.ps1` updates packaging steps; keep `tools/write_build_info.py` and icon generation in sync.

## Tests & quick checks
- There are many small test scripts at repo root (`test_*.py`) — run specific ones rather than a broad test sweep. Examples: `python test_decoder.py`, `python test_smpte_timecode.py`, `python test_integration.py`.
- Decoder/integration tests often require `numpy` and audio fixtures — see `DOCUMENTATION_INDEX.md` for SMPTE guidance.

## Project-specific conventions
- Prefer minimal, surgical edits; keep public APIs unchanged when possible.
- Use lazy imports for heavy audio and decoder modules; `timeline/gui.py` contains availability checks and fallback logic.
- When changing settings, update `self.settings` and call `_save_settings` to ensure atomic writes to `%USERPROFILE%\\.timeline_settings.json`.
- Persist new schema fields through the `.meta` sidecar so the UI round-trips them cleanly.
- For network/DMX code, preserve original UDP packet headers when reconstructing packets from base64 payloads.
- Avoid editing `build/` or `dist/` outputs (PyInstaller artifacts).

## Audio & decoder notes
- Audio dependencies with fallbacks: `mutagen`, `soundfile`, `numpy`, `sounddevice`. Availability is tested in `timeline/gui.py` around the audio startup region.
- Decoder strategy: prefer the lightest decoder in `timeline/ltc_decoder_*.py` and fall back to heavier implementations; imports should stay lazy.

## Agent behavior guidance
- Import `timeline.gui` for automation and CLI tasks; do not attempt to re-bootstrap Tk unless adding GUI features.
- Keep commits minimal and focused; add tests or small smoke checks for modified decoder, SMPTE, or DMX behavior.
- When adding settings or session keys, ensure JSON-serializable values and update `.meta` handling in `timeline/gui.py`.

## Quick references
- GUI: [timeline/gui.py](timeline/gui.py)
- Serialization: [timeline/format.py](timeline/format.py)
- Decoders: [timeline/ltc_decoder_*.py](timeline/)
- Build task: use the workspace task labelled `Build TimelineEditor (PyInstaller onedir)` (see workspace tasks).

If any part is unclear or you want more examples (e.g., an end-to-end code-change + test for SMPTE), tell me which area to expand.
