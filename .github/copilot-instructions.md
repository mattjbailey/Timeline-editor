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
- When changing settings, update `self.settings` and call `_save_settings` to ensure atomic writes to `%USERPROFILE%\.timeline_settings.json`.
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
**Overview**
- TimelineEditor is a Tkinter-based DMX timeline recorder/player. The main window, transport, capture/playback, marker lanes, and settings live in [timeline/gui.py](timeline/gui.py). Entry point is [main.py](main.py), which instantiates `TimelineEditorGUI`.
- Agents should import `timeline.gui` for CLI/tooling; do not reimplement Tk bootstrap.

**Architecture & Data Flow**
- **Sessions/Timeline**: Art-Net capture appends events into `self.timeline_data` as dicts: {"t": seconds, "universe": int, "opcode": 80, "session": id, "payload": base64 DMX}. Normalization is in [timeline/gui.py#L5132-L5160](timeline/gui.py#L5132-L5160).
- **Persistence**: `.timeline` is serialized by [timeline/format.py](timeline/format.py); a sidecar `.meta` stores audio binding, markers, presets, and session priority per [timeline/gui.py#L5420-L5482](timeline/gui.py#L5420-L5482).
- **Build Info**: [timeline/build_info.json](timeline/build_info.json) is rewritten on app launch by [tools/write_build_info.py](tools/write_build_info.py); treat as telemetry, not a version source.

**Transport, Audio & SMPTE**
- **Audio deps**: `mutagen`, `soundfile`, `numpy`, `sounddevice`. Availability checks and fallbacks are at [timeline/gui.py#L757-L804](timeline/gui.py#L757-L804).
- **SMPTE/LTC**: `sounddevice.InputStream` feeds `SmartLTCDecoder` with configurable preprocessing; orchestration spans [timeline/gui.py#L6120-L6400](timeline/gui.py#L6120-L6400).
- **Decoder strategy**: Prefer the lightest viable decoder from `timeline/ltc_decoder_*.py` following the fallback order in [timeline/gui.py#L6238-L6360](timeline/gui.py#L6238-L6360). Keep imports lazy and respect configuration gates.

**Networking & DMX**
- **Art-Net record**: Worker thread appends events to the active session; start/stop/auto-stop logic at [timeline/gui.py#L5478-L5712](timeline/gui.py#L5478-L5712).
- **Art-Net playback**: Rebuild UDP packets by base64-decoding payloads, preserving original headers when present, per [timeline/gui.py#L5808-L5896](timeline/gui.py#L5808-L5896).
- **DMX filtering**: Read defaults from [dmx_filter_config.json](dmx_filter_config.json) (universes, channel masks, monitor visibility). Persist through user settings and `.meta`.

**Markers & Integrations**
- OSC/MIDI/SMPTE markers share canvas layers and drag handlers near [timeline/gui.py#L7300-L8460](timeline/gui.py#L7300-L8460). Maintain lane z-order and selection semantics.
- Marker presets and recent OSC targets must remain JSON-serializable and merge into `self.session_names`/`self.session_priorities` consistently via the `.meta` path.

```markdown
## Purpose
This file gives AI coding agents the compact, repo-specific knowledge needed to be productive with TimelineEditor. Focus on targeted edits, respecting lazy imports, and preserving runtime artifacts produced by packaging.

## Purpose
This file gives AI coding agents the compact, repo-specific knowledge needed to be productive with TimelineEditor. Focus on targeted edits, respecting lazy imports, and preserving runtime artifacts produced by packaging.

## Quick Architecture
- TimelineEditor is a Tkinter-based DMX timeline recorder/player. The GUI and main orchestration live in timeline/gui.py; `main.py` constructs `TimelineEditorGUI`.
- Timeline events are plain dicts appended to `self.timeline_data`: {"t": <seconds>, "universe": <int>, "opcode": <int>, "session": <id>, "payload": <base64 DMX>}. Normalization and session merging live in `timeline/gui.py`.
- Serialization: timeline files use timeline/format.py; a sidecar `.meta` stores audio bindings, markers, presets, and `session_priorities`.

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
- Decoder/integration tests often require `numpy` and audio fixtures — see DOCUMENTATION_INDEX.md for SMTPE guidance.

## Project-specific conventions
- Prefer minimal, surgical edits; keep public APIs unchanged when possible.
- Use lazy imports for heavy audio and decoder modules; `timeline/gui.py` contains availability checks and fallback logic.
- When changing settings, update `self.settings` and call `_save_settings` to ensure atomic writes to `%USERPROFILE%\.timeline_settings.json`.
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
*** End Patch
