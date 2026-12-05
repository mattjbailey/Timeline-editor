"""
Song Cue Manager — named playlists of VisualizerItems with audio crossfade.

A SongCue is an ordered list of VisualizerItem IDs.  CuePlayer drives them
through the visualizer engine, starting the next item early so audio can
crossfade while video hard-cuts on the transition boundary.

Serialization is handled by get_cue_data() / load_cue_data() which are
called from the visualizer_tab save/load helpers.
"""
from __future__ import annotations

import time
import uuid
import threading
from typing import TYPE_CHECKING

from PyQt6.QtCore import QObject, pyqtSignal, QTimer

if TYPE_CHECKING:
    from lighting_designer.gui import LightingDesignerWindow  # noqa: F401


# ---------------------------------------------------------------------------
#  Data model
# ---------------------------------------------------------------------------

class SongCue:
    """An ordered playlist of VisualizerItem IDs."""

    def __init__(self, name: str = "New Cue", cue_id: str | None = None,
                 overlap_ms: int = 2000):
        self.id: str = cue_id or str(uuid.uuid4())
        self.name: str = name
        self.item_ids: list[str] = []          # ordered list of VisualizerItem.id
        self.overlap_ms: int = overlap_ms      # crossfade window in milliseconds

    def to_dict(self) -> dict:
        return {
            "id": self.id,
            "name": self.name,
            "item_ids": list(self.item_ids),
            "overlap_ms": self.overlap_ms,
        }

    @classmethod
    def from_dict(cls, d: dict) -> "SongCue":
        cue = cls(name=d.get("name", "Cue"), cue_id=d.get("id"))
        cue.item_ids = list(d.get("item_ids", []))
        cue.overlap_ms = int(d.get("overlap_ms", 2000))
        return cue


# ---------------------------------------------------------------------------
#  CuePlayer
# ---------------------------------------------------------------------------

class CuePlayer(QObject):
    """Drives a SongCue through the visualizer engine.

    Signals
    -------
    state_changed   emitted whenever play/pause/stop state changes so the UI
                    can update transport buttons.
    position_changed(cue_index)   emitted when we move to a new cue slot.
    """

    state_changed = pyqtSignal()          # play/pause/stop changed
    position_changed = pyqtSignal(int)    # emitted with new cue slot index

    def __init__(self, gui: "LightingDesignerWindow"):
        super().__init__(gui)
        self._gui = gui
        self._cue: SongCue | None = None
        self._index: int = -1             # current position in cue
        self._playing: bool = False
        self._paused: bool = False

        # Crossfade state
        self._xfade_timer: QTimer | None = None
        self._xfade_outgoing = None        # _VideoAudioPlayer being faded out
        self._xfade_steps: int = 0
        self._xfade_step: int = 0
        self._xfade_volume_start: float = 1.0

        # ETA timer — fires early to trigger the next song start
        self._eta_timer: QTimer | None = None

        # Connect to engine's playback_finished signal lazily (in _connect_engine)
        self._connected_engine = None

    # ------------------------------------------------------------------
    #  Public API
    # ------------------------------------------------------------------

    @property
    def cue(self) -> SongCue | None:
        return self._cue

    @property
    def index(self) -> int:
        return self._index

    @property
    def is_playing(self) -> bool:
        return self._playing and not self._paused

    @property
    def is_paused(self) -> bool:
        return self._paused

    def play(self, cue: SongCue, start_index: int = 0):
        """Start playing *cue* from *start_index*."""
        self._stop_timers()
        self._cue = cue
        self._index = start_index
        self._playing = True
        self._paused = False
        self._connect_engine()
        self._play_current()
        self.state_changed.emit()

    def pause(self):
        if not self._playing:
            return
        self._paused = True
        engine = getattr(self._gui, '_viz_engine', None)
        if engine:
            engine.pause_playback()
        self.state_changed.emit()

    def resume(self):
        if not self._playing or not self._paused:
            return
        self._paused = False
        engine = getattr(self._gui, '_viz_engine', None)
        if engine:
            engine.resume_playback()
        self._schedule_crossfade_check()
        self.state_changed.emit()

    def stop(self):
        self._stop_timers()
        self._release_xfade()
        # Stop actual video/audio playback and restore lighting state FIRST,
        # before clearing _playing — _stop_visualizer needs no guard on state.
        try:
            try:
                from .visualizer_tab import _stop_visualizer
            except ImportError:
                from visualizer_tab import _stop_visualizer
            _stop_visualizer(self._gui)
        except Exception as _e:
            import traceback as _tb
            print(f"[CuePlayer] stop: _stop_visualizer error: {_e}")
            _tb.print_exc()
        self._playing = False
        self._paused = False
        self._index = -1
        self.state_changed.emit()

    def skip_next(self):
        """Advance to the next cue slot immediately."""
        if not self._playing or self._cue is None:
            return
        self._stop_timers()
        self._release_xfade()
        next_idx = self._index + 1
        if next_idx >= len(self._cue.item_ids):
            # End of cue — obey playback mode
            self._handle_end_of_cue()
            return
        self._index = next_idx
        self._play_current()
        self.position_changed.emit(self._index)

    def skip_prev(self):
        """Go back to the previous cue slot (or restart current if past 3s)."""
        if not self._playing or self._cue is None:
            return
        self._stop_timers()
        self._release_xfade()
        engine = getattr(self._gui, '_viz_engine', None)
        elapsed = 0.0
        if engine:
            elapsed = time.time() - getattr(engine, '_start_time', time.time())
        if elapsed > 3.0 or self._index <= 0:
            # Restart current
            self._play_current()
        else:
            self._index = max(0, self._index - 1)
            self._play_current()
        self.position_changed.emit(self._index)

    def play_index(self, idx: int):
        """Jump directly to a specific cue slot."""
        if not self._cue or idx < 0 or idx >= len(self._cue.item_ids):
            return
        self._stop_timers()
        self._release_xfade()
        self._index = idx
        self._playing = True
        self._paused = False
        self._play_current()
        self.position_changed.emit(self._index)
        self.state_changed.emit()

    # ------------------------------------------------------------------
    #  Internal
    # ------------------------------------------------------------------

    def _connect_engine(self):
        engine = getattr(self._gui, '_viz_engine', None)
        if engine is None or engine is self._connected_engine:
            return
        try:
            engine.playback_finished.connect(self._on_engine_finished)
            self._connected_engine = engine
        except Exception:
            pass

    def _play_current(self):
        """Play the item at self._index."""
        if self._cue is None or self._index < 0 or self._index >= len(self._cue.item_ids):
            return
        item_id = self._cue.item_ids[self._index]
        item = self._resolve_item(item_id)
        if item is None:
            # Item gone — skip it
            self._index += 1
            if self._index < len(self._cue.item_ids):
                self._play_current()
            else:
                self._handle_end_of_cue()
            return
        try:
            from .visualizer_tab import _play_item as _play
        except ImportError:
            from visualizer_tab import _play_item as _play
        _play(self._gui, item)
        # Apply correct combined volume immediately (handles per-item volume,
        # fader level, and global video volume for non-crossfade plays).
        try:
            fn = getattr(self._gui, '_apply_visualizer_audio_volume', None)
            if callable(fn):
                fn()
        except Exception:
            pass
        # The visualizer engine is created lazily on first play, so (re)connect
        # the playback_finished signal now that the engine definitely exists.
        self._connect_engine()
        self._schedule_crossfade_check()

    def _schedule_crossfade_check(self):
        """Start a repeating timer to poll how close we are to the end of the song."""
        self._stop_eta_timer()
        if self._cue is None or self._cue.overlap_ms <= 0:
            return
        t = QTimer(self)
        t.setInterval(200)   # check every 200ms
        t.timeout.connect(self._check_eta)
        t.start()
        self._eta_timer = t

    def _check_eta(self):
        """Called every 200ms — if close to end, trigger crossfade."""
        if not self._playing or self._paused or self._cue is None:
            return
        engine = getattr(self._gui, '_viz_engine', None)
        if not engine:
            return
        try:
            duration = engine.get_duration()
        except Exception:
            duration = 0.0
        if duration <= 0:
            return
        elapsed = time.time() - getattr(engine, '_start_time', time.time())
        remaining_ms = (duration - elapsed) * 1000
        overlap_ms = self._cue.overlap_ms

        # Next index
        next_idx = self._index + 1
        if next_idx >= len(self._cue.item_ids):
            # No next song — nothing to crossfade
            return

        if remaining_ms <= overlap_ms and remaining_ms > 0:
            self._stop_eta_timer()
            self._start_crossfade(next_idx)

    def _start_crossfade(self, next_idx: int):
        """Begin audio crossfade: save outgoing player, start next song, fade both."""
        engine = getattr(self._gui, '_viz_engine', None)
        if not engine:
            return

        # Grab the outgoing audio player before engine.play() replaces it.
        outgoing_ap = getattr(engine, '_audio_player', None)

        # Detach the outgoing song's timeline runtime so its end-of-song
        # MIDI/OSC triggers keep firing through the crossfade overlap instead
        # of being killed when the next song's timeline starts.
        try:
            try:
                from .song_timeline import detach_active_runtime_for_crossfade
            except ImportError:
                from song_timeline import detach_active_runtime_for_crossfade
            detach_active_runtime_for_crossfade(self._gui)
        except Exception as _e:
            print(f"[CuePlayer] detach_active_runtime_for_crossfade error: {_e}")

        # Detach the outgoing player from the engine so that the engine's
        # stop() (called inside engine.play() → engine.stop()) does NOT
        # release/kill it.  We own it now and will release it after the fade.
        if outgoing_ap is not None:
            engine._audio_player = None

        # Advance index and play next item (this calls engine.play() which
        # calls engine.stop() — safe because we already detached outgoing_ap)
        self._index = next_idx
        self._play_current()

        if outgoing_ap is None:
            # No audio on current song — just play next
            self.position_changed.emit(self._index)
            return

        # Store outgoing player and kick off volume ramp
        self._xfade_outgoing = outgoing_ap
        overlap_ms = self._cue.overlap_ms
        step_ms = 40   # ~25fps fade update rate
        self._xfade_steps = max(1, overlap_ms // step_ms)
        self._xfade_step = 0
        self._xfade_volume_start = outgoing_ap._volume

        # Incoming player starts at volume 0 and ramps up
        incoming_ap = getattr(engine, '_audio_player', None)
        if incoming_ap:
            incoming_ap.set_volume(0.0)

        t = QTimer(self)
        t.setInterval(step_ms)
        t.timeout.connect(self._xfade_tick)
        t.start()
        self._xfade_timer = t

        self.position_changed.emit(self._index)

    def _xfade_tick(self):
        """Advance both volume ramps by one step."""
        if self._xfade_steps <= 0:
            self._finish_xfade()
            return
        self._xfade_step += 1
        progress = self._xfade_step / self._xfade_steps

        # Outgoing: vol_start → 0
        out_vol = self._xfade_volume_start * (1.0 - progress)
        if self._xfade_outgoing:
            try:
                self._xfade_outgoing.set_volume(max(0.0, out_vol))
            except Exception:
                pass

        # Incoming: 0 → desired_volume (fader × global volume × per-item volume)
        engine = getattr(self._gui, '_viz_engine', None)
        incoming_ap = getattr(engine, '_audio_player', None) if engine else None
        if incoming_ap and incoming_ap is not self._xfade_outgoing:
            fader_level = getattr(engine, '_fader_level', 1.0) if engine else 1.0
            global_vol = self._gui._get_video_volume_multiplier() if hasattr(self._gui, '_get_video_volume_multiplier') else 1.0
            active_item = getattr(engine, '_active_item', None) if engine else None
            item_vol = max(0.0, min(1.0, getattr(active_item, 'volume', 100) / 100.0)) if active_item else 1.0
            target_vol = max(0.0, min(1.0, fader_level * global_vol * item_vol))
            incoming_ap.set_volume(max(0.0, min(target_vol, target_vol * progress)))

        if self._xfade_step >= self._xfade_steps:
            self._finish_xfade()

    def _finish_xfade(self):
        if self._xfade_timer:
            self._xfade_timer.stop()
            self._xfade_timer.deleteLater()
            self._xfade_timer = None
        self._release_xfade()
        # Re-apply the canonical combined volume so the final level is exact
        try:
            fn = getattr(self._gui, '_apply_visualizer_audio_volume', None)
            if callable(fn):
                fn()
        except Exception:
            pass

    def _release_xfade(self):
        if self._xfade_outgoing:
            try:
                self._xfade_outgoing.release()
            except Exception:
                pass
            self._xfade_outgoing = None

    def _on_engine_finished(self, finished_item_id: str):
        """Called by engine.playback_finished — guard: only act if we're active."""
        if not self._playing or self._paused or self._cue is None:
            return
        # Only act if the finished item is the current cue slot
        if self._cue is None or self._index < 0:
            return
        if self._index < len(self._cue.item_ids):
            current_id = self._cue.item_ids[self._index]
            if finished_item_id != current_id:
                return
        next_idx = self._index + 1
        if next_idx < len(self._cue.item_ids):
            # Normal advance (crossfade didn't fire or wasn't configured)
            self._index = next_idx
            self._play_current()
            self.position_changed.emit(self._index)
        else:
            self._handle_end_of_cue()

    def _handle_end_of_cue(self):
        """Respect the playback mode setting at end of cue."""
        mode = getattr(self._gui, '_viz_playback_mode', 'stop')
        if mode == 'continuous' or mode == 'repeat':
            # Loop back to start
            self._index = 0
            self._play_current()
            self.position_changed.emit(self._index)
        else:
            # Stop
            self._playing = False
            self._paused = False
            self._index = -1
            self.state_changed.emit()

    def _resolve_item(self, item_id: str):
        """Look up a VisualizerItem by id from the project."""
        try:
            from .visualizer_tab import _get_items_dict
        except ImportError:
            from visualizer_tab import _get_items_dict
        items_dict = _get_items_dict(self._gui)
        return items_dict.get(item_id)

    def _stop_timers(self):
        self._stop_eta_timer()
        if self._xfade_timer:
            self._xfade_timer.stop()
            self._xfade_timer.deleteLater()
            self._xfade_timer = None

    def _stop_eta_timer(self):
        if self._eta_timer:
            self._eta_timer.stop()
            self._eta_timer.deleteLater()
            self._eta_timer = None


# ---------------------------------------------------------------------------
#  Serialization
# ---------------------------------------------------------------------------

def get_cue_data(gui: "LightingDesignerWindow") -> dict:
    """Return serializable dict of all cues for project save."""
    cues = getattr(gui.project, '_song_cues', [])
    active_id = getattr(gui, '_active_cue_id', None)
    return {
        "cues": [c.to_dict() for c in cues],
        "active_cue_id": active_id or "",
    }


def load_cue_data(gui: "LightingDesignerWindow", data: dict):
    """Restore cues from project load dict."""
    cues = []
    for cd in data.get("cues", []):
        cues.append(SongCue.from_dict(cd))
    gui.project._song_cues = cues
    gui._active_cue_id = data.get("active_cue_id", "") or (cues[0].id if cues else "")


def ensure_cue_player(gui: "LightingDesignerWindow") -> CuePlayer:
    """Lazily create the CuePlayer on the gui instance."""
    if not hasattr(gui, '_cue_player') or gui._cue_player is None:
        gui._cue_player = CuePlayer(gui)
    return gui._cue_player
