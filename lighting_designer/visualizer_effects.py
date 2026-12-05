"""
Visualizer Effects — screen-rendered 2D visual effects for the Visualizer tab.

Each effect class implements `render(surface, width, height, t, params)` which
paints onto a QImage using QPainter.  The engine calls render() at ~30-60 fps.
"""

from __future__ import annotations
import math
import random
import colorsys
import threading
import time as _stdlib_time
import os as _os
from dataclasses import dataclass, field
from typing import Optional

# Eagerly import pyaudiowpatch at module level so the reference survives
# the entire process lifetime.  Lazy import inside threads was failing on
# app restart because Python shutdown cleanup + PortAudio Pa_Terminate()
# in __del__ was poisoning the C extension import cache.
try:
    import pyaudiowpatch as _pyaudiowpatch_mod
    # Also eagerly create ONE PyAudio instance that lives forever.
    # Prevents Pa_Terminate() from being called during object destruction.
    _pyaudiowpatch_pa = _pyaudiowpatch_mod.PyAudio()
except Exception as _paw_err:
    _pyaudiowpatch_mod = None
    _pyaudiowpatch_pa = None
    # Write diagnostic since _beat_diag isn't defined yet
    try:
        import traceback as _tb
        _err_path = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', 'beat_diag.log')
        with open(_err_path, 'a', encoding='utf-8') as _ef:
            _ef.write(f"[{_stdlib_time.strftime('%H:%M:%S')}] pyaudiowpatch module-level import FAILED: {_paw_err}\n")
            _ef.write(f"  traceback: {_tb.format_exc()}\n")
    except Exception:
        pass

# Beat-detection diagnostic log (file-based so it works even when console is hidden)
_BEAT_DIAG_PATH = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), '..', 'beat_diag.log')
_beat_diag_lock = threading.Lock()
def _beat_diag(msg: str):
    """Append a timestamped diagnostic line to beat_diag.log."""
    try:
        ts = _stdlib_time.strftime('%H:%M:%S')
        with _beat_diag_lock:
            with open(_BEAT_DIAG_PATH, 'a', encoding='utf-8') as f:
                f.write(f"[{ts}] {msg}\n")
    except Exception:
        pass


# ---------------------------------------------------------------------------
#  Microphone Beat Detector (singleton)
# ---------------------------------------------------------------------------

class MicBeatDetector:
    """Lightweight singleton that captures audio via the system microphone
    **or** system-audio loopback (WASAPI) and performs real-time energy /
    beat detection.

    Audio source is controlled by ``set_source("microphone")`` or
    ``set_source("system_audio")``.  Effects call ``MicBeatDetector.get()``
    to obtain the shared instance.  The stream starts lazily on first
    access and stops when ``shutdown()`` is called.

    Exposed state (all thread-safe reads):
      * ``energy``       – current RMS energy  0..1
      * ``bass_energy``  – low-freq band energy 0..1
      * ``mid_energy``   – mid-freq band energy 0..1
      * ``treble_energy``– high-freq band energy 0..1
      * ``is_beat``      – True for ~0.08 s after a beat is detected
      * ``beat_intensity``– strength of the most recent beat 0..1
      * ``beat_count``   – int, increments on each detected beat
      * ``source``       – ``"microphone"`` or ``"system_audio"``
    """

    _instance: MicBeatDetector | None = None
    _lock = threading.Lock()
    _requested_source: str = "microphone"  # class-level default
    _preferred_device: str = ""  # empty = system default; otherwise device name substring

    # Class-level singletons for pyaudiowpatch — survive instance destruction
    _pa_module = None      # cached pyaudiowpatch module reference
    _pa_instance = None    # cached PyAudio() instance (never terminated)
    _pa_loopback_dev = None  # cached loopback device info dict

    # ---- public singleton access -------------------------------------------
    @classmethod
    def get(cls, _key=None, _default=None) -> MicBeatDetector:
        """Return (and lazily create) the shared detector.

        Also auto-restarts the loopback thread if it died unexpectedly.

        Dual-purpose: when called as ``MicBeatDetector.get()`` (no args)
        it returns the singleton instance.  When called on an **instance**
        as ``bd.get('energy', 0.0)`` (dict-like access pattern that older
        effects may use), it transparently returns ``getattr(instance, key,
        default)`` so both access styles work without crashing.
        """
        if cls._instance is None:
            with cls._lock:
                if cls._instance is None:
                    cls._instance = cls(cls._requested_source)
        inst = cls._instance
        if inst is not None:
            inst._ensure_alive()
        # Dict-like access: bd.get('energy', 0.0)  →  getattr(inst, 'energy', 0.0)
        if _key is not None:
            return getattr(inst, _key, _default) if inst is not None else _default
        return inst

    @classmethod
    def set_source(cls, source: str):
        """Switch audio source.  Restarts the detector eagerly.

        *source* must be ``"microphone"``, ``"system_audio"``, or ``"off"``.
        When ``"off"`` the detector is shut down and all energy/beat values
        stay at zero so effects run without audio reactivity.

        **No-op** when the source hasn't changed and the current instance is
        alive, so repeated calls (e.g. from tab rebuild) are harmless.
        """
        source = source if source in ("microphone", "system_audio", "off") else "microphone"

        # Fast path: if source is unchanged and instance is alive, do nothing.
        # This prevents tab rebuilds / duplicate calls from killing a working
        # capture thread (pyaudiowpatch cannot survive re-import after the
        # PortAudio shared library has been unloaded).
        with cls._lock:
            inst = cls._instance
        if inst is not None and inst.source == source and inst._running:
            _beat_diag(f"set_source({source!r}) no-op — already running")
            return

        _beat_diag(f"set_source({source!r}) called")
        cls._requested_source = source
        with cls._lock:
            old = cls._instance
            cls._instance = None
        # Stop old instance outside the lock to avoid holding it during join
        if old is not None:
            old._stop()
        if source == "off":
            # Create a dormant instance with zeroed state — no threads started
            with cls._lock:
                inst = object.__new__(cls)
                inst.energy = 0.0
                inst.bass_energy = 0.0
                inst.mid_energy = 0.0
                inst.treble_energy = 0.0
                inst.is_beat = False
                inst.beat_intensity = 0.0
                inst.beat_count = 0
                inst.source = "off"
                inst._stream = None
                inst._running = False
                inst._avg_energy = 0.0
                inst._beat_clock = 0.0
                inst._sd = None
                inst._np = None
                inst._sr = 22050
                inst._blocksize = 1024
                inst._available = True   # report as available so no warnings
                inst._loopback_thread = None
                inst._last_data_time = 0.0
                inst._restart_count = 0
                cls._instance = inst
            return
        # Eagerly create the new instance so it starts capturing immediately
        cls.get()

    @classmethod
    def set_device(cls, device_name: str):
        """Set preferred audio output device for beat detection.

        *device_name* is matched as a case-insensitive substring against
        available WASAPI loopback device names.  Pass ``""`` to use the
        system default.  Restarts the detector if the source is
        ``system_audio`` and the device actually changed.
        """
        device_name = device_name or ""
        if device_name == cls._preferred_device:
            return  # no change
        _beat_diag(f"set_device({device_name!r}) called")
        cls._preferred_device = device_name
        # Invalidate cached loopback device so next start re-selects
        cls._pa_loopback_dev = None
        # Restart if currently running system_audio
        with cls._lock:
            inst = cls._instance
        if inst is not None and inst.source == "system_audio" and inst._running:
            _beat_diag("set_device → restarting system_audio")
            cls.set_source("system_audio")  # force restart

    @staticmethod
    def list_output_devices() -> list[tuple[str, str]]:
        """Return a list of ``(display_name, device_name)`` tuples for
        available audio output (render) devices.

        The first entry is always ``("System Default", "")``.
        Uses pyaudiowpatch when available, falls back to soundcard.
        """
        devices: list[tuple[str, str]] = [("System Default", "")]
        seen: set[str] = set()
        # --- Try pyaudiowpatch (best coverage) ---
        try:
            pa = _pyaudiowpatch_pa
            _pyaudio = _pyaudiowpatch_mod
            if pa is not None and _pyaudio is not None:
                wasapi_info = pa.get_host_api_info_by_type(_pyaudio.paWASAPI)
                for i in range(pa.get_device_count()):
                    dev = pa.get_device_info_by_index(i)
                    if dev['hostApi'] != wasapi_info['index']:
                        continue
                    if dev.get('isLoopbackDevice', False):
                        raw_name = dev.get('name', f'Device {i}')
                        # Strip the " [Loopback]" suffix for display
                        display = raw_name.replace(' [Loopback]', '')
                        if display not in seen:
                            seen.add(display)
                            devices.append((display, raw_name))
        except Exception:
            pass
        # --- Fallback: soundcard ---
        if len(devices) <= 1:
            try:
                import soundcard as _sc
                for spk in _sc.all_speakers():
                    name = spk.name
                    if name and name not in seen:
                        seen.add(name)
                        devices.append((name, name))
            except Exception:
                pass
        return devices

    @classmethod
    def shutdown(cls):
        with cls._lock:
            if cls._instance is not None:
                cls._instance._stop()
                cls._instance = None

    # ---- construction (private) -------------------------------------------
    def __init__(self, source: str = "microphone"):
        self.energy: float = 0.0
        self.bass_energy: float = 0.0
        self.mid_energy: float = 0.0
        self.treble_energy: float = 0.0
        self.is_beat: bool = False
        self.beat_intensity: float = 0.0
        self.beat_count: int = 0
        self.source: str = source

        self._stream = None
        self._running = False
        self._avg_energy: float = 0.0
        self._beat_clock: float = 0.0  # time of last beat
        self._sd = None  # lazy sounddevice
        self._np = None  # lazy numpy
        self._sr = 22050
        self._blocksize = 1024
        self._available = False  # True after successful start
        self._loopback_thread = None
        self._last_data_time: float = 0.0  # monotonic time of last audio data
        self._restart_count: int = 0  # how many times we auto-restarted

        self._start()

    # ---- internals ---------------------------------------------------------
    def _start(self):
        _beat_diag(f"_start() source={self.source}")
        try:
            import numpy as np
            self._np = np
        except ImportError:
            _beat_diag("_start() FAILED: no numpy")
            return  # no numpy – energy stays at 0

        if self.source == "system_audio":
            _beat_diag("_start() → _start_loopback()")
            self._start_loopback()
        else:
            _beat_diag("_start() → _start_mic()")
            self._start_mic()

    def _start_mic(self):
        """Start microphone capture via sounddevice."""
        try:
            import sounddevice as sd
            self._sd = sd
        except ImportError:
            return

        try:
            self._stream = sd.InputStream(
                samplerate=self._sr,
                blocksize=self._blocksize,
                channels=1,
                dtype='float32',
                callback=self._audio_cb,
            )
            self._stream.start()
            self._running = True
            self._available = True
        except Exception:
            self._stream = None

    def _ensure_alive(self):
        """Auto-restart loopback thread if it died or is delivering stale data.

        This is called from every render frame via .get(), so we throttle
        the actual check to once every ~2 seconds to avoid overhead.
        """
        # Throttle: only do the real check every 2 s
        now_mono = _stdlib_time.monotonic()
        if not hasattr(self, '_last_alive_check'):
            self._last_alive_check = 0.0
        if (now_mono - self._last_alive_check) < 2.0:
            return
        self._last_alive_check = now_mono

        # --- Mic stream health check ---
        if self.source not in ("system_audio",):
            if self._stream is not None and self._running:
                try:
                    stale = False
                    if not self._stream.active:
                        stale = True
                    elif self._last_data_time > 0:
                        idle_sec = now_mono - self._last_data_time
                        if idle_sec > 10.0:
                            stale = True
                    if stale:
                        print("[MicBeatDetector] Mic stream stale/inactive — restarting")
                        self._stop()
                        self._start_mic()
                except Exception:
                    pass
            return
        need_restart = False
        if self._loopback_thread is not None and self._loopback_thread.is_alive():
            # Thread alive — check if data is stale for > 5 seconds
            if self._last_data_time > 0:
                stale_sec = _stdlib_time.monotonic() - self._last_data_time
                if stale_sec > 5.0:
                    print(f"[MicBeatDetector] System audio data stale for {stale_sec:.1f}s — forcing restart")
                    self._running = False
                    self._loopback_thread.join(timeout=1.0)
                    need_restart = True
                else:
                    return  # thread alive and recently produced data
            else:
                # Thread alive but no data yet — give it time to start
                return
        else:
            # Thread is dead
            if self._running:
                return  # still starting up
            need_restart = True
        if need_restart and self._restart_count < 20:
            self._restart_count += 1
            print(f"[MicBeatDetector] Auto-restarting system audio (attempt {self._restart_count})")
            _stdlib_time.sleep(0.3)
            self._last_data_time = 0.0
            self._start_loopback()

    def _start_loopback(self):
        """Start system-audio capture.  Tries WASAPI meter first (reliable),
        falls back to soundcard loopback for richer FFT data."""
        self._running = True
        self._loopback_thread = threading.Thread(
            target=self._system_audio_worker, daemon=True
        )
        self._loopback_thread.start()

    # ---- WASAPI Audio Meter (primary — always works) ----------------------

    @staticmethod
    def _init_wasapi_meter():
        """Create an IAudioMeterInformation COM object for the default
        audio render endpoint.  Returns the meter or None on failure.

        This reads the same peak-level values Windows shows in Volume Mixer
        and works regardless of exclusive-mode apps or device sharing state.
        """
        try:
            import comtypes
            from comtypes import GUID, HRESULT, COMMETHOD
            import ctypes

            # --- COM interface definitions (inline, minimal) ---------------
            class _IAudioMeterInfo(comtypes.IUnknown):
                _iid_ = GUID('{C02216F6-8C67-4B5B-9D00-D008E73E0064}')
            _IAudioMeterInfo._methods_ = [
                COMMETHOD([], HRESULT, 'GetPeakValue',
                    (['out', 'retval'], ctypes.POINTER(ctypes.c_float), 'pfPeak')),
                COMMETHOD([], HRESULT, 'GetMeteringChannelCount',
                    (['out', 'retval'], ctypes.POINTER(ctypes.c_uint32), 'pnChannelCount')),
            ]

            class _IMMDevice(comtypes.IUnknown):
                _iid_ = GUID('{D666063F-1587-4E43-81F1-B948E807363F}')
            _IMMDevice._methods_ = [
                COMMETHOD([], HRESULT, 'Activate',
                    (['in'], ctypes.POINTER(GUID), 'iid'),
                    (['in'], ctypes.c_uint32, 'dwClsCtx'),
                    (['in'], ctypes.POINTER(ctypes.c_byte), 'pActivationParams'),
                    (['out', 'retval'], ctypes.POINTER(ctypes.POINTER(comtypes.IUnknown)), 'ppInterface')),
                COMMETHOD([], HRESULT, 'OpenPropertyStore',
                    (['in'], ctypes.c_uint32, 'stgmAccess'),
                    (['out', 'retval'], ctypes.POINTER(ctypes.POINTER(comtypes.IUnknown)), 'ppProperties')),
                COMMETHOD([], HRESULT, 'GetId',
                    (['out', 'retval'], ctypes.POINTER(ctypes.c_wchar_p), 'ppstrId')),
                COMMETHOD([], HRESULT, 'GetState',
                    (['out', 'retval'], ctypes.POINTER(ctypes.c_uint32), 'pdwState')),
            ]

            class _IMMDeviceEnum(comtypes.IUnknown):
                _iid_ = GUID('{A95664D2-9614-4F35-A746-DE8DB63617E6}')
            _IMMDeviceEnum._methods_ = [
                COMMETHOD([], HRESULT, 'EnumAudioEndpoints',
                    (['in'], ctypes.c_uint32, 'dataFlow'),
                    (['in'], ctypes.c_uint32, 'dwStateMask'),
                    (['out', 'retval'], ctypes.POINTER(ctypes.POINTER(comtypes.IUnknown)), 'ppDevices')),
                COMMETHOD([], HRESULT, 'GetDefaultAudioEndpoint',
                    (['in'], ctypes.c_uint32, 'dataFlow'),
                    (['in'], ctypes.c_uint32, 'role'),
                    (['out', 'retval'], ctypes.POINTER(ctypes.POINTER(_IMMDevice)), 'ppEndpoint')),
            ]

            CLSID_MMDeviceEnumerator = GUID('{BCDE0395-E52F-467C-8E3D-C4579291692E}')
            CLSCTX_ALL = 0x17

            enumerator = comtypes.CoCreateInstance(
                CLSID_MMDeviceEnumerator, _IMMDeviceEnum,
                comtypes.CLSCTX_INPROC_SERVER,
            )
            device = enumerator.GetDefaultAudioEndpoint(0, 0)      # eRender, eConsole
            raw = device.Activate(
                ctypes.byref(_IAudioMeterInfo._iid_), CLSCTX_ALL, None,
            )
            meter = raw.QueryInterface(_IAudioMeterInfo)
            # Smoke-test
            _ = meter.GetPeakValue()
            return meter
        except Exception as exc:
            print(f"[MicBeatDetector] WASAPI meter init failed: {exc}")
            return None

    def _wasapi_meter_loop(self, meter):
        """Poll IAudioMeterInformation at ~50 Hz and derive beat/energy.

        Uses adaptive gain normalization so quiet and loud tracks produce
        comparable energy / beat values without manual tuning.
        Enhanced onset-detection with variance-aware adaptive threshold
        and derivative-based transient detection for tighter beat response.
        """
        np = self._np
        peak_ring = []           # rolling window of recent peak values
        RING_MAX = 50            # ~1 s at 50 Hz — longer window for better stats
        consecutive_zeros = 0    # zero-data bailout counter
        ZERO_BAILOUT = 150       # ~3 seconds at 50 Hz — bail if no audio data
        print("[MicBeatDetector] WASAPI meter loop running")
        self._available = True

        # --- adaptive gain state ---
        ag_peak_max = 0.01       # running max of recent peaks (floor > 0)
        AG_ATTACK  = 0.05        # how fast gain rises  (fast)
        AG_RELEASE = 0.998       # how slowly gain drops (slow decay)

        # --- enhanced beat detection state ---
        avg_energy = 0.0
        avg_variance = 0.0       # running variance of peak values
        prev_peak = 0.0          # for onset (derivative) detection
        prev_prev_peak = 0.0     # for second-derivative (jerk) detection
        beat_history = []         # timestamps of recent beats (for BPM estimation)
        BEAT_HIST_MAX = 16

        while self._running:
            try:
                raw_peak = float(meter.GetPeakValue())
                self._last_data_time = _stdlib_time.monotonic()

                # --- zero-data bailout: if meter returns silence too long, try fallback ---
                if raw_peak < 1e-7:
                    consecutive_zeros += 1
                    if consecutive_zeros == ZERO_BAILOUT:
                        print(f"[MicBeatDetector] WASAPI meter returned {ZERO_BAILOUT} consecutive zeros — bailing out")
                        break
                else:
                    consecutive_zeros = 0

                # --- adaptive gain: normalise peak to 0..1 range ---
                if raw_peak > ag_peak_max:
                    ag_peak_max = ag_peak_max * (1 - AG_ATTACK) + raw_peak * AG_ATTACK
                else:
                    ag_peak_max *= AG_RELEASE
                ag_peak_max = max(ag_peak_max, 0.005)  # hard floor
                peak = min(1.0, raw_peak / ag_peak_max)

                # --- energy from normalised peak ---
                self.energy = min(1.0, peak * 5.0)

                # --- build rolling history for band estimation ---
                peak_ring.append(peak)
                if len(peak_ring) > RING_MAX:
                    peak_ring.pop(0)

                if np is not None and len(peak_ring) >= 4:
                    arr = np.array(peak_ring[-RING_MAX:], dtype=np.float32)
                    self.bass_energy = min(1.0, float(np.mean(arr[-6:])) * 6.0)
                    d1 = np.abs(np.diff(arr[-10:]))
                    self.mid_energy = min(1.0, float(np.mean(d1)) * 16.0) if len(d1) else 0.0
                    if len(arr) >= 6:
                        d2 = np.abs(np.diff(np.diff(arr[-12:])))
                        self.treble_energy = min(1.0, float(np.mean(d2)) * 28.0) if len(d2) else 0.0

                # --- improved beat detection ---
                # WASAPI meter gives a single smoothed peak value at 50Hz.
                # Onset/jerk derivatives are small for this data, so use a
                # simple adaptive-threshold approach with asymmetric tracking
                # and a variance-aware multiplier for reliable detection.

                # 1) Asymmetric adaptive average (fast rise, slow decay)
                alpha_up = 0.78    # fast attack — track rising energy quickly
                alpha_dn = 0.94    # slow release — smooth baseline
                if peak > avg_energy:
                    avg_energy = avg_energy * alpha_up + peak * (1 - alpha_up)
                else:
                    avg_energy = avg_energy * alpha_dn + peak * (1 - alpha_dn)

                # 2) Track variance to adapt sensitivity to music dynamics
                deviation = (peak - avg_energy) ** 2
                avg_variance = avg_variance * 0.95 + deviation * 0.05
                std_dev = max(avg_variance ** 0.5, 0.005)

                # 3) Onset (first derivative) — bonus for rising energy
                onset = max(0.0, peak - prev_peak)
                prev_prev_peak = prev_peak
                prev_peak = peak

                # 4) Adaptive threshold: based on running average with
                #    variance-aware multiplier. Lower multiplier for steady
                #    music, higher for chaotic audio.
                multiplier = 1.25 + std_dev * 1.5   # ~1.25–1.5 typical
                threshold = avg_energy * multiplier + 0.003
                # Onset bonus lowers the effective threshold for transients
                effective_peak = peak + onset * 2.0

                # 5) Lower threshold if no beat detected recently
                now = _stdlib_time.monotonic()
                since_last = now - self._beat_clock
                if since_last > 0.6:
                    threshold *= 0.85  # more sensitive after drought

                # 6) Minimum gap between beats (allows up to ~240 BPM)
                min_gap = 0.12
                if effective_peak > threshold and since_last > min_gap:
                    self._beat_clock = now
                    self.is_beat = True
                    self.beat_intensity = min(1.0, effective_peak / max(threshold, 0.001))
                    self.beat_count += 1
                    beat_history.append(now)
                    if len(beat_history) > BEAT_HIST_MAX:
                        beat_history.pop(0)
                elif since_last > 0.08:
                    self.is_beat = False

                _stdlib_time.sleep(0.02)        # ~50 Hz
            except Exception as exc:
                print(f"[MicBeatDetector] Meter read error: {exc}")
                _stdlib_time.sleep(0.1)
                break  # triggers auto-restart via _ensure_alive

    # ---- soundcard loopback (fallback for richer FFT data) ----------------

    def _soundcard_loopback_loop(self):
        """Capture via soundcard WASAPI loopback — used only as fallback."""
        np = self._np
        try:
            import soundcard as _sc
            if not hasattr(np, 'fromstring'):
                np.fromstring = lambda data, *a, **kw: np.frombuffer(
                    bytes(data) if not isinstance(data, (bytes, bytearray)) else data,
                    *a, **kw
                )
        except Exception as e:
            print(f"[MicBeatDetector] soundcard not available: {e}")
            return

        try:
            pref = type(self)._preferred_device.lower().strip()
            speakers = _sc.default_speaker()
            loopback = None

            # If user selected a preferred device, try to match it first
            if pref:
                for m in _sc.all_microphones(include_loopback=True):
                    if m.isloopback and pref in m.name.lower():
                        loopback = m
                        _beat_diag(f"soundcard: matched preferred device '{m.name}'")
                        break

            # Fall back to default speaker loopback
            if loopback is None:
                try:
                    loopback = _sc.get_microphone(
                        id=str(speakers.name), include_loopback=True
                    )
                except Exception:
                    pass
            if loopback is None:
                for m in _sc.all_microphones(include_loopback=True):
                    if m.isloopback:
                        loopback = m
                        break
            if loopback is None:
                print("[MicBeatDetector] No loopback device found for fallback")
                return

            _beat_diag(f"Soundcard loopback starting: {loopback.name}")
            print(f"[MicBeatDetector] Soundcard loopback started: {loopback.name}")
            consecutive_errors = 0
            consecutive_zeros = 0
            _frame_count = 0
            _diag_time = _stdlib_time.monotonic()
            with loopback.recorder(
                samplerate=self._sr, channels=1, blocksize=self._blocksize
            ) as recorder:
                self._available = True
                while self._running:
                    try:
                        data = recorder.record(numframes=self._blocksize)
                        samples = data[:, 0]
                        peak = float(np.max(np.abs(samples)))
                        _frame_count += 1
                        # Periodic diagnostic (every ~5 seconds)
                        _now_diag = _stdlib_time.monotonic()
                        if _now_diag - _diag_time > 5.0:
                            _diag_msg = f"LOOPBACK frames={_frame_count} peak={peak:.6f} energy={self.energy:.3f} beats={self.beat_count} zeros={consecutive_zeros}"
                            print(f"[MicBeatDetector] {_diag_msg}")
                            _beat_diag(_diag_msg)
                            _diag_time = _now_diag
                        if peak < 1e-10:
                            consecutive_zeros += 1
                            if consecutive_zeros > 400:
                                print("[MicBeatDetector] Soundcard loopback: too many zero blocks")
                                break
                        else:
                            consecutive_zeros = 0
                        self._process_audio(samples)
                        consecutive_errors = 0
                    except Exception as exc:
                        consecutive_errors += 1
                        if consecutive_errors <= 3:
                            print(f"[MicBeatDetector] soundcard record error: {exc}")
                        if consecutive_errors > 50:
                            break
                        _stdlib_time.sleep(0.05)
        except Exception as exc:
            print(f"[MicBeatDetector] Soundcard loopback failed: {exc}")

    # ---- pyaudiowpatch WASAPI loopback (best: real PCM via WASAPI) -------

    def _pyaudiowpatch_loopback_loop(self):
        """Capture system audio via pyaudiowpatch WASAPI loopback.

        pyaudiowpatch is a PyAudio fork that exposes true WASAPI loopback
        devices.  It works on hardware where sounddevice / soundcard fail
        (e.g. Qualcomm ARM64 audio adapters).
        """
        np = self._np
        cls = type(self)

        # Use the module-level import (done once at file load time).
        if _pyaudiowpatch_mod is None:
            _beat_diag("pyaudiowpatch not available (not installed)")
            return
        _pyaudio = _pyaudiowpatch_mod

        stream = None
        try:
            import struct as _struct

            # Use the module-level PyAudio instance (created once at import
            # time and kept alive forever — no Pa_Terminate() ever runs).
            pa = _pyaudiowpatch_pa
            if pa is None:
                _beat_diag("pyaudiowpatch: module-level PyAudio instance is None")
                return

            # --- Find (or reuse cached) WASAPI loopback device ------------
            if cls._pa_loopback_dev is None:
                pref = cls._preferred_device.lower().strip()
                wasapi_info = pa.get_host_api_info_by_type(_pyaudio.paWASAPI)
                first_loopback = None
                for i in range(pa.get_device_count()):
                    dev = pa.get_device_info_by_index(i)
                    if dev['hostApi'] != wasapi_info['index']:
                        continue
                    if not dev.get('isLoopbackDevice', False):
                        continue
                    if first_loopback is None:
                        first_loopback = dev
                    if pref and pref in dev.get('name', '').lower():
                        cls._pa_loopback_dev = dev
                        _beat_diag(f"pyaudiowpatch: matched preferred device '{dev['name']}'")
                        break
                if cls._pa_loopback_dev is None:
                    cls._pa_loopback_dev = first_loopback  # fallback to first

            loopback_dev = cls._pa_loopback_dev
            if loopback_dev is None:
                _beat_diag("pyaudiowpatch: no WASAPI loopback device found")
                return

            channels = max(int(loopback_dev.get('maxInputChannels', 2)), 1)
            rate = int(loopback_dev['defaultSampleRate'])
            _beat_diag(f"pyaudiowpatch loopback starting: {loopback_dev['name']} ch={channels} rate={rate}")

            stream = pa.open(
                format=_pyaudio.paFloat32,
                channels=channels,
                rate=rate,
                input=True,
                input_device_index=loopback_dev['index'],
                frames_per_buffer=self._blocksize,
            )

            self._sr = rate          # match the device sample rate
            self._available = True
            consecutive_zeros = 0
            _frame_count = 0
            _diag_time = _stdlib_time.monotonic()

            while self._running:
                try:
                    raw = stream.read(self._blocksize, exception_on_overflow=False)
                    n_samples = len(raw) // 4
                    floats = _struct.unpack(f'{n_samples}f', raw)
                    # Down-mix to mono (take first channel if multi-channel)
                    if channels > 1:
                        mono = np.array(floats[::channels], dtype=np.float32)
                    else:
                        mono = np.array(floats, dtype=np.float32)

                    peak = float(np.max(np.abs(mono)))
                    _frame_count += 1

                    # Periodic diagnostic
                    _now = _stdlib_time.monotonic()
                    if _now - _diag_time > 5.0:
                        _msg = f"PAWPATCH frames={_frame_count} peak={peak:.6f} energy={self.energy:.3f} beats={self.beat_count} zeros={consecutive_zeros}"
                        print(f"[MicBeatDetector] {_msg}")
                        _beat_diag(_msg)
                        _diag_time = _now

                    if peak < 1e-10:
                        consecutive_zeros += 1
                        # Don't bail — pyaudiowpatch works; zeros just mean
                        # no system audio is playing right now.  Keep waiting.
                    else:
                        consecutive_zeros = 0

                    self._process_audio(mono)
                except Exception as exc:
                    _beat_diag(f"pyaudiowpatch read error: {exc}")
                    break

        except Exception as exc:
            _beat_diag(f"pyaudiowpatch loopback failed: {exc}")
        finally:
            if stream is not None:
                try:
                    stream.stop_stream()
                    stream.close()
                except Exception:
                    pass
            # NOTE: do NOT call pa.terminate() — it calls Pa_Terminate()
            # which unloads the PortAudio shared library, making any future
            # import of pyaudiowpatch fail with an ImportError.  The PyAudio
            # object will be garbage-collected naturally.

    # ---- combined worker --------------------------------------------------

    def _system_audio_worker(self):
        """Background thread: tries pyaudiowpatch WASAPI loopback first,
        then soundcard loopback, then WASAPI meter as last resort."""
        _com_inited = False
        try:
            import comtypes
            comtypes.CoInitialize()
            _com_inited = True
        except Exception:
            pass

        try:
            # --- Attempt 1: pyaudiowpatch WASAPI loopback (real PCM, most reliable) ---
            print("[MicBeatDetector] Trying pyaudiowpatch WASAPI loopback …")
            self._pyaudiowpatch_loopback_loop()
            if not self._running:
                return

            # --- Attempt 2: soundcard loopback (richer FFT data) ---
            print("[MicBeatDetector] Trying soundcard loopback for system audio …")
            self._soundcard_loopback_loop()
            if not self._running:
                return

            # --- Attempt 3: WASAPI Audio Meter (simplest but peak-only) ---
            meter = self._init_wasapi_meter()
            if meter is not None:
                print("[MicBeatDetector] Falling back to WASAPI meter")
                self._wasapi_meter_loop(meter)
                if not self._running:
                    return

            if self._running:
                print("[MicBeatDetector] All system audio capture methods exhausted")
        finally:
            self._running = False
            if _com_inited:
                try:
                    import comtypes
                    comtypes.CoUninitialize()
                except Exception:
                    pass

    def _stop(self):
        self._running = False
        if self._stream is not None:
            try:
                self._stream.stop()
                self._stream.close()
            except Exception:
                pass
            self._stream = None
        if self._loopback_thread is not None:
            # Wait long enough for pyaudiowpatch pa.terminate() to finish
            self._loopback_thread.join(timeout=2.0)
            self._loopback_thread = None

    def _audio_cb(self, indata, frames, time_info, status):
        """Called on the sounddevice audio thread – keep it fast."""
        try:
            if self._np is None or not self._running:
                return
            self._process_audio(indata[:, 0])
        except Exception:
            pass

    def _process_audio(self, samples):
        """Shared audio analysis for both mic and loopback paths.

        Includes adaptive gain normalization so the beat detector
        self-adjusts to quiet and loud tracks automatically.
        Enhanced with spectral-flux onset detection on the bass band
        and variance-aware adaptive thresholding for tighter beat response.
        """
        np = self._np
        if np is None:
            return
        self._last_data_time = _stdlib_time.monotonic()
        n = len(samples)

        # --- RMS energy (raw) ---
        raw_rms = float(np.sqrt(np.mean(samples ** 2)))

        # --- adaptive gain normalisation ---
        if not hasattr(self, '_ag_rms_max'):
            self._ag_rms_max = 0.01
        AG_ATTACK  = 0.08
        AG_RELEASE = 0.998
        if raw_rms > self._ag_rms_max:
            self._ag_rms_max = self._ag_rms_max * (1 - AG_ATTACK) + raw_rms * AG_ATTACK
        else:
            self._ag_rms_max *= AG_RELEASE
        self._ag_rms_max = max(self._ag_rms_max, 0.003)
        rms = min(1.0, raw_rms / self._ag_rms_max)

        self.energy = min(1.0, rms * 5.0)

        # --- FFT band split (on normalised signal) + spectral flux ---
        bass_flux = 0.0
        try:
            gain = 1.0 / max(self._ag_rms_max, 0.003)
            fft = np.abs(np.fft.rfft(samples * min(gain, 200.0)))
            freq_bins = len(fft)
            bass_end = int(250 * freq_bins / (self._sr / 2))
            mid_end = int(2000 * freq_bins / (self._sr / 2))
            self.bass_energy = min(1.0, float(np.mean(fft[1:max(2, bass_end)])) * 0.15)
            self.mid_energy = min(1.0, float(np.mean(fft[bass_end:max(bass_end + 1, mid_end)])) * 0.15)
            self.treble_energy = min(1.0, float(np.mean(fft[mid_end:])) * 0.25)

            # Spectral flux on bass band — measures sudden energy increases
            bass_spectrum = fft[1:max(2, bass_end)]
            if not hasattr(self, '_prev_bass_spectrum'):
                self._prev_bass_spectrum = np.zeros_like(bass_spectrum)
            diff = bass_spectrum - self._prev_bass_spectrum
            bass_flux = float(np.sum(np.maximum(diff, 0.0)))  # half-wave rectified
            self._prev_bass_spectrum = bass_spectrum.copy()
        except Exception:
            pass

        # --- improved beat detection ---
        # Initialise per-instance state on first call
        if not hasattr(self, '_pa_avg_energy'):
            self._pa_avg_energy = 0.0
            self._pa_avg_variance = 0.0
            self._pa_prev_rms = 0.0
            self._pa_avg_bass_flux = 0.0

        # 1) Asymmetric adaptive average (fast attack, slow release)
        if rms > self._pa_avg_energy:
            self._pa_avg_energy = self._pa_avg_energy * 0.78 + rms * 0.22
        else:
            self._pa_avg_energy = self._pa_avg_energy * 0.94 + rms * 0.06

        # 2) Track variance for dynamic threshold
        deviation = (rms - self._pa_avg_energy) ** 2
        self._pa_avg_variance = self._pa_avg_variance * 0.95 + deviation * 0.05
        std_dev = max(self._pa_avg_variance ** 0.5, 0.005)

        # 3) Track bass flux average
        self._pa_avg_bass_flux = self._pa_avg_bass_flux * 0.90 + bass_flux * 0.10

        # 4) Onset (first derivative of RMS)
        onset = max(0.0, rms - self._pa_prev_rms)
        self._pa_prev_rms = rms

        # 5) Combined beat score: z-score + bass flux + onset
        beat_score = 0.0
        excess = rms - self._pa_avg_energy
        if excess > 0:
            beat_score += (excess / max(std_dev, 0.01)) * 0.4   # z-score
        # Bass flux contribution (most beats are bass-heavy)
        if self._pa_avg_bass_flux > 0:
            flux_ratio = bass_flux / max(self._pa_avg_bass_flux, 0.01)
            beat_score += max(0.0, flux_ratio - 1.0) * 0.8
        beat_score += onset * 3.5  # transient onset

        # 6) Adaptive threshold
        base_thresh = 0.9 + std_dev * 2.0
        now = _stdlib_time.monotonic()
        since_last = now - self._beat_clock
        if since_last > 0.8:
            base_thresh *= 0.80  # more sensitive after drought

        # 7) Trigger beat (min gap allows up to ~240 BPM)
        min_gap = 0.12
        if beat_score > base_thresh and since_last > min_gap:
            self._beat_clock = now
            self.is_beat = True
            self.beat_intensity = min(1.0, beat_score / max(base_thresh, 0.01))
            self.beat_count += 1
        elif since_last > 0.08:
            self.is_beat = False


@dataclass
class VisualEffectParams:
    """Parameters common to all visual effects."""
    colors: list[str] = field(default_factory=lambda: ["#ff0000", "#00ff00", "#0000ff"])
    speed: float = 1.0          # multiplier (1.0 = normal)
    intensity: float = 1.0      # 0.0–1.0 brightness
    direction: str = "forward"  # forward, reverse, bounce
    line_count: int = 5         # for line effects
    line_thickness: int = 4     # for line effects
    particle_count: int = 80    # for particle effects
    rounded: bool = False       # rounded vs straight lines
    density: float = 0.5        # general density param
    scale: float = 1.0          # zoom / scale factor
    custom: dict = field(default_factory=dict)  # effect-specific overrides
    silence_fade: bool = False  # fade to black after ~3 s of silence
    # Runtime-only: populated by engine before render, NOT serialized
    fixture_positions: list[dict] = field(default_factory=list)

    def to_dict(self) -> dict:
        return {
            'colors': list(self.colors),
            'speed': self.speed,
            'intensity': self.intensity,
            'direction': self.direction,
            'line_count': self.line_count,
            'line_thickness': self.line_thickness,
            'particle_count': self.particle_count,
            'rounded': self.rounded,
            'density': self.density,
            'scale': self.scale,
            'custom': dict(self.custom),
            'silence_fade': self.silence_fade,
        }

    @classmethod
    def from_dict(cls, data: dict) -> 'VisualEffectParams':
        return cls(
            colors=data.get('colors', ["#ff0000", "#00ff00", "#0000ff"]),
            speed=data.get('speed', 1.0),
            intensity=data.get('intensity', 1.0),
            direction=data.get('direction', 'forward'),
            line_count=data.get('line_count', 5),
            line_thickness=data.get('line_thickness', 4),
            particle_count=data.get('particle_count', 80),
            rounded=data.get('rounded', False),
            density=data.get('density', 0.5),
            scale=data.get('scale', 1.0),
            custom=data.get('custom', {}),
            silence_fade=data.get('silence_fade', False),
        )


def _hex_to_rgb(hex_color: str) -> tuple[int, int, int]:
    """Convert #rrggbb to (r, g, b)."""
    hex_color = hex_color.lstrip('#')
    if len(hex_color) != 6:
        return (255, 255, 255)
    return (int(hex_color[0:2], 16), int(hex_color[2:4], 16), int(hex_color[4:6], 16))


def _lerp_color(c1: tuple, c2: tuple, t: float) -> tuple[int, int, int]:
    """Linearly interpolate between two RGB tuples."""
    t = max(0.0, min(1.0, t))
    return (
        int(c1[0] + (c2[0] - c1[0]) * t),
        int(c1[1] + (c2[1] - c1[1]) * t),
        int(c1[2] + (c2[2] - c1[2]) * t),
    )


def _get_palette_color(colors: list[str], t: float) -> tuple[int, int, int]:
    """Get interpolated color from palette at position t (0.0–1.0)."""
    if not colors:
        return (255, 255, 255)
    if len(colors) == 1:
        return _hex_to_rgb(colors[0])
    t = t % 1.0
    idx = t * (len(colors))
    i = int(idx) % len(colors)
    j = (i + 1) % len(colors)
    frac = idx - int(idx)
    return _lerp_color(_hex_to_rgb(colors[i]), _hex_to_rgb(colors[j]), frac)


# ---------------------------------------------------------------------------
#  Base class
# ---------------------------------------------------------------------------

class BaseVisualEffect:
    """Base class for all visual effects."""
    name: str = "Base"
    description: str = ""

    def render(self, painter, width: int, height: int, t: float, params: VisualEffectParams):
        """Render one frame.  `painter` is a QPainter already begun on a QImage.
        `t` is elapsed seconds.  Override in subclasses."""
        pass


# ---------------------------------------------------------------------------
#  Gradient Sweep / Color Wash
# ---------------------------------------------------------------------------

class GradientSweepEffect(BaseVisualEffect):
    name = "Gradient Sweep"
    description = "Smooth color gradient that scrolls across the screen"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QLinearGradient, QColor, QBrush
        from PyQt6.QtCore import QPointF

        speed = params.speed * 0.3
        offset = (t * speed) % 1.0
        colors = params.colors if params.colors else ["#ff0000", "#00ff00", "#0000ff"]

        grad = QLinearGradient(QPointF(0, 0), QPointF(width, 0))
        n = len(colors)
        for i, c in enumerate(colors):
            pos = ((i / max(n - 1, 1)) + offset) % 1.0
            grad.setColorAt(pos, QColor(c))
        # Ensure coverage at endpoints
        grad.setColorAt(0.0, QColor(colors[int(offset * n) % n]))
        grad.setColorAt(1.0, QColor(colors[int((offset + 0.99) * n) % n]))

        painter.fillRect(0, 0, width, height, QBrush(grad))


# ---------------------------------------------------------------------------
#  Horizontal / Vertical Lines
# ---------------------------------------------------------------------------

class HorizontalLinesEffect(BaseVisualEffect):
    name = "Horizontal Lines"
    description = "Horizontal lines scrolling vertically with adjustable count, speed, colors"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen
        from PyQt6.QtCore import QLineF, QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        n = max(1, params.line_count)
        spacing = height / n
        speed = params.speed * 60.0
        offset = (t * speed) % spacing
        thickness = max(1, params.line_thickness)

        for i in range(-1, n + 2):
            y = i * spacing + offset
            if y < -thickness or y > height + thickness:
                continue
            color_t = (i / max(n, 1)) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)
            pen = QPen(QColor(r, g, b), thickness)
            if params.rounded:
                pen.setCapStyle(1)  # RoundCap
            painter.setPen(pen)
            painter.drawLine(QPointF(0, y), QPointF(width, y))


class VerticalLinesEffect(BaseVisualEffect):
    name = "Vertical Lines"
    description = "Vertical lines scrolling horizontally with adjustable count, speed, colors"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen
        from PyQt6.QtCore import QLineF, QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        n = max(1, params.line_count)
        spacing = width / n
        speed = params.speed * 60.0
        direction = -1.0 if params.direction == "reverse" else 1.0
        offset = (t * speed * direction) % spacing
        thickness = max(1, params.line_thickness)

        for i in range(-1, n + 2):
            x = i * spacing + offset
            if x < -thickness or x > width + thickness:
                continue
            color_t = (i / max(n, 1)) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)
            pen = QPen(QColor(r, g, b), thickness)
            if params.rounded:
                pen.setCapStyle(1)
            painter.setPen(pen)
            painter.drawLine(QPointF(x, 0), QPointF(x, height))


class DiagonalLinesEffect(BaseVisualEffect):
    name = "Diagonal Lines"
    description = "Diagonal lines sweeping across the screen"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        n = max(1, params.line_count)
        diag = math.hypot(width, height)
        spacing = diag / n
        speed = params.speed * 60.0
        direction = -1.0 if params.direction == "reverse" else 1.0
        offset = (t * speed * direction) % spacing
        thickness = max(1, params.line_thickness)
        angle = math.radians(45)

        for i in range(-n - 2, n + 4):
            base = i * spacing + offset
            r, g, b = _get_palette_color(params.colors, (i / max(n, 1)) % 1.0)
            pen = QPen(QColor(r, g, b), thickness)
            painter.setPen(pen)
            x0 = base - height * math.cos(angle)
            y0 = 0
            x1 = base + height * math.cos(angle)
            y1 = height
            painter.drawLine(QPointF(x0, y0), QPointF(x1, y1))


# ---------------------------------------------------------------------------
#  Particle Systems
# ---------------------------------------------------------------------------

class _Particle:
    __slots__ = ('x', 'y', 'vx', 'vy', 'life', 'max_life', 'size', 'color_idx')

    def __init__(self, x, y, vx, vy, life, size, color_idx=0):
        self.x = x
        self.y = y
        self.vx = vx
        self.vy = vy
        self.life = life
        self.max_life = life
        self.size = size
        self.color_idx = color_idx


class FireEffect(BaseVisualEffect):
    name = "Fire"
    description = "Rising fire particles"

    def __init__(self):
        super().__init__()
        self._particles: list[_Particle] = []
        self._last_t = 0.0
        self._initialized = False

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QBrush
        from PyQt6.QtCore import QRectF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        dt = t - self._last_t if self._initialized else 0.016
        self._last_t = t
        self._initialized = True
        dt = min(dt, 0.05)

        count = max(10, params.particle_count)
        speed = params.speed

        # Spawn new particles
        spawn_rate = count * 2.0 * speed
        spawn_count = int(spawn_rate * dt) + (1 if random.random() < (spawn_rate * dt) % 1 else 0)
        for _ in range(spawn_count):
            if len(self._particles) >= count * 3:
                break
            x = random.uniform(width * 0.1, width * 0.9)
            y = height + random.uniform(0, 10)
            vx = random.uniform(-30, 30) * speed
            vy = random.uniform(-120, -40) * speed
            life = random.uniform(1.0, 3.0)
            size = random.uniform(3, 12)
            ci = random.randint(0, max(len(params.colors) - 1, 0))
            self._particles.append(_Particle(x, y, vx, vy, life, size, ci))

        # Update & draw
        alive = []
        painter.setPen(QPen(QColor(0, 0, 0, 0)))
        for p in self._particles:
            p.life -= dt
            if p.life <= 0:
                continue
            p.x += p.vx * dt
            p.y += p.vy * dt
            p.vy -= 20 * dt  # slight upward acceleration
            alive.append(p)
            frac = p.life / p.max_life
            r, g, b = _get_palette_color(params.colors, 1.0 - frac)
            alpha = int(255 * frac * params.intensity)
            painter.setBrush(QBrush(QColor(r, g, b, alpha)))
            s = p.size * (0.5 + frac * 0.5)
            painter.drawEllipse(QRectF(p.x - s / 2, p.y - s / 2, s, s))
        self._particles = alive


class SparksEffect(BaseVisualEffect):
    name = "Sparks"
    description = "Bright sparks bursting outward"

    def __init__(self):
        super().__init__()
        self._particles: list[_Particle] = []
        self._last_t = 0.0
        self._initialized = False

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        dt = t - self._last_t if self._initialized else 0.016
        self._last_t = t
        self._initialized = True
        dt = min(dt, 0.05)

        count = max(10, params.particle_count)
        speed = params.speed

        # Spawn bursts
        spawn_count = int(count * 0.5 * speed * dt) + (1 if random.random() < 0.3 else 0)
        for _ in range(spawn_count):
            if len(self._particles) >= count * 4:
                break
            cx = random.uniform(width * 0.2, width * 0.8)
            cy = random.uniform(height * 0.2, height * 0.8)
            angle = random.uniform(0, 2 * math.pi)
            spd = random.uniform(80, 250) * speed
            vx = math.cos(angle) * spd
            vy = math.sin(angle) * spd
            life = random.uniform(0.3, 1.2)
            ci = random.randint(0, max(len(params.colors) - 1, 0))
            self._particles.append(_Particle(cx, cy, vx, vy, life, 2, ci))

        alive = []
        for p in self._particles:
            p.life -= dt
            if p.life <= 0:
                continue
            p.x += p.vx * dt
            p.y += p.vy * dt
            p.vy += 150 * dt  # gravity
            alive.append(p)
            frac = p.life / p.max_life
            r, g, b = _hex_to_rgb(params.colors[p.color_idx % len(params.colors)] if params.colors else "#ffffff")
            alpha = int(255 * frac * params.intensity)
            pen = QPen(QColor(r, g, b, alpha), max(1, int(3 * frac)))
            painter.setPen(pen)
            painter.drawPoint(QPointF(p.x, p.y))
            # streak
            painter.drawLine(QPointF(p.x, p.y), QPointF(p.x - p.vx * dt * 2, p.y - p.vy * dt * 2))
        self._particles = alive


class SnowEffect(BaseVisualEffect):
    name = "Snow"
    description = "Falling snowflakes"

    def __init__(self):
        super().__init__()
        self._particles: list[_Particle] = []
        self._last_t = 0.0
        self._initialized = False

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QBrush
        from PyQt6.QtCore import QRectF

        painter.fillRect(0, 0, width, height, QColor(5, 5, 20))
        dt = t - self._last_t if self._initialized else 0.016
        self._last_t = t
        self._initialized = True
        dt = min(dt, 0.05)

        count = max(20, params.particle_count)
        speed = params.speed

        # Spawn
        spawn_rate = count * 1.5 * speed
        spawn_count = int(spawn_rate * dt) + (1 if random.random() < (spawn_rate * dt) % 1 else 0)
        for _ in range(spawn_count):
            if len(self._particles) >= count * 3:
                break
            x = random.uniform(-10, width + 10)
            y = -random.uniform(5, 20)
            vx = random.uniform(-20, 20)
            vy = random.uniform(30, 80) * speed
            life = (height + 40) / max(vy, 1)
            size = random.uniform(2, 7)
            self._particles.append(_Particle(x, y, vx, vy, life, size))

        alive = []
        painter.setPen(QPen(QColor(0, 0, 0, 0)))
        for p in self._particles:
            p.life -= dt
            if p.life <= 0 or p.y > height + 20:
                continue
            p.x += (p.vx + math.sin(t * 2 + p.x * 0.01) * 15) * dt
            p.y += p.vy * dt
            alive.append(p)
            alpha = int(200 * params.intensity)
            painter.setBrush(QBrush(QColor(230, 235, 255, alpha)))
            s = p.size
            painter.drawEllipse(QRectF(p.x - s / 2, p.y - s / 2, s, s))
        self._particles = alive


# ---------------------------------------------------------------------------
#  Plasma / Lava Lamp
# ---------------------------------------------------------------------------

class PlasmaEffect(BaseVisualEffect):
    name = "Plasma"
    description = "Classic plasma / lava lamp blobs"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QImage
        from PyQt6.QtCore import Qt
        import numpy as np

        # Render at lower resolution for performance, then scale up
        scale = max(1, int(4 / max(params.scale, 0.1)))
        sw = max(4, width // scale)
        sh = max(4, height // scale)
        speed = params.speed * 0.5

        # Vectorised plasma computation using numpy
        xs = np.linspace(0, 4.0, sw, dtype=np.float32)
        ys = np.linspace(0, 4.0, sh, dtype=np.float32)
        nx, ny = np.meshgrid(xs, ys)  # shape (sh, sw)

        v1 = np.sin(nx * 2.0 + t * speed)
        v2 = np.sin(ny * 3.0 - t * speed * 0.7)
        v3 = np.sin((nx + ny + t * speed * 0.5) * 1.5)
        v4 = np.sin(np.sqrt((nx - 2) ** 2 + (ny - 2) ** 2 + 1) + t * speed)
        v = (v1 + v2 + v3 + v4) / 4.0  # -1..1
        ct = (v + 1.0) / 2.0            # 0..1

        # Map ct through the palette
        colors = params.colors if params.colors else ["#ff0000", "#00ff00", "#0000ff"]
        n_colors = len(colors)
        bright = params.intensity
        rgb_array = np.zeros((sh, sw, 3), dtype=np.uint8)
        for i, c in enumerate(colors):
            r0, g0, b0 = _hex_to_rgb(c)
            j = (i + 1) % n_colors
            r1, g1, b1 = _hex_to_rgb(colors[j])
            lo = i / n_colors
            hi = (i + 1) / n_colors
            mask = (ct >= lo) & (ct < hi) if i < n_colors - 1 else (ct >= lo)
            frac = np.clip((ct - lo) / max(hi - lo, 1e-9), 0, 1)
            rgb_array[mask, 0] = np.clip((r0 + (r1 - r0) * frac[mask]) * bright, 0, 255).astype(np.uint8)
            rgb_array[mask, 1] = np.clip((g0 + (g1 - g0) * frac[mask]) * bright, 0, 255).astype(np.uint8)
            rgb_array[mask, 2] = np.clip((b0 + (b1 - b0) * frac[mask]) * bright, 0, 255).astype(np.uint8)

        # Build QImage from numpy array (RGB888)
        img = QImage(rgb_array.data, sw, sh, sw * 3,
                     QImage.Format.Format_RGB888).copy()

        # Scale up to fill canvas
        scaled = img.scaled(width, height, Qt.AspectRatioMode.IgnoreAspectRatio,
                            Qt.TransformationMode.SmoothTransformation)
        painter.drawImage(0, 0, scaled)


# ---------------------------------------------------------------------------
#  Tunnel / Warp Speed
# ---------------------------------------------------------------------------

class TunnelEffect(BaseVisualEffect):
    name = "Tunnel"
    description = "Warp speed tunnel effect"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        cx = width / 2
        cy = height / 2
        speed = params.speed * 2.0
        n_rings = 20
        n_segments = 24
        max_radius = math.hypot(cx, cy) * 1.3

        for ring in range(n_rings):
            phase = (ring / n_rings + t * speed * 0.3) % 1.0
            radius = phase * max_radius
            if radius < 5:
                continue
            alpha = int(255 * (1.0 - phase) * params.intensity)
            r, g, b = _get_palette_color(params.colors, phase)
            pen = QPen(QColor(r, g, b, max(0, min(255, alpha))), max(1, int(params.line_thickness * (1.0 - phase))))
            painter.setPen(pen)

            points = []
            for seg in range(n_segments + 1):
                angle = seg / n_segments * 2 * math.pi
                wobble = 1.0 + 0.1 * math.sin(angle * 3 + t * 2)
                px = cx + math.cos(angle) * radius * wobble
                py = cy + math.sin(angle) * radius * wobble
                points.append(QPointF(px, py))

            for i in range(len(points) - 1):
                painter.drawLine(points[i], points[i + 1])


# ---------------------------------------------------------------------------
#  Strobe / Flash Patterns
# ---------------------------------------------------------------------------

class StrobeFlashEffect(BaseVisualEffect):
    name = "Strobe Flash"
    description = "Full-screen strobe flash patterns"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor

        speed = max(0.1, params.speed) * 8.0  # flashes per second
        phase = (t * speed) % 1.0
        duty = params.density  # 0.0–1.0 = proportion of time "on"

        if phase < duty:
            # ON — pick color from palette
            color_t = (t * params.speed * 0.5) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)
            bright = params.intensity
            painter.fillRect(0, 0, width, height,
                             QColor(int(r * bright), int(g * bright), int(b * bright)))
        else:
            painter.fillRect(0, 0, width, height, QColor(0, 0, 0))


# ---------------------------------------------------------------------------
#  Audio-reactive Waveform (placeholder — needs audio input)
# ---------------------------------------------------------------------------

class AudioWaveformEffect(BaseVisualEffect):
    name = "Audio Waveform"
    description = "Audio-reactive waveform visualization"

    def __init__(self):
        super().__init__()
        self._audio_buffer: list[float] = []

    def set_audio_data(self, samples: list[float]):
        """Feed PCM samples (mono, -1..1) for visualization."""
        self._audio_buffer = samples

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        cy = height / 2
        speed = params.speed

        # Use real audio data if available, otherwise generate a simulated waveform
        if self._audio_buffer and len(self._audio_buffer) > 10:
            samples = self._audio_buffer
        else:
            # Simulated waveform
            n_samples = width
            samples = []
            for i in range(n_samples):
                v = (math.sin(i * 0.05 + t * speed * 4) * 0.5
                     + math.sin(i * 0.02 + t * speed * 2.5) * 0.3
                     + math.sin(i * 0.1 + t * speed * 7) * 0.2)
                samples.append(v)

        n = len(samples)
        step = max(1, n // width)
        points = []
        for px in range(width):
            idx = min(int(px * n / width), n - 1)
            amp = samples[idx] * height * 0.4 * params.intensity
            points.append(QPointF(px, cy + amp))

        if len(points) < 2:
            return

        color_t = (t * speed * 0.2) % 1.0
        r, g, b = _get_palette_color(params.colors, color_t)
        pen = QPen(QColor(r, g, b), max(1, params.line_thickness))
        painter.setPen(pen)
        for i in range(len(points) - 1):
            painter.drawLine(points[i], points[i + 1])

        # Mirror
        r2, g2, b2 = _get_palette_color(params.colors, (color_t + 0.5) % 1.0)
        pen2 = QPen(QColor(r2, g2, b2, 120), max(1, params.line_thickness - 1))
        painter.setPen(pen2)
        for i in range(len(points) - 1):
            p1 = QPointF(points[i].x(), height - points[i].y())
            p2 = QPointF(points[i + 1].x(), height - points[i + 1].y())
            painter.drawLine(p1, p2)


# ---------------------------------------------------------------------------
#  LED-style effects rendered as 2D visuals  (chase, rainbow, color wash)
# ---------------------------------------------------------------------------

class ColorChaseEffect(BaseVisualEffect):
    name = "Color Chase"
    description = "LED-style color chase rendered as screen bars"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        n = max(1, params.line_count)
        seg_width = width / n
        speed = params.speed * 2.0
        offset = (t * speed) % n

        for i in range(n):
            idx = (i + int(offset)) % n
            color_t = idx / n
            r, g, b = _get_palette_color(params.colors, color_t)
            bright = params.intensity
            painter.fillRect(int(i * seg_width), 0, int(seg_width) + 1, height,
                             QColor(int(r * bright), int(g * bright), int(b * bright)))


class RainbowEffect(BaseVisualEffect):
    name = "Rainbow"
    description = "Full-spectrum rainbow sweep"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor

        speed = params.speed * 0.3
        n_cols = max(2, width // 4)
        col_width = width / n_cols

        for i in range(n_cols):
            hue = ((i / n_cols) + t * speed) % 1.0
            r, g, b = [int(c * 255 * params.intensity) for c in colorsys.hsv_to_rgb(hue, 1.0, 1.0)]
            painter.fillRect(int(i * col_width), 0, int(col_width) + 1, height,
                             QColor(r, g, b))


# ---------------------------------------------------------------------------
#  Geo-style effects as visuals
# ---------------------------------------------------------------------------

class ExpandCircleEffect(BaseVisualEffect):
    name = "Expand Circle"
    description = "Concentric circles expanding from center"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        cx = width / 2
        cy = height / 2
        max_radius = math.hypot(cx, cy) * 1.2
        speed = params.speed * 80.0
        ring_spacing = max(20, 80 / max(params.density, 0.1))
        thickness = max(1, params.line_thickness)

        n_rings = int(max_radius / ring_spacing) + 2
        for i in range(n_rings):
            radius = (i * ring_spacing + t * speed) % max_radius
            if radius < 2:
                continue
            fade = 1.0 - radius / max_radius
            r, g, b = _get_palette_color(params.colors, (i / max(n_rings, 1)) % 1.0)
            alpha = int(255 * fade * params.intensity)
            pen = QPen(QColor(r, g, b, max(0, min(255, alpha))), thickness)
            painter.setPen(pen)
            painter.drawEllipse(QPointF(cx, cy), radius, radius)


class ExpandBoxEffect(BaseVisualEffect):
    name = "Expand Box"
    description = "Concentric rectangles expanding from center"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen
        from PyQt6.QtCore import QRectF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        cx = width / 2
        cy = height / 2
        max_size = max(width, height) * 1.2
        speed = params.speed * 80.0
        ring_spacing = max(15, 60 / max(params.density, 0.1))
        thickness = max(1, params.line_thickness)

        n_rings = int(max_size / ring_spacing) + 2
        painter.setBrush(QColor(0, 0, 0, 0))
        for i in range(n_rings):
            size = (i * ring_spacing + t * speed) % max_size
            if size < 2:
                continue
            fade = 1.0 - size / max_size
            r, g, b = _get_palette_color(params.colors, (i / max(n_rings, 1)) % 1.0)
            alpha = int(255 * fade * params.intensity)
            pen = QPen(QColor(r, g, b, max(0, min(255, alpha))), thickness)
            painter.setPen(pen)
            rect = QRectF(cx - size / 2, cy - size / 2, size, size)
            painter.drawRect(rect)


class PlasmaGeoEffect(BaseVisualEffect):
    name = "Geo Plasma"
    description = "Geometry-mapped plasma field"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QImage
        from PyQt6.QtCore import Qt
        import numpy as np

        scale = max(1, int(6 / max(params.scale, 0.1)))
        sw = max(4, width // scale)
        sh = max(4, height // scale)
        speed = params.speed * 0.8

        xs = np.linspace(0, 6.0, sw, dtype=np.float32)
        ys = np.linspace(0, 6.0, sh, dtype=np.float32)
        nx, ny = np.meshgrid(xs, ys)

        v = (np.sin(nx + t * speed)
             + np.sin(ny + t * speed * 1.3)
             + np.sin(nx + ny + t * speed * 0.7)
             + np.sin(np.sqrt(nx * nx + ny * ny) + t * speed * 1.1)) / 4.0
        ct = (v + 1.0) / 2.0

        colors = params.colors if params.colors else ["#ff0000", "#00ff00", "#0000ff"]
        n_colors = len(colors)
        bright = params.intensity
        rgb_array = np.zeros((sh, sw, 3), dtype=np.uint8)
        for i, c in enumerate(colors):
            r0, g0, b0 = _hex_to_rgb(c)
            j = (i + 1) % n_colors
            r1, g1, b1 = _hex_to_rgb(colors[j])
            lo = i / n_colors
            hi = (i + 1) / n_colors
            mask = (ct >= lo) & (ct < hi) if i < n_colors - 1 else (ct >= lo)
            frac = np.clip((ct - lo) / max(hi - lo, 1e-9), 0, 1)
            rgb_array[mask, 0] = np.clip((r0 + (r1 - r0) * frac[mask]) * bright, 0, 255).astype(np.uint8)
            rgb_array[mask, 1] = np.clip((g0 + (g1 - g0) * frac[mask]) * bright, 0, 255).astype(np.uint8)
            rgb_array[mask, 2] = np.clip((b0 + (b1 - b0) * frac[mask]) * bright, 0, 255).astype(np.uint8)

        img = QImage(rgb_array.data, sw, sh, sw * 3,
                     QImage.Format.Format_RGB888).copy()

        scaled = img.scaled(width, height, Qt.AspectRatioMode.IgnoreAspectRatio,
                            Qt.TransformationMode.SmoothTransformation)
        painter.drawImage(0, 0, scaled)


# ---------------------------------------------------------------------------
#  Pixel-style effects
# ---------------------------------------------------------------------------

class PixelRainEffect(BaseVisualEffect):
    name = "Pixel Rain"
    description = "Matrix-style falling pixels"

    def __init__(self):
        super().__init__()
        self._drops: list[dict] = []
        self._last_t = 0.0
        self._initialized = False

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        dt = t - self._last_t if self._initialized else 0.016
        self._last_t = t
        self._initialized = True
        dt = min(dt, 0.05)

        count = max(10, params.particle_count)
        speed = params.speed

        # Spawn
        spawn_rate = count * 3.0 * speed
        spawn_count = int(spawn_rate * dt) + (1 if random.random() < 0.5 else 0)
        for _ in range(spawn_count):
            if len(self._drops) >= count * 5:
                break
            col_width = max(4, width // max(count, 1))
            col = random.randint(0, max(count - 1, 0))
            self._drops.append({
                'x': col * col_width + col_width // 2,
                'y': -random.uniform(0, 20),
                'speed': random.uniform(100, 300) * speed,
                'length': random.randint(3, 12),
                'color_idx': random.randint(0, max(len(params.colors) - 1, 0)),
            })

        alive = []
        for drop in self._drops:
            drop['y'] += drop['speed'] * dt
            if drop['y'] - drop['length'] * 8 > height:
                continue
            alive.append(drop)
            r, g, b = _hex_to_rgb(params.colors[drop['color_idx'] % len(params.colors)] if params.colors else "#00ff00")
            for j in range(drop['length']):
                py = drop['y'] - j * 6
                if py < 0 or py > height:
                    continue
                fade = 1.0 - j / drop['length']
                alpha = int(255 * fade * params.intensity)
                pen = QPen(QColor(r, g, b, alpha), 3)
                painter.setPen(pen)
                painter.drawPoint(QPointF(drop['x'], py))
        self._drops = alive


class StarfieldEffect(BaseVisualEffect):
    name = "Starfield"
    description = "Flying through a star field"

    def __init__(self):
        super().__init__()
        self._stars: list[dict] = []
        self._initialized = False

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 5))
        cx = width / 2
        cy = height / 2
        count = max(20, params.particle_count)
        speed = params.speed

        # Initialize stars
        while len(self._stars) < count:
            self._stars.append({
                'x': random.uniform(-1, 1),
                'y': random.uniform(-1, 1),
                'z': random.uniform(0.01, 1.0),
            })

        for star in self._stars:
            star['z'] -= 0.8 * speed * 0.016
            if star['z'] <= 0.001:
                star['x'] = random.uniform(-1, 1)
                star['y'] = random.uniform(-1, 1)
                star['z'] = 1.0

            sx = cx + (star['x'] / star['z']) * cx * 0.5
            sy = cy + (star['y'] / star['z']) * cy * 0.5
            if sx < 0 or sx > width or sy < 0 or sy > height:
                star['z'] = 1.0
                star['x'] = random.uniform(-1, 1)
                star['y'] = random.uniform(-1, 1)
                continue

            brightness = (1.0 - star['z']) * params.intensity
            size = max(1, int((1.0 - star['z']) * 4))
            r, g, b = _get_palette_color(params.colors, star['z'])
            r = int(r * brightness)
            g = int(g * brightness)
            b = int(b * brightness)
            pen = QPen(QColor(r, g, b), size)
            painter.setPen(pen)
            painter.drawPoint(QPointF(sx, sy))


# ---------------------------------------------------------------------------
#  Spinner / Rotating Beams
# ---------------------------------------------------------------------------

class SpinnerEffect(BaseVisualEffect):
    name = "Spinner"
    description = "Rotating beams from center"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        cx = width / 2
        cy = height / 2
        n_beams = max(1, params.line_count)
        speed = params.speed * 2.0
        max_len = math.hypot(cx, cy) * 1.3
        thickness = max(1, params.line_thickness)

        for i in range(n_beams):
            angle = (i / n_beams) * 2 * math.pi + t * speed
            r, g, b = _get_palette_color(params.colors, i / n_beams)
            alpha = int(255 * params.intensity)
            pen = QPen(QColor(r, g, b, alpha), thickness)
            painter.setPen(pen)
            ex = cx + math.cos(angle) * max_len
            ey = cy + math.sin(angle) * max_len
            painter.drawLine(QPointF(cx, cy), QPointF(ex, ey))




# ---------------------------------------------------------------------------
#  Lightning
# ---------------------------------------------------------------------------

class LightningEffect(BaseVisualEffect):
    name = "Lightning"
    description = "Random electric bolts that fork and fade"

    def __init__(self):
        super().__init__()
        self._bolts: list[dict] = []
        self._last_t = 0.0
        self._initialized = False

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        dt = t - self._last_t if self._initialized else 0.016
        self._last_t = t
        self._initialized = True
        dt = min(dt, 0.05)
        speed = params.speed

        # Flash background on fresh strike
        fresh_bolts = [b for b in self._bolts if b['age'] < 0.06]
        if fresh_bolts:
            flash_alpha = int(60 * params.intensity)
            painter.fillRect(0, 0, width, height, QColor(200, 200, 255, flash_alpha))

        # Randomly spawn new bolts
        if random.random() < 0.08 * speed:
            segments = []
            x = random.uniform(width * 0.2, width * 0.8)
            y = 0
            for _ in range(random.randint(8, 20)):
                nx = x + random.uniform(-40, 40) * params.scale
                ny = y + random.uniform(15, 50) * params.scale
                segments.append(((x, y), (nx, ny)))
                x, ny_old = nx, ny
                y = ny
                # Fork chance
                if random.random() < 0.25:
                    fx = x + random.uniform(-60, 60) * params.scale
                    fy = y + random.uniform(20, 60) * params.scale
                    segments.append(((x, y), (fx, fy)))
            ci = random.randint(0, max(len(params.colors) - 1, 0))
            self._bolts.append({'segs': segments, 'age': 0.0, 'ci': ci,
                                'max_life': random.uniform(0.15, 0.4)})

        alive = []
        for bolt in self._bolts:
            bolt['age'] += dt * speed
            if bolt['age'] > bolt['max_life']:
                continue
            alive.append(bolt)
            frac = 1.0 - bolt['age'] / bolt['max_life']
            r, g, b = _get_palette_color(params.colors, bolt['ci'] / max(len(params.colors), 1))
            # Core: bright white-ish
            core_alpha = int(255 * frac * params.intensity)
            glow_alpha = int(120 * frac * params.intensity)
            # Glow layer
            glow_pen = QPen(QColor(r, g, b, glow_alpha), max(1, int(6 * frac)))
            painter.setPen(glow_pen)
            for (x1, y1), (x2, y2) in bolt['segs']:
                painter.drawLine(QPointF(x1, y1), QPointF(x2, y2))
            # Core layer
            core_pen = QPen(QColor(min(255, r + 100), min(255, g + 100), min(255, b + 100), core_alpha),
                            max(1, int(2 * frac)))
            painter.setPen(core_pen)
            for (x1, y1), (x2, y2) in bolt['segs']:
                painter.drawLine(QPointF(x1, y1), QPointF(x2, y2))
        self._bolts = alive


# ---------------------------------------------------------------------------
#  Lava Lamp
# ---------------------------------------------------------------------------

class LavaLampEffect(BaseVisualEffect):
    name = "Lava Lamp"
    description = "Soft blobs that rise, merge and pulse"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QRadialGradient, QBrush, QPen
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        painter.setPen(QPen(QColor(0, 0, 0, 0)))
        speed = params.speed * 0.4
        n_blobs = max(3, int(params.density * 12))

        for i in range(n_blobs):
            seed = i * 137.5
            phase = t * speed + seed
            cx = width * (0.2 + 0.6 * (0.5 + 0.5 * math.sin(phase * 0.7 + seed)))
            cy = height * (0.5 + 0.4 * math.sin(phase * 0.5 + seed * 0.3))
            radius = (40 + 30 * math.sin(phase * 1.3 + seed * 0.7)) * params.scale
            r, g, b = _get_palette_color(params.colors, (i / n_blobs + t * speed * 0.05) % 1.0)
            alpha = int(180 * params.intensity)

            grad = QRadialGradient(QPointF(cx, cy), radius)
            grad.setColorAt(0.0, QColor(r, g, b, alpha))
            grad.setColorAt(0.5, QColor(r, g, b, alpha // 2))
            grad.setColorAt(1.0, QColor(r, g, b, 0))
            painter.setBrush(QBrush(grad))
            painter.drawEllipse(QPointF(cx, cy), radius, radius)


# ---------------------------------------------------------------------------
#  Confetti
# ---------------------------------------------------------------------------

class ConfettiEffect(BaseVisualEffect):
    name = "Confetti"
    description = "Random colored shapes that pop and flutter down"

    def __init__(self):
        super().__init__()
        self._pieces: list[dict] = []
        self._last_t = 0.0
        self._initialized = False

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QBrush
        from PyQt6.QtCore import QRectF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        dt = t - self._last_t if self._initialized else 0.016
        self._last_t = t
        self._initialized = True
        dt = min(dt, 0.05)
        speed = params.speed

        # Spawn
        spawn_rate = params.particle_count * 0.8 * speed
        spawn_count = int(spawn_rate * dt) + (1 if random.random() < (spawn_rate * dt) % 1 else 0)
        for _ in range(spawn_count):
            if len(self._pieces) >= params.particle_count * 3:
                break
            self._pieces.append({
                'x': random.uniform(0, width),
                'y': random.uniform(-20, -5),
                'vx': random.uniform(-30, 30) * speed,
                'vy': random.uniform(40, 120) * speed,
                'rot': random.uniform(0, 360),
                'rot_v': random.uniform(-200, 200),
                'w': random.uniform(6, 16),
                'h': random.uniform(4, 10),
                'ci': random.randint(0, max(len(params.colors) - 1, 0)),
                'life': random.uniform(2.0, 5.0),
                'max_life': 0,
            })
            self._pieces[-1]['max_life'] = self._pieces[-1]['life']

        alive = []
        painter.setPen(QPen(QColor(0, 0, 0, 0)))
        for p in self._pieces:
            p['life'] -= dt
            if p['life'] <= 0 or p['y'] > height + 20:
                continue
            p['x'] += p['vx'] * dt + math.sin(t * 3 + p['rot']) * 15 * dt  # flutter
            p['y'] += p['vy'] * dt
            p['rot'] += p['rot_v'] * dt
            alive.append(p)
            frac = max(0, p['life'] / p['max_life'])
            r, g, b = _hex_to_rgb(params.colors[p['ci'] % len(params.colors)] if params.colors else "#ffffff")
            alpha = int(255 * frac * params.intensity)
            painter.setBrush(QBrush(QColor(r, g, b, alpha)))
            painter.save()
            painter.translate(p['x'], p['y'])
            painter.rotate(p['rot'])
            painter.drawRect(QRectF(-p['w'] / 2, -p['h'] / 2, p['w'], p['h']))
            painter.restore()
        self._pieces = alive


# ---------------------------------------------------------------------------
#  Glitch
# ---------------------------------------------------------------------------

class GlitchEffect(BaseVisualEffect):
    name = "Glitch"
    description = "Random horizontal slice displacement with RGB shift"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QImage, QPen
        from PyQt6.QtCore import QRectF
        import numpy as np

        speed = params.speed
        intensity = params.intensity

        # Base colour pattern (vertical gradient from palette) — via numpy
        ys = np.linspace(0, 1, height, dtype=np.float32)
        idx = (ys + t * speed * 0.1) % 1.0
        colors = params.colors if params.colors else ["#ff0000", "#00ff00", "#0000ff"]
        n_c = len(colors)
        rgb_rows = np.zeros((height, 3), dtype=np.uint8)
        for i, c in enumerate(colors):
            r0, g0, b0 = _hex_to_rgb(c)
            j = (i + 1) % n_c
            r1, g1, b1 = _hex_to_rgb(colors[j])
            lo = i / n_c
            hi = (i + 1) / n_c
            mask = (idx >= lo) & (idx < hi) if i < n_c - 1 else (idx >= lo)
            frac = np.clip((idx - lo) / max(hi - lo, 1e-9), 0, 1)
            rgb_rows[mask, 0] = np.clip(r0 + (r1 - r0) * frac[mask], 0, 255).astype(np.uint8)
            rgb_rows[mask, 1] = np.clip(g0 + (g1 - g0) * frac[mask], 0, 255).astype(np.uint8)
            rgb_rows[mask, 2] = np.clip(b0 + (b1 - b0) * frac[mask], 0, 255).astype(np.uint8)

        # Broadcast rows to full image
        buf = np.broadcast_to(rgb_rows[:, np.newaxis, :], (height, width, 3)).copy()

        # Apply glitch slices
        glitch_active = (math.sin(t * speed * 5.0) > 0.3) or (random.random() < 0.15 * intensity)
        if glitch_active:
            n_slices = random.randint(3, max(4, int(15 * intensity)))
            for _ in range(n_slices):
                sy = random.randint(0, height - 1)
                sh = random.randint(2, max(3, int(height * 0.15 * intensity)))
                se = min(sy + sh, height)
                offset = random.randint(int(-width * 0.3 * intensity), int(width * 0.3 * intensity))
                buf[sy:se] = np.roll(buf[sy:se], offset, axis=1)
                # Occasional RGB channel separation on some slices
                if random.random() < 0.4:
                    shift = random.randint(-3, 3) * 20
                    buf[sy:se, :, 0] = np.clip(
                        buf[sy:se, :, 0].astype(np.int16) + shift, 0, 255
                    ).astype(np.uint8)
                    buf[sy:se, :, 2] = np.clip(
                        buf[sy:se, :, 2].astype(np.int16) - shift, 0, 255
                    ).astype(np.uint8)

        buf = np.ascontiguousarray(buf)
        img = QImage(buf.data, width, height, width * 3,
                     QImage.Format.Format_RGB888).copy()
        painter.drawImage(0, 0, img)

        # Occasional scanlines
        if random.random() < 0.6 * intensity:
            painter.setPen(QPen(QColor(0, 0, 0, int(40 * intensity))))
            for y in range(0, height, 3):
                painter.drawLine(0, y, width, y)


# ---------------------------------------------------------------------------
#  Fireflies
# ---------------------------------------------------------------------------

class FirefliesEffect(BaseVisualEffect):
    name = "Fireflies"
    description = "Glowing dots drifting organically with soft trails"

    def __init__(self):
        super().__init__()
        self._flies: list[dict] = []
        self._initialized = False

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QRadialGradient, QBrush, QPen
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 5))
        painter.setPen(QPen(QColor(0, 0, 0, 0)))
        count = max(5, params.particle_count // 2)

        # Initialize
        while len(self._flies) < count:
            self._flies.append({
                'x': random.uniform(0, width),
                'y': random.uniform(0, height),
                'phase': random.uniform(0, math.pi * 2),
                'freq': random.uniform(0.5, 2.0),
                'drift_x': random.uniform(0.3, 1.5),
                'drift_y': random.uniform(0.3, 1.5),
                'ci': random.randint(0, max(len(params.colors) - 1, 0)),
                'size': random.uniform(8, 25),
            })

        speed = params.speed
        for fly in self._flies:
            # Organic drifting via Lissajous-like motion
            fly['x'] += math.sin(t * speed * fly['drift_x'] + fly['phase']) * 1.5
            fly['y'] += math.cos(t * speed * fly['drift_y'] + fly['phase'] * 1.3) * 1.2

            # Wrap around
            fly['x'] = fly['x'] % width
            fly['y'] = fly['y'] % height

            # Pulsing brightness
            pulse = 0.4 + 0.6 * (0.5 + 0.5 * math.sin(t * speed * fly['freq'] + fly['phase']))
            r, g, b = _hex_to_rgb(params.colors[fly['ci'] % len(params.colors)] if params.colors else "#ffff44")
            alpha = int(255 * pulse * params.intensity)
            radius = fly['size'] * (0.7 + 0.3 * pulse) * params.scale

            grad = QRadialGradient(QPointF(fly['x'], fly['y']), radius)
            grad.setColorAt(0.0, QColor(min(255, r + 60), min(255, g + 60), min(255, b + 60), alpha))
            grad.setColorAt(0.4, QColor(r, g, b, alpha // 2))
            grad.setColorAt(1.0, QColor(r, g, b, 0))
            painter.setBrush(QBrush(grad))
            painter.drawEllipse(QPointF(fly['x'], fly['y']), radius, radius)


# ---------------------------------------------------------------------------
#  Bubbles
# ---------------------------------------------------------------------------

class BubblesEffect(BaseVisualEffect):
    name = "Bubbles"
    description = "Translucent colored circles rising and wobbling"

    def __init__(self):
        super().__init__()
        self._bubbles: list[dict] = []
        self._last_t = 0.0
        self._initialized = False

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QRadialGradient, QBrush, QPen
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 10))
        painter.setPen(QPen(QColor(0, 0, 0, 0)))
        dt = t - self._last_t if self._initialized else 0.016
        self._last_t = t
        self._initialized = True
        dt = min(dt, 0.05)
        speed = params.speed

        # Spawn bubbles from bottom
        spawn_rate = params.particle_count * 0.6 * speed
        spawn_count = int(spawn_rate * dt) + (1 if random.random() < (spawn_rate * dt) % 1 else 0)
        for _ in range(spawn_count):
            if len(self._bubbles) >= params.particle_count * 2:
                break
            radius = random.uniform(8, 35) * params.scale
            self._bubbles.append({
                'x': random.uniform(radius, width - radius),
                'y': height + radius,
                'vy': random.uniform(-60, -20) * speed,
                'radius': radius,
                'wobble_phase': random.uniform(0, math.pi * 2),
                'wobble_freq': random.uniform(1.5, 4.0),
                'ci': random.randint(0, max(len(params.colors) - 1, 0)),
            })

        alive = []
        for b in self._bubbles:
            b['y'] += b['vy'] * dt
            b['x'] += math.sin(t * b['wobble_freq'] + b['wobble_phase']) * 25 * dt
            if b['y'] + b['radius'] < -10:
                continue
            alive.append(b)

            r, g, b_c = _hex_to_rgb(params.colors[b['ci'] % len(params.colors)] if params.colors else "#66aaff")
            alpha = int(120 * params.intensity)
            rad = b['radius']
            cx, cy = b['x'], b['y']

            grad = QRadialGradient(QPointF(cx - rad * 0.3, cy - rad * 0.3), rad)
            grad.setColorAt(0.0, QColor(min(255, r + 80), min(255, g + 80), min(255, b_c + 80), alpha))
            grad.setColorAt(0.6, QColor(r, g, b_c, alpha // 2))
            grad.setColorAt(1.0, QColor(r // 2, g // 2, b_c // 2, 0))
            painter.setBrush(QBrush(grad))
            painter.drawEllipse(QPointF(cx, cy), rad, rad)

            # Highlight
            hl_rad = rad * 0.25
            hl_x = cx - rad * 0.25
            hl_y = cy - rad * 0.3
            hl_grad = QRadialGradient(QPointF(hl_x, hl_y), hl_rad)
            hl_grad.setColorAt(0.0, QColor(255, 255, 255, int(80 * params.intensity)))
            hl_grad.setColorAt(1.0, QColor(255, 255, 255, 0))
            painter.setBrush(QBrush(hl_grad))
            painter.drawEllipse(QPointF(hl_x, hl_y), hl_rad, hl_rad)
        self._bubbles = alive


# ---------------------------------------------------------------------------
#  Kaleidoscope
# ---------------------------------------------------------------------------

class KaleidoscopeEffect(BaseVisualEffect):
    name = "Kaleidoscope"
    description = "Mirrored symmetric patterns with color cycling"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QBrush, QPen, QPolygonF
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        cx = width / 2
        cy = height / 2
        speed = params.speed
        n_segments = max(4, params.line_count * 2)
        max_radius = math.hypot(cx, cy) * 1.1

        # Draw mirrored triangular segments
        for seg in range(n_segments):
            angle_start = (seg / n_segments) * 2 * math.pi + t * speed * 0.3
            angle_end = ((seg + 1) / n_segments) * 2 * math.pi + t * speed * 0.3

            # Inner patterns — concentric layers
            n_layers = max(3, int(8 * params.density))
            for layer in range(n_layers):
                r_inner = (layer / n_layers) * max_radius * 0.8
                r_outer = ((layer + 1) / n_layers) * max_radius * 0.8

                color_t = ((layer / n_layers) + t * speed * 0.08 + seg * 0.05) % 1.0
                r, g, b = _get_palette_color(params.colors, color_t)
                alpha = int((200 - layer * 15) * params.intensity)
                alpha = max(20, min(255, alpha))

                # Alternate fill
                if (seg + layer) % 2 == 0:
                    painter.setBrush(QBrush(QColor(r, g, b, alpha)))
                else:
                    r2, g2, b2 = _get_palette_color(params.colors, (color_t + 0.5) % 1.0)
                    painter.setBrush(QBrush(QColor(r2, g2, b2, alpha)))
                painter.setPen(QPen(QColor(0, 0, 0, 0)))

                points = QPolygonF([
                    QPointF(cx + math.cos(angle_start) * r_inner, cy + math.sin(angle_start) * r_inner),
                    QPointF(cx + math.cos(angle_end) * r_inner, cy + math.sin(angle_end) * r_inner),
                    QPointF(cx + math.cos(angle_end) * r_outer, cy + math.sin(angle_end) * r_outer),
                    QPointF(cx + math.cos(angle_start) * r_outer, cy + math.sin(angle_start) * r_outer),
                ])
                painter.drawPolygon(points)


# ---------------------------------------------------------------------------
#  Matrix Rain
# ---------------------------------------------------------------------------

class MatrixRainEffect(BaseVisualEffect):
    name = "Matrix Rain"
    description = "Falling digital characters"

    def __init__(self):
        super().__init__()
        self._columns: list[dict] = []
        self._initialized = False

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QFont, QPen
        from PyQt6.QtCore import QRectF, Qt

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0, int(40 + 30 * (1 - params.intensity))))
        speed = params.speed
        cell_w = max(8, int(14 * params.scale))
        cell_h = int(cell_w * 1.4)
        n_cols = max(1, width // cell_w)

        # Initialize columns
        if not self._initialized or len(self._columns) != n_cols:
            self._columns = []
            for c in range(n_cols):
                self._columns.append({
                    'y': random.uniform(-height, 0),
                    'speed': random.uniform(60, 180) * speed,
                    'length': random.randint(5, max(6, int(height / cell_h * 0.7))),
                    'chars': [chr(random.randint(0x30A0, 0x30FF)) for _ in range(30)],
                })
            self._initialized = True

        font = QFont("Consolas", max(6, cell_w - 2))
        font.setBold(True)
        painter.setFont(font)

        dt = 0.033  # ~30fps
        for ci, col in enumerate(self._columns):
            col['y'] += col['speed'] * dt
            head_row = int(col['y'] / cell_h)
            x = ci * cell_w

            # Randomly mutate characters
            if random.random() < 0.1:
                idx = random.randint(0, len(col['chars']) - 1)
                col['chars'][idx] = chr(random.randint(0x30A0, 0x30FF))

            for j in range(col['length']):
                row = head_row - j
                py = row * cell_h
                if py < -cell_h or py > height:
                    continue
                char = col['chars'][j % len(col['chars'])]
                if j == 0:
                    # Head is bright white-green
                    r, g, b = _get_palette_color(params.colors, 0.0)
                    painter.setPen(QPen(QColor(min(255, r + 120), min(255, g + 120), min(255, b + 120),
                                               int(255 * params.intensity))))
                else:
                    frac = j / col['length']
                    r, g, b = _get_palette_color(params.colors, frac * 0.5)
                    alpha = int(255 * (1.0 - frac) * params.intensity)
                    painter.setPen(QPen(QColor(r, g, b, max(0, alpha))))
                painter.drawText(QRectF(x, py, cell_w, cell_h), Qt.AlignmentFlag.AlignCenter, char)

            # Reset when off-screen
            if (head_row - col['length']) * cell_h > height:
                col['y'] = random.uniform(-height * 0.5, -cell_h)
                col['speed'] = random.uniform(60, 180) * speed
                col['length'] = random.randint(5, max(6, int(height / cell_h * 0.7)))


# ---------------------------------------------------------------------------
#  Checkerboard
# ---------------------------------------------------------------------------

class CheckerboardEffect(BaseVisualEffect):
    name = "Checkerboard"
    description = "Animated checkerboard with color cycling"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor
        from PyQt6.QtCore import QRectF

        speed = params.speed
        cell_size = max(8, int(40 * params.scale))
        cols = width // cell_size + 2
        rows = height // cell_size + 2

        # Scrolling offset
        offset_x = int(t * speed * 30) % (cell_size * 2)
        offset_y = int(t * speed * 20) % (cell_size * 2)

        for row in range(-1, rows):
            for col in range(-1, cols):
                x = col * cell_size - offset_x
                y = row * cell_size - offset_y
                is_dark = (row + col) % 2 == 0
                if is_dark:
                    color_t = (t * speed * 0.1 + row * 0.02 + col * 0.02) % 1.0
                    r, g, b = _get_palette_color(params.colors, color_t)
                    alpha = int(255 * params.intensity)
                    painter.fillRect(QRectF(x, y, cell_size, cell_size), QColor(r, g, b, alpha))
                else:
                    color_t = (t * speed * 0.1 + 0.5 + row * 0.02 + col * 0.02) % 1.0
                    r, g, b = _get_palette_color(params.colors, color_t)
                    alpha = int(140 * params.intensity)
                    painter.fillRect(QRectF(x, y, cell_size, cell_size), QColor(r // 3, g // 3, b // 3, alpha))


# ---------------------------------------------------------------------------
#  Ripple
# ---------------------------------------------------------------------------

class RippleEffect(BaseVisualEffect):
    name = "Ripple"
    description = "Concentric rings from random drop points"

    def __init__(self):
        super().__init__()
        self._drops: list[dict] = []
        self._last_t = 0.0
        self._initialized = False

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 5))
        dt = t - self._last_t if self._initialized else 0.016
        self._last_t = t
        self._initialized = True
        dt = min(dt, 0.05)
        speed = params.speed

        # Spawn new drops randomly
        if random.random() < 0.12 * speed:
            self._drops.append({
                'cx': random.uniform(width * 0.1, width * 0.9),
                'cy': random.uniform(height * 0.1, height * 0.9),
                'age': 0.0,
                'max_life': random.uniform(2.0, 4.0),
                'ci': random.randint(0, max(len(params.colors) - 1, 0)),
                'n_rings': random.randint(3, 7),
            })

        alive = []
        for drop in self._drops:
            drop['age'] += dt * speed
            if drop['age'] > drop['max_life']:
                continue
            alive.append(drop)
            frac = drop['age'] / drop['max_life']
            max_radius = min(width, height) * 0.5 * params.scale

            for ring in range(drop['n_rings']):
                ring_frac = ring / drop['n_rings']
                radius = frac * max_radius * (0.3 + ring_frac * 0.7)
                if radius < 1:
                    continue
                alpha_base = (1.0 - frac) * (1.0 - ring_frac * 0.5)
                r, g, b = _get_palette_color(params.colors,
                                             (drop['ci'] / max(len(params.colors), 1) + ring_frac * 0.3) % 1.0)
                alpha = int(200 * alpha_base * params.intensity)
                thickness = max(1, int(3 * (1.0 - frac)))
                painter.setPen(QPen(QColor(r, g, b, max(0, alpha)), thickness))
                painter.setBrush(QColor(0, 0, 0, 0))
                painter.drawEllipse(QPointF(drop['cx'], drop['cy']), radius, radius)
        self._drops = alive


# ---------------------------------------------------------------------------
#  Aurora / Northern Lights
# ---------------------------------------------------------------------------

class AuroraEffect(BaseVisualEffect):
    name = "Aurora"
    description = "Flowing curtains of light like the Northern Lights"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QLinearGradient, QBrush, QPen, QPainterPath
        from PyQt6.QtCore import QPointF

        # Dark sky background
        painter.fillRect(0, 0, width, height, QColor(0, 0, 10))
        painter.setPen(QPen(QColor(0, 0, 0, 0)))
        speed = params.speed * 0.5
        n_curtains = max(2, int(params.density * 6))

        for ci in range(n_curtains):
            seed = ci * 97.3
            color_t = (ci / n_curtains + t * speed * 0.03) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)
            alpha_base = int(100 * params.intensity)

            # Build a curtain path using smooth sine curves
            path = QPainterPath()
            y_base = height * (0.15 + ci * 0.12)
            curtain_height = height * (0.2 + 0.15 * math.sin(t * speed * 0.4 + seed))

            points_top = []
            points_bot = []
            n_points = 40
            for i in range(n_points + 1):
                frac_x = i / n_points
                x = frac_x * width
                wave = (math.sin(frac_x * 4.0 + t * speed + seed) * 0.5 +
                        math.sin(frac_x * 7.0 - t * speed * 0.7 + seed * 0.5) * 0.3 +
                        math.sin(frac_x * 2.0 + t * speed * 1.3 + seed * 1.5) * 0.2)
                y_top = y_base + wave * 30 * params.scale
                y_bot = y_top + curtain_height + math.sin(frac_x * 5.0 + t * speed * 0.5 + seed) * 20
                points_top.append(QPointF(x, y_top))
                points_bot.append(QPointF(x, y_bot))

            # Construct closed path
            path.moveTo(points_top[0])
            for p in points_top[1:]:
                path.lineTo(p)
            for p in reversed(points_bot):
                path.lineTo(p)
            path.closeSubpath()

            # Vertical gradient within curtain
            grad = QLinearGradient(QPointF(width / 2, y_base), QPointF(width / 2, y_base + curtain_height))
            grad.setColorAt(0.0, QColor(r, g, b, alpha_base))
            grad.setColorAt(0.4, QColor(r, g, b, int(alpha_base * 0.7)))
            grad.setColorAt(1.0, QColor(r, g, b, 0))
            painter.setBrush(QBrush(grad))
            painter.drawPath(path)


# ---------------------------------------------------------------------------
#  Clouds
# ---------------------------------------------------------------------------

class CloudsEffect(BaseVisualEffect):
    name = "Clouds"
    description = "Slow-moving procedural noise clouds"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QImage
        from PyQt6.QtCore import Qt
        import numpy as np

        speed = params.speed * 0.3
        scale_factor = max(1, int(6 / max(params.scale, 0.1)))
        sw = max(4, width // scale_factor)
        sh = max(4, height // scale_factor)

        xs = np.linspace(0, 3.0, sw, dtype=np.float32)
        ys = np.linspace(0, 3.0, sh, dtype=np.float32)
        nx, ny = np.meshgrid(xs, ys)

        v = (np.sin(nx * 2.1 + t * speed) * 0.5 +
             np.sin(ny * 2.7 - t * speed * 0.6) * 0.5 +
             np.sin((nx * 1.3 + ny * 1.7 + t * speed * 0.4) * 1.5) * 0.3 +
             np.sin((nx * 3.1 - ny * 2.3 + t * speed * 0.3) * 2.0) * 0.2)
        v = np.clip((v / 1.5 + 1.0) / 2.0, 0.0, 1.0)

        threshold = 1.0 - params.density
        cloud_frac = np.clip((v - threshold) / max(1.0 - threshold, 1e-9), 0.0, 1.0)

        colors = params.colors if params.colors else ["#ff0000", "#00ff00", "#0000ff"]
        # Dark sky colour from palette start
        dr, dg, db = _get_palette_color(colors, 0.0)
        dark_bright = 0.1 * params.intensity
        # Cloud colour from palette mid
        cr, cg, cb = _get_palette_color(colors, 0.25)

        bright = np.where(v < threshold,
                          dark_bright,
                          (0.1 + 0.9 * cloud_frac) * params.intensity)

        r_arr = np.where(v < threshold, dr, cr).astype(np.float32)
        g_arr = np.where(v < threshold, dg, cg).astype(np.float32)
        b_arr = np.where(v < threshold, db, cb).astype(np.float32)

        rgb_array = np.zeros((sh, sw, 3), dtype=np.uint8)
        rgb_array[:, :, 0] = np.clip(r_arr * bright, 0, 255).astype(np.uint8)
        rgb_array[:, :, 1] = np.clip(g_arr * bright, 0, 255).astype(np.uint8)
        rgb_array[:, :, 2] = np.clip(b_arr * bright, 0, 255).astype(np.uint8)

        img = QImage(rgb_array.data, sw, sh, sw * 3,
                     QImage.Format.Format_RGB888).copy()

        scaled = img.scaled(width, height, Qt.AspectRatioMode.IgnoreAspectRatio,
                            Qt.TransformationMode.SmoothTransformation)
        painter.drawImage(0, 0, scaled)


# ---------------------------------------------------------------------------
#  Ocean Waves
# ---------------------------------------------------------------------------

class OceanWavesEffect(BaseVisualEffect):
    name = "Ocean Waves"
    description = "Undulating horizontal wave bands with foam"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QPainterPath, QBrush, QLinearGradient
        from PyQt6.QtCore import QPointF

        # Deep background
        bg_grad = QLinearGradient(QPointF(0, 0), QPointF(0, height))
        bg_r, bg_g, bg_b = _get_palette_color(params.colors, 0.8)
        bg_grad.setColorAt(0.0, QColor(bg_r // 4, bg_g // 4, bg_b // 4))
        bg_grad.setColorAt(1.0, QColor(bg_r // 8, bg_g // 8, bg_b // 8))
        painter.fillRect(0, 0, width, height, QBrush(bg_grad))

        speed = params.speed
        n_waves = max(3, int(params.line_count * 1.5))
        painter.setPen(QPen(QColor(0, 0, 0, 0)))

        for wi in range(n_waves):
            wave_frac = wi / n_waves
            base_y = height * (0.2 + wave_frac * 0.7)
            amplitude = (15 + 20 * (1.0 - wave_frac)) * params.scale
            freq = 2.0 + wi * 0.5

            # Build wave path
            path = QPainterPath()
            path.moveTo(QPointF(0, height))
            path.lineTo(QPointF(0, base_y))

            n_points = 60
            for i in range(n_points + 1):
                x = (i / n_points) * width
                frac_x = i / n_points
                y = base_y + amplitude * (
                    math.sin(frac_x * freq * math.pi + t * speed * (1.0 + wi * 0.3) + wi * 0.7) * 0.6 +
                    math.sin(frac_x * freq * 2.1 * math.pi - t * speed * 0.8 + wi * 1.3) * 0.3 +
                    math.sin(frac_x * freq * 0.5 * math.pi + t * speed * 0.5) * 0.1
                )
                path.lineTo(QPointF(x, y))

            path.lineTo(QPointF(width, height))
            path.closeSubpath()

            # Color: deeper waves are darker
            color_t = (wave_frac * 0.6 + t * speed * 0.02) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)
            depth_scale = 0.4 + 0.6 * (1.0 - wave_frac)
            alpha = int(220 * params.intensity * depth_scale)
            painter.setBrush(QBrush(QColor(int(r * depth_scale), int(g * depth_scale),
                                           int(b * depth_scale), alpha)))
            painter.drawPath(path)

        # Foam highlights on the top wave
        if params.intensity > 0.3:
            painter.setPen(QPen(QColor(255, 255, 255, int(60 * params.intensity)), 1))
            foam_y = height * 0.2
            for i in range(80):
                x = (i / 80) * width
                frac_x = i / 80
                y = foam_y + (15 + 20) * params.scale * (
                    math.sin(frac_x * 2.0 * math.pi + t * speed + 0) * 0.6 +
                    math.sin(frac_x * 4.1 * math.pi - t * speed * 0.8) * 0.3
                )
                # Small random foam dots
                if random.random() < 0.3:
                    painter.drawPoint(QPointF(x + random.uniform(-3, 3), y + random.uniform(-3, 3)))


# ---------------------------------------------------------------------------
#  3D Rotating Cube
# ---------------------------------------------------------------------------

class RotatingCubeEffect(BaseVisualEffect):
    name = "3D Cube"
    description = "Wireframe cube rotating in 3D space"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        cx, cy = width / 2, height / 2
        speed = params.speed
        sc = min(width, height) * 0.25 * params.scale

        # Unit cube vertices centered at origin
        verts = [
            (-1, -1, -1), (1, -1, -1), (1, 1, -1), (-1, 1, -1),
            (-1, -1,  1), (1, -1,  1), (1, 1,  1), (-1, 1,  1),
        ]
        edges = [
            (0,1),(1,2),(2,3),(3,0),
            (4,5),(5,6),(6,7),(7,4),
            (0,4),(1,5),(2,6),(3,7),
        ]

        ax = t * speed * 0.7
        ay = t * speed * 1.1
        az = t * speed * 0.4
        cos_x, sin_x = math.cos(ax), math.sin(ax)
        cos_y, sin_y = math.cos(ay), math.sin(ay)
        cos_z, sin_z = math.cos(az), math.sin(az)

        def rotate(x, y, z):
            # Rotate X
            y2 = y * cos_x - z * sin_x
            z2 = y * sin_x + z * cos_x
            # Rotate Y
            x2 = x * cos_y + z2 * sin_y
            z3 = -x * sin_y + z2 * cos_y
            # Rotate Z
            x3 = x2 * cos_z - y2 * sin_z
            y3 = x2 * sin_z + y2 * cos_z
            return x3, y3, z3

        projected = []
        for vx, vy, vz in verts:
            rx, ry, rz = rotate(vx, vy, vz)
            # Perspective projection
            d = 4.0 + rz
            if d < 0.1:
                d = 0.1
            px = cx + rx / d * sc * 3
            py = cy + ry / d * sc * 3
            projected.append((px, py, rz))

        thickness = max(1, params.line_thickness)
        for i, (a, b) in enumerate(edges):
            pa, pb = projected[a], projected[b]
            color_t = i / len(edges)
            r, g, b_c = _get_palette_color(params.colors, color_t)
            # Depth-fade
            avg_z = (pa[2] + pb[2]) / 2
            depth = max(0.3, min(1.0, (2.0 - avg_z) / 4.0))
            alpha = int(255 * params.intensity * depth)
            pen = QPen(QColor(int(r * depth), int(g * depth), int(b_c * depth), alpha), thickness)
            painter.setPen(pen)
            painter.drawLine(QPointF(pa[0], pa[1]), QPointF(pb[0], pb[1]))

        # Draw corner dots
        for i, (px, py, pz) in enumerate(projected):
            depth = max(0.3, min(1.0, (2.0 - pz) / 4.0))
            r, g, b_c = _get_palette_color(params.colors, i / 8)
            dot_size = max(2, int(6 * depth * params.scale))
            painter.setPen(QPen(QColor(int(r * depth), int(g * depth), int(b_c * depth)), dot_size))
            painter.drawPoint(QPointF(px, py))


# ---------------------------------------------------------------------------
#  3D Helix / DNA Strand
# ---------------------------------------------------------------------------

class HelixEffect(BaseVisualEffect):
    name = "3D Helix"
    description = "Rotating double helix like a DNA strand"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QBrush, QPainter
        from PyQt6.QtCore import QPointF, QRectF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 5))
        cx = width / 2
        cy = height / 2
        speed = params.speed * 2.0
        num_points = max(30, int(60 * params.density))
        radius = min(width, height) * 0.3 * params.scale
        length = height * 0.8

        painter.setRenderHint(QPainter.RenderHint.Antialiasing, True)

        for strand in range(2):
            phase_offset = strand * math.pi
            prev_pt = None
            for i in range(num_points):
                frac = i / (num_points - 1)
                angle = frac * math.pi * 4 + t * speed + phase_offset
                z = math.cos(angle)
                x = cx + math.sin(angle) * radius
                y = (height * 0.1) + frac * length

                # Depth-based sizing and brightness
                depth = (z + 1.0) / 2.0  # 0 to 1
                size = max(2, int(8 * depth * params.scale))
                brightness = 0.3 + 0.7 * depth

                color_t = (frac + strand * 0.5) % 1.0
                r, g, b = _get_palette_color(params.colors, color_t)
                r = int(r * brightness * params.intensity)
                g = int(g * brightness * params.intensity)
                b = int(b * brightness * params.intensity)

                pt = QPointF(x, y)
                # Draw connecting line
                if prev_pt:
                    pen = QPen(QColor(r, g, b, int(180 * depth)), max(1, size // 2))
                    painter.setPen(pen)
                    painter.drawLine(prev_pt, pt)
                prev_pt = pt

                # Draw node
                painter.setPen(QPen(QColor(0, 0, 0, 0)))
                painter.setBrush(QBrush(QColor(r, g, b)))
                painter.drawEllipse(pt, size, size)

            # Draw rungs connecting the two strands
            if strand == 1:
                for i in range(0, num_points, 3):
                    frac = i / (num_points - 1)
                    angle1 = frac * math.pi * 4 + t * speed
                    angle2 = angle1 + math.pi
                    x1 = cx + math.sin(angle1) * radius
                    x2 = cx + math.sin(angle2) * radius
                    y = (height * 0.1) + frac * length
                    z1 = math.cos(angle1)
                    alpha = int(80 * ((z1 + 1.0) / 2.0) * params.intensity)
                    r, g, b = _get_palette_color(params.colors, frac)
                    pen = QPen(QColor(r, g, b, max(10, alpha)), 1)
                    painter.setPen(pen)
                    painter.drawLine(QPointF(x1, y), QPointF(x2, y))


# ---------------------------------------------------------------------------
#  3D Sphere / Globe
# ---------------------------------------------------------------------------

class SphereEffect(BaseVisualEffect):
    name = "3D Sphere"
    description = "Wireframe sphere rotating in 3D"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 5))
        cx, cy = width / 2, height / 2
        speed = params.speed
        r_sphere = min(width, height) * 0.35 * params.scale
        rings = max(4, params.line_count)
        segments = max(8, int(16 * params.density))
        thickness = max(1, params.line_thickness)

        ax = t * speed * 0.5
        ay = t * speed * 0.8

        cos_ax, sin_ax = math.cos(ax), math.sin(ax)
        cos_ay, sin_ay = math.cos(ay), math.sin(ay)

        def project(lat, lon):
            # Spherical to cartesian
            x = math.cos(lat) * math.cos(lon)
            y = math.sin(lat)
            z = math.cos(lat) * math.sin(lon)
            # Rotate
            x2 = x * cos_ay + z * sin_ay
            z2 = -x * sin_ay + z * cos_ay
            y2 = y * cos_ax - z2 * sin_ax
            z3 = y * sin_ax + z2 * cos_ax
            # Project
            d = 3.0 + z3
            if d < 0.1:
                d = 0.1
            px = cx + x2 / d * r_sphere * 2.5
            py = cy + y2 / d * r_sphere * 2.5
            return px, py, z3

        # Draw latitude rings
        for ring_i in range(rings):
            lat = -math.pi / 2 + (ring_i + 1) / (rings + 1) * math.pi
            color_t = ring_i / max(rings - 1, 1)
            r, g, b = _get_palette_color(params.colors, color_t)
            prev = None
            for seg_i in range(segments + 1):
                lon = seg_i / segments * 2 * math.pi
                px, py, pz = project(lat, lon)
                depth = max(0.2, (pz + 1.5) / 3.0)
                alpha = int(255 * params.intensity * depth)
                if prev:
                    pen = QPen(QColor(int(r * depth), int(g * depth), int(b * depth), alpha), thickness)
                    painter.setPen(pen)
                    painter.drawLine(QPointF(prev[0], prev[1]), QPointF(px, py))
                prev = (px, py)

        # Draw longitude lines
        for seg_i in range(segments):
            lon = seg_i / segments * 2 * math.pi
            color_t = seg_i / max(segments - 1, 1)
            r, g, b = _get_palette_color(params.colors, color_t)
            prev = None
            for ring_i in range(rings * 2 + 1):
                lat = -math.pi / 2 + ring_i / (rings * 2) * math.pi
                px, py, pz = project(lat, lon)
                depth = max(0.2, (pz + 1.5) / 3.0)
                alpha = int(255 * params.intensity * depth)
                if prev:
                    pen = QPen(QColor(int(r * depth), int(g * depth), int(b * depth), alpha), thickness)
                    painter.setPen(pen)
                    painter.drawLine(QPointF(prev[0], prev[1]), QPointF(px, py))
                prev = (px, py)


# ---------------------------------------------------------------------------
#  3D Tunnel Rings
# ---------------------------------------------------------------------------

class TunnelRingsEffect(BaseVisualEffect):
    name = "3D Tunnel"
    description = "Flying through a tunnel of receding rings"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 5))
        cx, cy = width / 2, height / 2
        speed = params.speed * 1.5
        num_rings = max(5, params.line_count * 2)
        segments = 36
        thickness = max(1, params.line_thickness)

        for ring_i in range(num_rings):
            # Ring depth cycles with time
            z = ((ring_i / num_rings) + t * speed * 0.1) % 1.0
            if z < 0.01:
                z = 0.01
            # Perspective scale
            scale = 1.0 / (z * 3.0 + 0.3)
            radius = min(cx, cy) * 0.8 * scale * params.scale
            alpha_f = max(0.0, 1.0 - z) * params.intensity

            color_t = (ring_i / num_rings + t * speed * 0.05) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)

            # Slight wobble
            wobble_x = math.sin(t * speed * 0.3 + ring_i * 0.5) * 20 * z
            wobble_y = math.cos(t * speed * 0.4 + ring_i * 0.7) * 15 * z
            rcx = cx + wobble_x
            rcy = cy + wobble_y

            pen = QPen(QColor(int(r * alpha_f), int(g * alpha_f), int(b * alpha_f),
                              int(255 * alpha_f)), max(1, int(thickness * scale * 0.5)))
            painter.setPen(pen)

            prev = None
            for seg in range(segments + 1):
                angle = seg / segments * 2 * math.pi
                px = rcx + math.cos(angle) * radius
                py = rcy + math.sin(angle) * radius
                if prev:
                    painter.drawLine(QPointF(prev[0], prev[1]), QPointF(px, py))
                prev = (px, py)


# ---------------------------------------------------------------------------
#  Emoji Rain
# ---------------------------------------------------------------------------

class EmojiRainEffect(BaseVisualEffect):
    name = "Emoji Rain"
    description = "Falling emojis and symbols raining down the screen"

    _EMOJI_SETS = {
        'party': ['🎉', '🎊', '🥳', '🎈', '🎆', '✨', '💫', '⭐'],
        'hearts': ['❤️', '💛', '💚', '💙', '💜', '🧡', '💖', '💝'],
        'nature': ['🌸', '🌺', '🍀', '🌿', '🌻', '🌹', '🍃', '🌷'],
        'music': ['🎵', '🎶', '🎸', '🎹', '🥁', '🎷', '🎺', '🎻'],
        'space': ['🌟', '💫', '☄️', '🪐', '🌙', '⭐', '✨', '🚀'],
        'food': ['🍕', '🍔', '🌮', '🍩', '🍰', '🧁', '🍫', '🍪'],
        'faces': ['😀', '😎', '🥰', '😜', '🤩', '😇', '🤪', '😂'],
        'weather': ['⚡', '❄️', '🌈', '☀️', '🌊', '💨', '🔥', '💧'],
    }

    def __init__(self):
        super().__init__()
        self._drops: list[dict] = []
        self._initialized = False
        self._last_t = 0.0

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QFont
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))

        dt = t - self._last_t if self._initialized else 0.016
        self._last_t = t
        self._initialized = True
        dt = min(dt, 0.05)

        speed = params.speed
        count = max(10, params.particle_count)

        # Pick emoji set from custom param or cycle
        set_name = params.custom.get('emoji_set', 'party')
        emojis = self._EMOJI_SETS.get(set_name, self._EMOJI_SETS['party'])

        # Spawn new drops
        while len(self._drops) < count:
            self._drops.append({
                'x': random.uniform(0, width),
                'y': random.uniform(-height * 0.3, 0),
                'vy': random.uniform(60, 200) * speed,
                'size': random.randint(14, 36),
                'emoji': random.choice(emojis),
                'rotation': random.uniform(0, 360),
                'rot_speed': random.uniform(-90, 90),
                'wobble_phase': random.uniform(0, math.pi * 2),
                'wobble_amp': random.uniform(10, 40),
            })

        alive = []
        for drop in self._drops:
            drop['y'] += drop['vy'] * dt
            drop['rotation'] += drop['rot_speed'] * dt
            drop['x'] += math.sin(t * 2 + drop['wobble_phase']) * drop['wobble_amp'] * dt

            if drop['y'] > height + 50:
                # Respawn at top
                drop['y'] = random.uniform(-60, -10)
                drop['x'] = random.uniform(0, width)
                drop['emoji'] = random.choice(emojis)

            alive.append(drop)

            # Draw emoji
            font = QFont("Segoe UI Emoji", drop['size'])
            painter.setFont(font)

            alpha = int(255 * params.intensity)
            # Color tint from palette
            frac = (drop['y'] / height) % 1.0
            r, g, b = _get_palette_color(params.colors, frac)
            painter.setPen(QColor(r, g, b, alpha))

            painter.save()
            painter.translate(drop['x'], drop['y'])
            painter.rotate(drop['rotation'])
            painter.drawText(QPointF(0, 0), drop['emoji'])
            painter.restore()

        self._drops = alive


# ---------------------------------------------------------------------------
#  Floating Shapes
# ---------------------------------------------------------------------------

class FloatingShapesEffect(BaseVisualEffect):
    name = "Floating Shapes"
    description = "Geometric shapes floating and rotating with depth"

    def __init__(self):
        super().__init__()
        self._shapes: list[dict] = []
        self._initialized = False
        self._last_t = 0.0

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QBrush, QPolygonF
        from PyQt6.QtCore import QPointF, QRectF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 5))

        dt = t - self._last_t if self._initialized else 0.016
        self._last_t = t
        self._initialized = True
        dt = min(dt, 0.05)

        count = max(8, params.particle_count // 3)
        speed = params.speed

        # Initialize shapes
        while len(self._shapes) < count:
            self._shapes.append(self._make_shape(width, height))

        for shape in self._shapes:
            shape['x'] += shape['vx'] * speed * dt
            shape['y'] += shape['vy'] * speed * dt
            shape['z'] += shape['vz'] * speed * dt
            shape['angle'] += shape['rot_speed'] * speed * dt

            # Wrap around
            if shape['x'] < -80: shape['x'] = width + 80
            if shape['x'] > width + 80: shape['x'] = -80
            if shape['y'] < -80: shape['y'] = height + 80
            if shape['y'] > height + 80: shape['y'] = -80
            if shape['z'] < 0.1 or shape['z'] > 2.0:
                shape['vz'] = -shape['vz']

            # Depth-based scale
            depth_scale = 1.0 / (shape['z'] * 0.5 + 0.5)
            size = shape['size'] * depth_scale * params.scale
            alpha = max(20, int(220 * depth_scale * params.intensity))
            color_t = shape['color_t']
            r, g, b = _get_palette_color(params.colors, color_t)

            painter.save()
            painter.translate(shape['x'], shape['y'])
            painter.rotate(shape['angle'])

            pen = QPen(QColor(r, g, b, alpha), max(1, int(2 * depth_scale)))
            painter.setPen(pen)
            fill_alpha = max(10, alpha // 3)
            painter.setBrush(QBrush(QColor(r, g, b, fill_alpha)))

            s = size
            kind = shape['kind']
            if kind == 'circle':
                painter.drawEllipse(QPointF(0, 0), s, s)
            elif kind == 'square':
                painter.drawRect(QRectF(-s, -s, s * 2, s * 2))
            elif kind == 'triangle':
                poly = QPolygonF([
                    QPointF(0, -s),
                    QPointF(-s * 0.866, s * 0.5),
                    QPointF(s * 0.866, s * 0.5),
                ])
                painter.drawPolygon(poly)
            elif kind == 'diamond':
                poly = QPolygonF([
                    QPointF(0, -s), QPointF(s * 0.7, 0),
                    QPointF(0, s), QPointF(-s * 0.7, 0),
                ])
                painter.drawPolygon(poly)
            elif kind == 'star':
                pts = []
                for i_pt in range(10):
                    a = i_pt / 10 * 2 * math.pi - math.pi / 2
                    r_pt = s if i_pt % 2 == 0 else s * 0.4
                    pts.append(QPointF(math.cos(a) * r_pt, math.sin(a) * r_pt))
                painter.drawPolygon(QPolygonF(pts))
            elif kind == 'hexagon':
                pts = [QPointF(math.cos(i_h / 6 * 2 * math.pi) * s,
                               math.sin(i_h / 6 * 2 * math.pi) * s) for i_h in range(6)]
                painter.drawPolygon(QPolygonF(pts))

            painter.restore()

    def _make_shape(self, w, h):
        return {
            'x': random.uniform(0, w),
            'y': random.uniform(0, h),
            'z': random.uniform(0.3, 1.5),
            'vx': random.uniform(-40, 40),
            'vy': random.uniform(-40, 40),
            'vz': random.uniform(-0.1, 0.1),
            'angle': random.uniform(0, 360),
            'rot_speed': random.uniform(-60, 60),
            'size': random.uniform(15, 50),
            'kind': random.choice(['circle', 'square', 'triangle', 'diamond', 'star', 'hexagon']),
            'color_t': random.random(),
        }


# ---------------------------------------------------------------------------
#  Prism / Triangular 3D Prism
# ---------------------------------------------------------------------------

class PrismEffect(BaseVisualEffect):
    name = "3D Prism"
    description = "Rotating triangular prism with light refraction colors"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QLinearGradient, QBrush
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 5))
        cx, cy = width / 2, height / 2
        speed = params.speed
        sc = min(width, height) * 0.3 * params.scale

        # Triangular prism: 6 vertices (2 triangles connected)
        # Front triangle and back triangle
        verts_local = [
            # Front face (z = -1)
            (0, -1, -1), (-0.866, 0.5, -1), (0.866, 0.5, -1),
            # Back face (z = 1)
            (0, -1, 1), (-0.866, 0.5, 1), (0.866, 0.5, 1),
        ]
        edges = [
            (0,1),(1,2),(2,0),  # front
            (3,4),(4,5),(5,3),  # back
            (0,3),(1,4),(2,5),  # connecting
        ]
        faces = [
            [0, 1, 2],     # front
            [3, 4, 5],     # back
            [0, 1, 4, 3],  # left
            [1, 2, 5, 4],  # bottom
            [2, 0, 3, 5],  # right
        ]

        ax = t * speed * 0.6
        ay = t * speed * 1.0
        cos_x, sin_x = math.cos(ax), math.sin(ax)
        cos_y, sin_y = math.cos(ay), math.sin(ay)

        def rotate_project(x, y, z):
            y2 = y * cos_x - z * sin_x
            z2 = y * sin_x + z * cos_x
            x2 = x * cos_y + z2 * sin_y
            z3 = -x * sin_y + z2 * cos_y
            d = 4.0 + z3
            if d < 0.1: d = 0.1
            return cx + x2 / d * sc * 3, cy + y2 / d * sc * 3, z3

        projected = [rotate_project(*v) for v in verts_local]

        # Draw filled faces with transparency (sorted by average z for painter's algo)
        face_depths = []
        for fi, face in enumerate(faces):
            avg_z = sum(projected[vi][2] for vi in face) / len(face)
            face_depths.append((avg_z, fi, face))
        face_depths.sort(key=lambda f: f[0])  # far to near

        for avg_z, fi, face in face_depths:
            color_t = (fi / len(faces) + t * speed * 0.1) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)
            depth = max(0.2, min(1.0, (2.0 - avg_z) / 4.0))
            alpha = int(120 * params.intensity * depth)

            from PyQt6.QtGui import QPolygonF
            poly_pts = [QPointF(projected[vi][0], projected[vi][1]) for vi in face]
            poly = QPolygonF(poly_pts)
            painter.setPen(QPen(QColor(r, g, b, min(255, alpha + 60)), 2))
            painter.setBrush(QBrush(QColor(r, g, b, alpha)))
            painter.drawPolygon(poly)

        # Spectral refraction beams emanating from prism
        beam_count = 7
        colors_rainbow = ['#ff0000', '#ff7700', '#ffff00', '#00ff00', '#0099ff', '#0000ff', '#8800ff']
        # Find rightmost vertex
        rightmost = max(projected, key=lambda p: p[0])
        for bi in range(beam_count):
            angle = -0.4 + bi * 0.12
            length = min(width, height) * 0.5 * params.intensity
            ex = rightmost[0] + math.cos(angle) * length
            ey = rightmost[1] + math.sin(angle) * length
            rc, gc, bc = _hex_to_rgb(colors_rainbow[bi % len(colors_rainbow)])
            pen = QPen(QColor(rc, gc, bc, int(140 * params.intensity)), 2)
            painter.setPen(pen)
            painter.drawLine(QPointF(rightmost[0], rightmost[1]), QPointF(ex, ey))


# ---------------------------------------------------------------------------
#  Particle Galaxy / Spiral
# ---------------------------------------------------------------------------

class GalaxyEffect(BaseVisualEffect):
    name = "Galaxy"
    description = "Swirling galaxy of stars with spiral arms"

    def __init__(self):
        super().__init__()
        self._stars: list[dict] = []
        self._initialized = False

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 5))
        cx, cy = width / 2, height / 2
        speed = params.speed
        count = max(50, params.particle_count * 2)
        num_arms = max(2, params.line_count)

        # Initialize stars
        while len(self._stars) < count:
            arm = random.randint(0, num_arms - 1)
            dist = random.uniform(0.05, 1.0)
            spread = random.gauss(0, 0.15)
            self._stars.append({
                'arm': arm,
                'dist': dist,
                'spread': spread,
                'spread_y': random.gauss(0, 0.1),
                'brightness': random.uniform(0.3, 1.0),
                'size': random.randint(1, 3),
            })

        max_radius = min(width, height) * 0.4 * params.scale

        for star in self._stars:
            arm_angle = star['arm'] / num_arms * 2 * math.pi
            # Spiral: angle increases with distance
            spiral_angle = arm_angle + star['dist'] * math.pi * 2.5 + t * speed * 0.5
            r_dist = star['dist'] * max_radius

            x = cx + math.cos(spiral_angle) * r_dist + star['spread'] * max_radius * 0.5
            y = cy + math.sin(spiral_angle) * r_dist * 0.6 + star['spread_y'] * max_radius * 0.3

            brightness = star['brightness'] * params.intensity
            # Color based on distance from center
            color_t = star['dist']
            r, g, b = _get_palette_color(params.colors, color_t)
            r = int(r * brightness)
            g = int(g * brightness)
            b = int(b * brightness)

            s = star['size']
            pen = QPen(QColor(r, g, b), s)
            painter.setPen(pen)
            painter.drawPoint(QPointF(x, y))

        # Bright center glow
        for glow_r in range(20, 0, -3):
            alpha = int(30 * params.intensity * (1.0 - glow_r / 20))
            r, g, b = _get_palette_color(params.colors, 0.0)
            painter.setPen(QPen(QColor(0, 0, 0, 0)))
            painter.setBrush(QColor(r, g, b, alpha))
            painter.drawEllipse(QPointF(cx, cy), glow_r * params.scale, glow_r * params.scale * 0.6)


# ---------------------------------------------------------------------------
#  Morphing Blobs / Metaballs
# ---------------------------------------------------------------------------

class MetaballsEffect(BaseVisualEffect):
    name = "Metaballs"
    description = "Organic morphing blobs that merge and split"

    def __init__(self):
        super().__init__()
        self._blobs: list[dict] = []
        self._initialized = False

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QRadialGradient, QBrush, QPen
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        speed = params.speed
        count = max(3, min(10, params.particle_count // 10))

        if not self._initialized or len(self._blobs) != count:
            self._blobs = []
            for i in range(count):
                self._blobs.append({
                    'cx_phase': random.uniform(0, math.pi * 2),
                    'cy_phase': random.uniform(0, math.pi * 2),
                    'cx_speed': random.uniform(0.3, 0.9),
                    'cy_speed': random.uniform(0.3, 0.9),
                    'cx_radius': random.uniform(0.15, 0.35),
                    'cy_radius': random.uniform(0.15, 0.35),
                    'base_size': random.uniform(0.1, 0.25),
                    'color_idx': i / count,
                })
            self._initialized = True

        painter.setPen(QPen(QColor(0, 0, 0, 0)))

        for blob in self._blobs:
            bx = width * (0.5 + math.sin(t * speed * blob['cx_speed'] + blob['cx_phase']) * blob['cx_radius'])
            by = height * (0.5 + math.cos(t * speed * blob['cy_speed'] + blob['cy_phase']) * blob['cy_radius'])
            # Pulsing size
            base = min(width, height) * blob['base_size'] * params.scale
            pulse = 1.0 + 0.2 * math.sin(t * speed * 2 + blob['cx_phase'])
            radius = base * pulse

            color_t = (blob['color_idx'] + t * speed * 0.05) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)

            # Radial gradient for soft glow
            grad = QRadialGradient(QPointF(bx, by), radius)
            alpha_c = int(200 * params.intensity)
            grad.setColorAt(0.0, QColor(r, g, b, alpha_c))
            grad.setColorAt(0.4, QColor(r, g, b, int(alpha_c * 0.6)))
            grad.setColorAt(1.0, QColor(r, g, b, 0))

            painter.setBrush(QBrush(grad))
            painter.drawEllipse(QPointF(bx, by), radius, radius)


# ---------------------------------------------------------------------------
#  Particle Vortex / Tornado
# ---------------------------------------------------------------------------

class VortexEffect(BaseVisualEffect):
    name = "Vortex"
    description = "Particles spiraling inward like a tornado"

    def __init__(self):
        super().__init__()
        self._particles: list[dict] = []
        self._initialized = False

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QBrush
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 5))
        cx, cy = width / 2, height / 2
        speed = params.speed
        count = max(40, params.particle_count)
        max_r = min(width, height) * 0.45 * params.scale

        while len(self._particles) < count:
            self._particles.append({
                'angle': random.uniform(0, 2 * math.pi),
                'dist': random.uniform(0.3, 1.0),
                'height': random.uniform(0, 1.0),
                'speed_mult': random.uniform(0.7, 1.3),
                'size': random.uniform(2, 6),
                'color_t': random.random(),
            })
        self._initialized = True

        for p in self._particles:
            # Spiral inward
            p['dist'] -= 0.15 * speed * 0.016 * p['speed_mult']
            if p['dist'] < 0.02:
                p['dist'] = random.uniform(0.8, 1.0)
                p['angle'] = random.uniform(0, 2 * math.pi)
                p['height'] = random.uniform(0, 1.0)

            # Rotate faster as particles get closer
            rot_speed = speed * 3.0 / max(p['dist'], 0.1)
            p['angle'] += rot_speed * 0.016 * p['speed_mult']
            p['height'] += 0.3 * speed * 0.016

            if p['height'] > 1.0:
                p['height'] = 0.0
                p['dist'] = random.uniform(0.8, 1.0)

            # 3D projection — funnel shape
            r = p['dist'] * max_r * (0.3 + 0.7 * (1.0 - p['height']))
            x = cx + math.cos(p['angle']) * r
            y_base = cy + math.sin(p['angle']) * r * 0.4  # flatten for perspective
            y = y_base - p['height'] * height * 0.4

            brightness = params.intensity * (0.3 + 0.7 * p['dist'])
            r_c, g_c, b_c = _get_palette_color(params.colors, p['color_t'])
            r_c = int(r_c * brightness)
            g_c = int(g_c * brightness)
            b_c = int(b_c * brightness)

            size = p['size'] * (0.5 + 0.5 * p['dist']) * params.scale
            painter.setPen(QPen(QColor(0, 0, 0, 0)))
            painter.setBrush(QBrush(QColor(r_c, g_c, b_c, int(200 * brightness))))
            painter.drawEllipse(QPointF(x, y), size, size)


# ---------------------------------------------------------------------------
#  Wave Grid (3D perspective grid with sine waves)
# ---------------------------------------------------------------------------

class WaveGridEffect(BaseVisualEffect):
    name = "Wave Grid"
    description = "3D perspective grid surface with animated waves"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 5))
        speed = params.speed
        grid_size = max(8, int(params.line_count * 4))
        thickness = max(1, params.line_thickness)

        cx, cy = width / 2, height * 0.6
        scale_x = width * 0.8 / grid_size
        scale_y = height * 0.3 / grid_size
        amp = 30 * params.scale

        def get_y_offset(gx, gz):
            """Calculate wave height at grid position."""
            return (math.sin(gx * 0.4 + t * speed * 2.0) * amp +
                    math.sin(gz * 0.5 + t * speed * 1.5) * amp * 0.6 +
                    math.sin((gx + gz) * 0.3 + t * speed) * amp * 0.3)

        def project(gx, gz):
            """Project 3D grid point to 2D screen."""
            wave_y = get_y_offset(gx, gz)
            # Perspective
            depth = gz / grid_size
            persp = 0.3 + 0.7 * depth
            sx = cx + (gx - grid_size / 2) * scale_x * persp
            sy = cy - wave_y * persp + (gz - grid_size / 2) * scale_y
            return sx, sy, depth

        # Draw grid lines (back to front for proper overlap)
        for gz in range(grid_size):
            for gx in range(grid_size):
                x1, y1, d1 = project(gx, gz)

                color_t = (gx / grid_size + t * speed * 0.1) % 1.0
                r, g, b = _get_palette_color(params.colors, color_t)
                alpha_f = max(0.2, d1) * params.intensity
                pen = QPen(QColor(int(r * alpha_f), int(g * alpha_f), int(b * alpha_f),
                                  int(255 * alpha_f)), thickness)
                painter.setPen(pen)

                # Horizontal line
                if gx < grid_size - 1:
                    x2, y2, _ = project(gx + 1, gz)
                    painter.drawLine(QPointF(x1, y1), QPointF(x2, y2))
                # Depth line
                if gz < grid_size - 1:
                    x2, y2, _ = project(gx, gz + 1)
                    painter.drawLine(QPointF(x1, y1), QPointF(x2, y2))


# ---------------------------------------------------------------------------
#  Neon Signs / Text Glow
# ---------------------------------------------------------------------------

class NeonSignEffect(BaseVisualEffect):
    name = "Neon Sign"
    description = "Glowing neon shapes and symbols with flicker"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QFont, QRadialGradient, QBrush
        from PyQt6.QtCore import QPointF, QRectF

        painter.fillRect(0, 0, width, height, QColor(5, 5, 15))
        speed = params.speed
        num_signs = max(2, params.line_count)

        symbols = ['★', '♦', '●', '▲', '♥', '◆', '⬟', '✦']

        for i in range(num_signs):
            # Position each sign
            sx = width * (0.15 + 0.7 * (i / max(num_signs - 1, 1)))
            sy = height * (0.3 + 0.15 * math.sin(t * speed * 0.5 + i * 1.5))
            size = min(width, height) * 0.08 * params.scale

            color_t = (i / num_signs + t * speed * 0.05) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)

            # Flicker
            flicker_seed = int(t * 8 + i * 100)
            random.seed(flicker_seed)
            flicker = 0.7 + 0.3 * random.random()
            random.seed()  # reset seed
            brightness = params.intensity * flicker

            # Outer glow
            glow_radius = size * 2.5
            grad = QRadialGradient(QPointF(sx, sy), glow_radius)
            ga = int(60 * brightness)
            grad.setColorAt(0.0, QColor(r, g, b, ga))
            grad.setColorAt(0.5, QColor(r, g, b, ga // 3))
            grad.setColorAt(1.0, QColor(r, g, b, 0))
            painter.setPen(QPen(QColor(0, 0, 0, 0)))
            painter.setBrush(QBrush(grad))
            painter.drawEllipse(QPointF(sx, sy), glow_radius, glow_radius)

            # Draw symbol
            font = QFont("Segoe UI Symbol", int(size))
            font.setBold(True)
            painter.setFont(font)
            alpha = int(255 * brightness)
            painter.setPen(QColor(r, g, b, alpha))
            symbol = symbols[i % len(symbols)]
            painter.drawText(QRectF(sx - size, sy - size, size * 2, size * 2), 0x0084, symbol)

            # Inner bright core
            core_r = size * 0.3
            grad2 = QRadialGradient(QPointF(sx, sy), core_r)
            grad2.setColorAt(0.0, QColor(255, 255, 255, int(100 * brightness)))
            grad2.setColorAt(1.0, QColor(r, g, b, 0))
            painter.setBrush(QBrush(grad2))
            painter.drawEllipse(QPointF(sx, sy), core_r, core_r)


# ---------------------------------------------------------------------------
#  Fractal Tree
# ---------------------------------------------------------------------------

class FractalTreeEffect(BaseVisualEffect):
    name = "Fractal Tree"
    description = "Growing fractal tree with swaying branches"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 5))
        speed = params.speed
        max_depth = max(4, min(10, params.line_count + 3))
        base_length = height * 0.22 * params.scale
        thickness_base = max(2, params.line_thickness * 2)

        # Growth animation (loops)
        growth = (math.sin(t * speed * 0.3) + 1.0) / 2.0 * 0.3 + 0.7

        start_x = width / 2
        start_y = height * 0.9

        self._draw_branch(painter, start_x, start_y, -math.pi / 2,
                          base_length * growth, max_depth, 0, t, speed,
                          params, thickness_base)

    def _draw_branch(self, painter, x, y, angle, length, depth, branch_idx,
                     t, speed, params, thickness):
        if depth <= 0 or length < 2:
            return

        from PyQt6.QtGui import QColor, QPen
        from PyQt6.QtCore import QPointF

        # Sway
        sway = math.sin(t * speed * 1.5 + depth * 0.8 + branch_idx * 0.3) * 0.08

        ex = x + math.cos(angle + sway) * length
        ey = y + math.sin(angle + sway) * length

        # Color gradient from trunk to tips
        color_t = 1.0 - depth / 10
        r, g, b = _get_palette_color(params.colors, color_t)
        alpha = int(255 * params.intensity * max(0.4, depth / 10))
        pen = QPen(QColor(r, g, b, alpha), max(1, int(thickness)))
        painter.setPen(pen)
        painter.drawLine(QPointF(x, y), QPointF(ex, ey))

        # Branch into two
        spread = 0.45 + 0.1 * math.sin(t * speed * 0.5 + depth)
        shrink = 0.68
        self._draw_branch(painter, ex, ey, angle - spread, length * shrink,
                          depth - 1, branch_idx * 2, t, speed, params, thickness * 0.7)
        self._draw_branch(painter, ex, ey, angle + spread, length * shrink,
                          depth - 1, branch_idx * 2 + 1, t, speed, params, thickness * 0.7)

        # Optional third branch at deeper levels
        if depth > 3 and depth % 2 == 0:
            self._draw_branch(painter, ex, ey, angle + sway * 2, length * shrink * 0.7,
                              depth - 2, branch_idx * 3, t, speed, params, thickness * 0.5)


# ---------------------------------------------------------------------------
#  Pixel Mosaic / Retro Blocks
# ---------------------------------------------------------------------------

class PixelMosaicEffect(BaseVisualEffect):
    name = "Pixel Mosaic"
    description = "Retro pixel blocks that shift and change color"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor
        from PyQt6.QtCore import QRectF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        speed = params.speed
        block_size = max(8, int(40 / max(0.5, params.density)))
        cols = max(1, width // block_size + 1)
        rows = max(1, height // block_size + 1)

        for row in range(rows):
            for col in range(cols):
                # Each block has a unique animated pattern
                # Use deterministic noise based on position and time
                seed_val = col * 137 + row * 311
                phase = (seed_val % 100) / 100.0
                wave = math.sin(t * speed * 2.0 + col * 0.3 + row * 0.4 + phase * math.pi * 2)
                wave2 = math.sin(t * speed * 1.3 - col * 0.5 + row * 0.2)

                brightness = max(0.0, min(1.0, (wave * 0.5 + 0.5) * (wave2 * 0.3 + 0.7)))
                brightness *= params.intensity

                if brightness < 0.05:
                    continue

                color_t = ((col + row) / (cols + rows) + t * speed * 0.05) % 1.0
                r, g, b = _get_palette_color(params.colors, color_t)
                r = int(r * brightness)
                g = int(g * brightness)
                b = int(b * brightness)

                x = col * block_size
                y = row * block_size
                painter.fillRect(QRectF(x, y, block_size - 1, block_size - 1),
                                 QColor(r, g, b))


# ---------------------------------------------------------------------------
#  Northern Lights / Curtain
# ---------------------------------------------------------------------------

class NorthernLightsEffect(BaseVisualEffect):
    name = "Northern Lights"
    description = "Shimmering curtains of light like the aurora borealis"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QPainterPath, QLinearGradient, QBrush
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 2, 10))
        speed = params.speed
        num_curtains = max(2, params.line_count)

        for c_idx in range(num_curtains):
            phase = c_idx * 1.5
            color_t = (c_idx / num_curtains + t * speed * 0.03) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)

            path = QPainterPath()
            steps = 60
            base_y = height * (0.1 + 0.15 * c_idx)

            # Build a flowing curtain shape
            first = True
            bottom_points = []
            for i in range(steps + 1):
                frac = i / steps
                x = frac * width

                # Multiple sine waves for organic movement
                y_top = base_y + (
                    math.sin(frac * 3 + t * speed * 0.8 + phase) * height * 0.08 +
                    math.sin(frac * 7 + t * speed * 1.2 + phase * 2) * height * 0.03 +
                    math.sin(frac * 1.5 - t * speed * 0.5) * height * 0.05
                )
                # Curtain drapes down
                drape = height * 0.15 * params.scale * (
                    0.5 + 0.5 * math.sin(frac * 5 + t * speed * 0.6 + phase)
                )
                y_bottom = y_top + drape + height * 0.05

                if first:
                    path.moveTo(x, y_top)
                    first = False
                else:
                    path.lineTo(x, y_top)
                bottom_points.append((x, y_bottom))

            # Close path along bottom
            for x_b, y_b in reversed(bottom_points):
                path.lineTo(x_b, y_b)
            path.closeSubpath()

            # Gradient fill
            grad = QLinearGradient(QPointF(0, base_y), QPointF(0, base_y + height * 0.3))
            alpha_top = int(100 * params.intensity)
            alpha_bot = int(20 * params.intensity)
            grad.setColorAt(0.0, QColor(r, g, b, alpha_top))
            grad.setColorAt(0.5, QColor(r, g, b, int(alpha_top * 0.6)))
            grad.setColorAt(1.0, QColor(r, g, b, alpha_bot))

            painter.setPen(QPen(QColor(r, g, b, int(alpha_top * 0.8)), 1))
            painter.setBrush(QBrush(grad))
            painter.drawPath(path)

        # Scatter a few stars in the background
        random.seed(42)
        for _ in range(40):
            sx = random.uniform(0, width)
            sy = random.uniform(0, height * 0.3)
            twinkle = 0.3 + 0.7 * abs(math.sin(t * 2 + sx * 0.01 + sy * 0.02))
            alpha = int(180 * twinkle * params.intensity)
            painter.setPen(QPen(QColor(255, 255, 255, alpha), 1))
            painter.drawPoint(QPointF(sx, sy))
        random.seed()


# ---------------------------------------------------------------------------
#  Scrolling Text Marquee
# ---------------------------------------------------------------------------

class ScrollingTextEffect(BaseVisualEffect):
    name = "Scrolling Text"
    description = "Horizontally scrolling text marquee — set text in Custom Text field"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QFont, QPen, QLinearGradient, QBrush
        from PyQt6.QtCore import QRectF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        speed = params.speed
        text = params.custom.get('text', '') or "HELLO WORLD"

        font_size = int(min(width, height) * 0.25 * params.scale)
        font = QFont("Segoe UI", max(font_size, 16))
        font.setBold(True)
        painter.setFont(font)
        fm = painter.fontMetrics()
        text_width = fm.horizontalAdvance(text)
        text_height = fm.height()

        # Scroll position — loops across
        total_scroll = width + text_width
        x = width - ((t * speed * 150) % total_scroll)
        y = (height + text_height) / 2 - fm.descent()

        # Draw glow shadow
        for offset in (3, 2, 1):
            r, g, b = _get_palette_color(params.colors, (t * speed * 0.1) % 1.0)
            alpha = int(40 * params.intensity)
            painter.setPen(QColor(r, g, b, alpha))
            painter.drawText(QRectF(x - offset, y - text_height - offset,
                                     text_width + 2 * offset, text_height + 2 * offset),
                             0x0084, text)

        # Main text with palette color cycling per character
        cx = x
        for i, ch in enumerate(text):
            color_t = (i / max(len(text), 1) + t * speed * 0.2) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)
            alpha = int(255 * params.intensity)
            painter.setPen(QColor(r, g, b, alpha))
            wave_y = math.sin(t * speed * 4 + i * 0.5) * height * 0.03
            painter.drawText(QRectF(cx, y - text_height + wave_y, text_width, text_height),
                             0x0081, ch)
            cx += fm.horizontalAdvance(ch)


# ---------------------------------------------------------------------------
#  Countdown Timer
# ---------------------------------------------------------------------------

class CountdownTimerEffect(BaseVisualEffect):
    name = "Countdown"
    description = "Animated countdown timer — set seconds in Custom Text (default 10)"

    def __init__(self):
        super().__init__()
        self._start_wall: float | None = None
        self._particles: list[dict] = []

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QFont, QRadialGradient, QBrush, QPen
        from PyQt6.QtCore import QRectF, QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 10))
        speed = params.speed

        # Parse starting number from custom text
        raw = (params.custom.get('text', '') or '').strip()
        try:
            start_num = max(1, int(raw)) if raw else 10
        except (ValueError, TypeError):
            start_num = 10

        # Use a self-resetting wall-clock counter so it always
        # counts down visibly no matter when you press play.
        if self._start_wall is None:
            self._start_wall = t
        elapsed = (t - self._start_wall) * speed
        total = float(start_num)
        remaining = max(0.0, total - elapsed)
        current_val = math.ceil(remaining) if remaining > 0 else 0
        frac_in_second = remaining % 1.0  # fraction within current tick

        # Auto-loop
        if remaining <= 0 and elapsed > total + 2.0:
            self._start_wall = t
            self._particles.clear()

        cx, cy = width / 2, height / 2
        ring_radius = min(width, height) * 0.35 * params.scale

        # Colour shifts from green → yellow → red as time drains
        urgency = 1.0 - remaining / total if total > 0 else 1.0
        r, g, b = _get_palette_color(params.colors, urgency)
        alpha = int(220 * params.intensity)

        # --- pulsing glow background ---
        pulse = 1.0 + 0.06 * math.sin(t * 6)
        grad = QRadialGradient(QPointF(cx, cy), ring_radius * 1.6 * pulse)
        grad.setColorAt(0.0, QColor(r, g, b, int(50 * params.intensity)))
        grad.setColorAt(1.0, QColor(0, 0, 0, 0))
        painter.setBrush(QBrush(grad))
        painter.setPen(QPen(QColor(0, 0, 0, 0)))
        painter.drawEllipse(QPointF(cx, cy), ring_radius * 1.6, ring_radius * 1.6)

        # --- background ring (track) ---
        track_pen = QPen(QColor(40, 40, 50, int(120 * params.intensity)),
                         max(6, int(ring_radius * 0.07)))
        track_pen.setCapStyle(Qt.PenCapStyle.RoundCap)
        painter.setPen(track_pen)
        painter.setBrush(QBrush(QColor(0, 0, 0, 0)))
        arc_rect = QRectF(cx - ring_radius, cy - ring_radius,
                          ring_radius * 2, ring_radius * 2)
        painter.drawArc(arc_rect, 0, 360 * 16)

        # --- progress arc (remaining time) ---
        arc_pen_w = max(6, int(ring_radius * 0.07))
        arc_pen = QPen(QColor(r, g, b, alpha), arc_pen_w)
        arc_pen.setCapStyle(Qt.PenCapStyle.RoundCap)
        painter.setPen(arc_pen)
        remaining_frac = remaining / total if total > 0 else 0.0
        span = int(remaining_frac * 360 * 16)
        painter.drawArc(arc_rect, 90 * 16, -span)  # clockwise drain

        # --- bright dot at arc tip ---
        tip_angle = math.pi / 2 - (remaining_frac * math.pi * 2)
        dot_x = cx + ring_radius * math.cos(tip_angle)
        dot_y = cy - ring_radius * math.sin(tip_angle)
        painter.setPen(QPen(QColor(0, 0, 0, 0)))
        painter.setBrush(QBrush(QColor(255, 255, 255, alpha)))
        dot_r = arc_pen_w * 0.6
        painter.drawEllipse(QPointF(dot_x, dot_y), dot_r, dot_r)

        # --- number text with scale-bounce ---
        # bounce on each new tick
        bounce = 1.0 + 0.15 * max(0, math.sin(frac_in_second * math.pi))
        font_size = int(ring_radius * 1.0 * bounce)
        font = QFont("Segoe UI", max(font_size, 24))
        font.setBold(True)
        painter.setFont(font)

        if current_val == 0:
            display = "GO!"
            # Flash yellow/white
            flash = abs(math.sin(t * 8))
            tr = int(255 * flash + 200 * (1 - flash))
            tg = int(255 * flash + 200 * (1 - flash))
            tb = int(80 * flash)
            painter.setPen(QColor(tr, tg, tb, alpha))
        else:
            display = str(current_val)
            painter.setPen(QColor(r, g, b, alpha))

        # Shadow
        painter.save()
        painter.setPen(QColor(0, 0, 0, alpha // 2))
        painter.drawText(QRectF(3, 3, width, height), 0x0084, display)
        painter.restore()
        if current_val == 0:
            flash = abs(math.sin(t * 8))
            tr = int(255 * flash + 200 * (1 - flash))
            tg = int(255 * flash + 200 * (1 - flash))
            tb = int(80 * flash)
            painter.setPen(QColor(tr, tg, tb, alpha))
        else:
            painter.setPen(QColor(r, g, b, alpha))
        painter.drawText(QRectF(0, 0, width, height), 0x0084, display)

        # --- tiny floating sparks when GO! ---
        if current_val == 0:
            if len(self._particles) < 60:
                for _ in range(4):
                    ang = random.uniform(0, math.pi * 2)
                    vel = random.uniform(60, 200)
                    self._particles.append({
                        'x': cx, 'y': cy,
                        'vx': math.cos(ang) * vel,
                        'vy': math.sin(ang) * vel,
                        'life': random.uniform(0.4, 1.0), 'age': 0.0,
                    })
        alive = []
        for p in self._particles:
            p['x'] += p['vx'] * 0.016
            p['y'] += p['vy'] * 0.016
            p['vy'] += 100 * 0.016
            p['age'] += 0.016
            if p['age'] < p['life']:
                fade = 1.0 - p['age'] / p['life']
                pa = int(200 * fade * params.intensity)
                painter.setPen(QPen(QColor(255, 220, 80, pa), 2))
                painter.drawPoint(QPointF(p['x'], p['y']))
                alive.append(p)
        self._particles = alive


# ---------------------------------------------------------------------------
#  Text Wave
# ---------------------------------------------------------------------------

class TextWaveEffect(BaseVisualEffect):
    name = "Text Wave"
    description = "Each letter floats on a sine wave — set text in Custom Text field"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QFont
        from PyQt6.QtCore import QRectF

        painter.fillRect(0, 0, width, height, QColor(5, 5, 15))
        speed = params.speed
        text = params.custom.get('text', '') or "WAVE TEXT"

        font_size = int(min(width, height) * 0.15 * params.scale)
        font = QFont("Segoe UI", max(font_size, 18))
        font.setBold(True)
        painter.setFont(font)
        fm = painter.fontMetrics()

        total_w = sum(fm.horizontalAdvance(ch) for ch in text)
        start_x = (width - total_w) / 2
        base_y = height / 2

        for i, ch in enumerate(text):
            wave_offset = math.sin(t * speed * 3 + i * 0.6) * height * 0.12
            stretch = 1.0 + 0.15 * math.sin(t * speed * 2 + i * 0.4)

            color_t = (i / max(len(text), 1) + t * speed * 0.15) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)
            alpha = int(255 * params.intensity)

            # Shadow
            painter.setPen(QColor(r // 3, g // 3, b // 3, alpha // 2))
            ch_w = fm.horizontalAdvance(ch)
            painter.save()
            painter.translate(start_x + ch_w / 2, base_y + wave_offset + 3)
            painter.scale(1.0, stretch)
            painter.drawText(QRectF(-ch_w / 2, -fm.height() / 2, ch_w, fm.height()), 0x0084, ch)
            painter.restore()

            # Main letter
            painter.setPen(QColor(r, g, b, alpha))
            painter.save()
            painter.translate(start_x + ch_w / 2, base_y + wave_offset)
            painter.scale(1.0, stretch)
            painter.drawText(QRectF(-ch_w / 2, -fm.height() / 2, ch_w, fm.height()), 0x0084, ch)
            painter.restore()

            start_x += ch_w


# ---------------------------------------------------------------------------
#  Radar Sweep
# ---------------------------------------------------------------------------

class RadarSweepEffect(BaseVisualEffect):
    name = "Radar Sweep"
    description = "Rotating radar sweep beam with random blips"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QBrush, QConicalGradient, QRadialGradient
        from PyQt6.QtCore import QPointF, QRectF

        painter.fillRect(0, 0, width, height, QColor(0, 5, 0))
        speed = params.speed
        cx, cy = width / 2, height / 2
        radius = min(width, height) * 0.42 * params.scale
        angle = (t * speed * 60) % 360

        # Grid rings
        ring_pen = QPen(QColor(0, 80, 0, int(80 * params.intensity)), 1)
        painter.setPen(ring_pen)
        painter.setBrush(QBrush(QColor(0, 0, 0, 0)))
        for frac in (0.25, 0.5, 0.75, 1.0):
            r = radius * frac
            painter.drawEllipse(QPointF(cx, cy), r, r)

        # Cross-hairs
        painter.drawLine(QPointF(cx - radius, cy), QPointF(cx + radius, cy))
        painter.drawLine(QPointF(cx, cy - radius), QPointF(cx, cy + radius))

        # Sweep gradient (cone)
        r, g, b = _get_palette_color(params.colors, 0.3)
        cone = QConicalGradient(QPointF(cx, cy), -angle)
        cone.setColorAt(0.0, QColor(r, g, b, int(120 * params.intensity)))
        cone.setColorAt(0.08, QColor(r, g, b, int(40 * params.intensity)))
        cone.setColorAt(0.15, QColor(r, g, b, 0))
        cone.setColorAt(1.0, QColor(r, g, b, 0))
        painter.setPen(QPen(QColor(0, 0, 0, 0)))
        painter.setBrush(QBrush(cone))
        painter.drawEllipse(QPointF(cx, cy), radius, radius)

        # Sweep line
        angle_rad = math.radians(angle)
        lx = cx + radius * math.cos(angle_rad)
        ly = cy - radius * math.sin(angle_rad)
        painter.setPen(QPen(QColor(r, g, b, int(200 * params.intensity)), 2))
        painter.drawLine(QPointF(cx, cy), QPointF(lx, ly))

        # Blips (deterministic for given second)
        num_blips = max(3, params.particle_count // 10)
        random.seed(int(t * 0.5) * 7 + 99)
        for _ in range(num_blips):
            br = random.uniform(0.15, 0.95) * radius
            ba = random.uniform(0, 360)
            blip_age = (angle - ba) % 360
            if blip_age < 90:
                alpha = int((1.0 - blip_age / 90) * 255 * params.intensity)
                bx = cx + br * math.cos(math.radians(ba))
                by = cy - br * math.sin(math.radians(ba))
                grad = QRadialGradient(QPointF(bx, by), 6)
                grad.setColorAt(0.0, QColor(r, g, b, alpha))
                grad.setColorAt(1.0, QColor(r, g, b, 0))
                painter.setBrush(QBrush(grad))
                painter.setPen(QPen(QColor(0, 0, 0, 0)))
                painter.drawEllipse(QPointF(bx, by), 6, 6)
        random.seed()


# ---------------------------------------------------------------------------
#  Heartbeat / ECG
# ---------------------------------------------------------------------------

class HeartbeatEffect(BaseVisualEffect):
    name = "Heartbeat"
    description = "ECG-style heartbeat line with pulsing heart"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QFont, QRadialGradient, QBrush, QPainter as _QPainter
        from PyQt6.QtCore import QPointF, QRectF, Qt

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        speed = params.speed
        r, g, b = _get_palette_color(params.colors, 0.0)
        cy = height / 2

        # ECG waveform (repeating pattern)
        beat_period = 1.0 / speed
        # Draw an ECG-style trace
        pen = QPen(QColor(r, g, b, int(255 * params.intensity)), max(2, int(height * 0.008)))
        pen.setCapStyle(Qt.PenCapStyle.RoundCap)
        pen.setJoinStyle(Qt.PenJoinStyle.RoundJoin)
        painter.setPen(pen)

        step = max(2, int(width / 300))
        prev = None
        for px in range(0, width + step, step):
            # Map pixel position to time in the ECG cycle
            ecg_t = ((px / width * 2.0 - t * speed * 2.0) % 1.0)
            # ECG shape: flat → small bump → big spike → dip → flat
            if ecg_t < 0.0:
                ecg_t += 1.0
            if ecg_t < 0.35:
                yval = 0.0
            elif ecg_t < 0.40:
                f = (ecg_t - 0.35) / 0.05
                yval = 0.08 * math.sin(f * math.pi)
            elif ecg_t < 0.42:
                f = (ecg_t - 0.40) / 0.02
                yval = -0.05 * f
            elif ecg_t < 0.47:
                f = (ecg_t - 0.42) / 0.05
                yval = -0.05 + 0.75 * math.sin(f * math.pi)
            elif ecg_t < 0.52:
                f = (ecg_t - 0.47) / 0.05
                yval = -0.25 * math.sin(f * math.pi)
            elif ecg_t < 0.58:
                f = (ecg_t - 0.52) / 0.06
                yval = 0.12 * math.sin(f * math.pi)
            else:
                yval = 0.0

            current = QPointF(px, cy - yval * height * 0.5 * params.scale)
            if prev is not None:
                painter.drawLine(prev, current)
            prev = current

        # Pulsing heart at center
        beat_phase = (t * speed * 2.0) % 1.0
        if 0.42 < beat_phase < 0.52:
            pulse = 1.0 + 0.3 * math.sin((beat_phase - 0.42) / 0.1 * math.pi)
        else:
            pulse = 1.0

        heart_size = min(width, height) * 0.08 * params.scale * pulse
        hx, hy = width * 0.85, height * 0.2
        font = QFont("Segoe UI Symbol", int(heart_size))
        painter.setFont(font)
        painter.setPen(QColor(r, g, b, int(200 * params.intensity)))
        painter.drawText(QRectF(hx - heart_size, hy - heart_size,
                                heart_size * 2, heart_size * 2), 0x0084, "♥")


# ---------------------------------------------------------------------------
#  DNA Helix
# ---------------------------------------------------------------------------

class DNAHelixEffect(BaseVisualEffect):
    name = "DNA Helix"
    description = "Animated double-helix DNA strand"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QBrush, QRadialGradient, QPainter as _QPainter
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 15))
        speed = params.speed
        cx = width / 2
        helix_radius = min(width, height) * 0.2 * params.scale
        num_rungs = max(8, params.line_count * 3)
        strand_len = height * 1.4

        painter.setRenderHint(_QPainter.RenderHint.Antialiasing, True)

        for i in range(num_rungs):
            frac = i / num_rungs
            y = (frac * strand_len - t * speed * 100) % strand_len - strand_len * 0.1
            phase = frac * math.pi * 4 + t * speed * 3

            x1 = cx + helix_radius * math.sin(phase)
            x2 = cx - helix_radius * math.sin(phase)
            depth1 = (math.cos(phase) + 1) / 2  # 0–1 for z-ordering
            depth2 = 1.0 - depth1

            # Rung connecting the two strands
            rung_alpha = int(60 * params.intensity)
            painter.setPen(QPen(QColor(100, 100, 150, rung_alpha), 1))
            painter.drawLine(QPointF(x1, y), QPointF(x2, y))

            # Strand 1 ball
            color_t1 = (frac + t * speed * 0.1) % 1.0
            r1, g1, b1 = _get_palette_color(params.colors, color_t1)
            size1 = (4 + depth1 * 8) * params.scale
            alpha1 = int((0.3 + 0.7 * depth1) * 255 * params.intensity)
            grad1 = QRadialGradient(QPointF(x1, y), size1)
            grad1.setColorAt(0.0, QColor(min(r1 + 60, 255), min(g1 + 60, 255), min(b1 + 60, 255), alpha1))
            grad1.setColorAt(0.5, QColor(r1, g1, b1, alpha1))
            grad1.setColorAt(1.0, QColor(r1 // 2, g1 // 2, b1 // 2, 0))
            painter.setPen(QPen(QColor(0, 0, 0, 0)))
            painter.setBrush(QBrush(grad1))
            painter.drawEllipse(QPointF(x1, y), size1, size1)

            # Strand 2 ball
            color_t2 = (frac + 0.5 + t * speed * 0.1) % 1.0
            r2, g2, b2 = _get_palette_color(params.colors, color_t2)
            size2 = (4 + depth2 * 8) * params.scale
            alpha2 = int((0.3 + 0.7 * depth2) * 255 * params.intensity)
            grad2 = QRadialGradient(QPointF(x2, y), size2)
            grad2.setColorAt(0.0, QColor(min(r2 + 60, 255), min(g2 + 60, 255), min(b2 + 60, 255), alpha2))
            grad2.setColorAt(0.5, QColor(r2, g2, b2, alpha2))
            grad2.setColorAt(1.0, QColor(r2 // 2, g2 // 2, b2 // 2, 0))
            painter.setBrush(QBrush(grad2))
            painter.drawEllipse(QPointF(x2, y), size2, size2)


# ---------------------------------------------------------------------------
#  Morse Code Flasher
# ---------------------------------------------------------------------------

class MorseCodeEffect(BaseVisualEffect):
    name = "Morse Code"
    description = "Flashes text as Morse code light signals — set text in Custom Text"

    _MORSE = {
        'A': '.-', 'B': '-...', 'C': '-.-.', 'D': '-..', 'E': '.', 'F': '..-.',
        'G': '--.', 'H': '....', 'I': '..', 'J': '.---', 'K': '-.-', 'L': '.-..',
        'M': '--', 'N': '-.', 'O': '---', 'P': '.--.', 'Q': '--.-', 'R': '.-.',
        'S': '...', 'T': '-', 'U': '..-', 'V': '...-', 'W': '.--', 'X': '-..-',
        'Y': '-.--', 'Z': '--..', '0': '-----', '1': '.----', '2': '..---',
        '3': '...--', '4': '....-', '5': '.....', '6': '-....', '7': '--...',
        '8': '---..', '9': '----.', ' ': '/',
    }

    def _text_to_morse(self, text: str) -> list:
        """Return list of ('dot', 'dash', 'gap', 'word_gap') elements."""
        elements = []
        for ch in text.upper():
            code = self._MORSE.get(ch)
            if code is None:
                continue
            if code == '/':
                elements.append('word_gap')
                continue
            for j, symbol in enumerate(code):
                elements.append('dot' if symbol == '.' else 'dash')
                if j < len(code) - 1:
                    elements.append('symbol_gap')
            elements.append('char_gap')
        return elements

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QFont, QRadialGradient, QBrush, QPen
        from PyQt6.QtCore import QRectF, QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        speed = params.speed * 8
        text = params.custom.get('text', '') or "SOS"

        elements = self._text_to_morse(text)
        if not elements:
            elements = self._text_to_morse("SOS")

        # Timing: dot=1 unit, dash=3, symbol_gap=1, char_gap=3, word_gap=7
        durations = {'dot': 1, 'dash': 3, 'symbol_gap': 1, 'char_gap': 3, 'word_gap': 7}
        total_units = sum(durations.get(e, 1) for e in elements) + 3  # extra pause
        unit_duration = 1.0 / speed  # seconds per unit

        cycle_t = t % (total_units * unit_duration)
        unit_pos = cycle_t / unit_duration

        # Find which element we're in
        accumulated = 0.0
        is_on = False
        current_element = ''
        for elem in elements:
            dur = durations.get(elem, 1)
            if accumulated + dur > unit_pos:
                current_element = elem
                is_on = elem in ('dot', 'dash')
                break
            accumulated += dur

        r, g, b = _get_palette_color(params.colors, (t * 0.1) % 1.0)
        cx, cy = width / 2, height / 2

        if is_on:
            # Bright flash
            brightness = params.intensity
            grad = QRadialGradient(QPointF(cx, cy), min(width, height) * 0.5)
            grad.setColorAt(0.0, QColor(255, 255, 255, int(255 * brightness)))
            grad.setColorAt(0.3, QColor(r, g, b, int(200 * brightness)))
            grad.setColorAt(0.7, QColor(r, g, b, int(60 * brightness)))
            grad.setColorAt(1.0, QColor(0, 0, 0, 0))
            painter.setPen(QPen(QColor(0, 0, 0, 0)))
            painter.setBrush(QBrush(grad))
            painter.drawRect(0, 0, width, height)

        # Show the text and current morse at the bottom
        font = QFont("Consolas", max(int(height * 0.04), 10))
        painter.setFont(font)
        painter.setPen(QColor(r, g, b, int(150 * params.intensity)))
        morse_str = ' '.join(self._MORSE.get(c, '') for c in text.upper() if c in self._MORSE)
        painter.drawText(QRectF(0, height * 0.88, width, height * 0.12), 0x0084,
                         f"{text.upper()}   {morse_str}")


# ---------------------------------------------------------------------------
#  Retro Synthwave Grid
# ---------------------------------------------------------------------------

class RetroGridEffect(BaseVisualEffect):
    name = "Retro Grid"
    description = "80s synthwave perspective grid with a neon sun"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QLinearGradient, QBrush
        from PyQt6.QtCore import QPointF, QRectF

        # Sky gradient
        sky = QLinearGradient(QPointF(0, 0), QPointF(0, height))
        sky.setColorAt(0.0, QColor(10, 0, 30))
        sky.setColorAt(0.45, QColor(40, 0, 60))
        sky.setColorAt(0.55, QColor(80, 0, 80))
        sky.setColorAt(1.0, QColor(0, 0, 0))
        painter.fillRect(0, 0, width, height, QBrush(sky))

        speed = params.speed
        horizon_y = height * 0.5
        r, g, b = _get_palette_color(params.colors, 0.0)
        r2, g2, b2 = _get_palette_color(params.colors, 0.5)

        # Neon sun
        sun_cy = horizon_y - height * 0.08
        sun_radius = min(width, height) * 0.15 * params.scale
        sun_grad = QLinearGradient(QPointF(width / 2, sun_cy - sun_radius),
                                    QPointF(width / 2, sun_cy + sun_radius))
        sun_grad.setColorAt(0.0, QColor(255, 200, 50, int(220 * params.intensity)))
        sun_grad.setColorAt(0.5, QColor(255, 80, 80, int(200 * params.intensity)))
        sun_grad.setColorAt(1.0, QColor(180, 0, 180, int(180 * params.intensity)))
        painter.setPen(QPen(QColor(0, 0, 0, 0)))
        painter.setBrush(QBrush(sun_grad))
        painter.drawEllipse(QPointF(width / 2, sun_cy), sun_radius, sun_radius)

        # Sun scan-lines (horizontal bars cut through sun)
        for bar in range(5):
            bar_y = sun_cy - sun_radius + (bar + 1) * sun_radius * 2 / 6
            bar_h = sun_radius * 0.06
            painter.fillRect(QRectF(0, bar_y, width, bar_h), QColor(10, 0, 30))

        # Perspective grid
        alpha = int(180 * params.intensity)

        # Horizontal lines receding into distance
        num_hlines = 20
        for i in range(num_hlines):
            # Exponential spacing for perspective
            frac = (i / num_hlines + t * speed * 0.3) % 1.0
            y = horizon_y + (height * 0.5) * (frac ** 1.8)
            if y > height:
                continue
            line_alpha = int(alpha * (frac ** 0.5))
            painter.setPen(QPen(QColor(r, g, b, line_alpha), 1))
            painter.drawLine(QPointF(0, y), QPointF(width, y))

        # Vertical lines converging at vanishing point
        vp_x = width / 2
        num_vlines = 16
        for i in range(num_vlines + 1):
            x_bottom = (i / num_vlines) * width
            painter.setPen(QPen(QColor(r2, g2, b2, alpha // 2), 1))
            painter.drawLine(QPointF(vp_x, horizon_y), QPointF(x_bottom, height))


# ---------------------------------------------------------------------------
#  Sound Bars (EQ Visualizer)
# ---------------------------------------------------------------------------

class SoundBarsEffect(BaseVisualEffect):
    name = "Sound Bars"
    description = "Animated equalizer bars bouncing with simulated beats"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QLinearGradient, QBrush
        from PyQt6.QtCore import QRectF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        speed = params.speed
        num_bars = max(4, params.line_count * 3)
        bar_gap = width * 0.01
        total_gap = bar_gap * (num_bars + 1)
        bar_w = (width - total_gap) / num_bars
        if bar_w < 2:
            bar_w = 2

        for i in range(num_bars):
            # Generate pseudo-random oscillating height per bar
            freq1 = 0.8 + i * 0.3
            freq2 = 1.5 + i * 0.17
            freq3 = 2.2 + i * 0.41
            h_frac = (
                0.3 * abs(math.sin(t * speed * freq1 + i * 0.7)) +
                0.35 * abs(math.sin(t * speed * freq2 + i * 1.3)) +
                0.35 * abs(math.sin(t * speed * freq3 + i * 0.3))
            )
            # Add a "beat" pulse
            beat = abs(math.sin(t * speed * 2)) ** 4
            h_frac = min(1.0, h_frac + beat * 0.3)
            h_frac *= params.intensity

            bar_h = height * 0.85 * h_frac
            x = bar_gap + i * (bar_w + bar_gap)
            y = height - bar_h

            # Gradient per bar
            color_t = (i / num_bars + t * speed * 0.05) % 1.0
            r1, g1, b1 = _get_palette_color(params.colors, color_t)
            r2, g2, b2 = _get_palette_color(params.colors, (color_t + 0.3) % 1.0)

            grad = QLinearGradient(0, y, 0, height)
            grad.setColorAt(0.0, QColor(r2, g2, b2, 255))
            grad.setColorAt(0.5, QColor(r1, g1, b1, 230))
            grad.setColorAt(1.0, QColor(r1 // 2, g1 // 2, b1 // 2, 200))

            painter.setPen(QPen(QColor(0, 0, 0, 0)))
            painter.setBrush(QBrush(grad))
            if params.rounded:
                painter.drawRoundedRect(QRectF(x, y, bar_w, bar_h), bar_w * 0.3, bar_w * 0.3)
            else:
                painter.drawRect(QRectF(x, y, bar_w, bar_h))

            # Peak indicator (small bright block at top of bar)
            peak_h = max(2, bar_w * 0.2)
            painter.fillRect(QRectF(x, y - peak_h - 2, bar_w, peak_h),
                             QColor(255, 255, 255, int(200 * params.intensity)))


# ---------------------------------------------------------------------------
#  Text Explode / Assemble
# ---------------------------------------------------------------------------

class TextExplodeEffect(BaseVisualEffect):
    name = "Text Explode"
    description = "Text assembles from scattered particles then explodes — set Custom Text"

    def __init__(self):
        super().__init__()
        self._particles: list[dict] = []
        self._last_text = ""
        self._phase_duration = 3.0  # seconds per assemble/hold/explode cycle

    def _generate_target_positions(self, text, width, height, font_size):
        """Pre-compute target positions for each character."""
        from PyQt6.QtGui import QFont, QFontMetricsF
        font = QFont("Segoe UI", max(font_size, 16))
        font.setBold(True)
        fm = QFontMetricsF(font)
        total_w = fm.horizontalAdvance(text)
        start_x = (width - total_w) / 2
        targets = []
        cx = start_x
        for ch in text:
            ch_w = fm.horizontalAdvance(ch)
            targets.append({
                'char': ch,
                'target_x': cx + ch_w / 2,
                'target_y': height / 2,
                'scatter_x': random.uniform(0, width),
                'scatter_y': random.uniform(0, height),
                'rot': random.uniform(-180, 180),
            })
            cx += ch_w
        return targets

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QFont
        from PyQt6.QtCore import QRectF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        speed = params.speed
        text = params.custom.get('text', '') or "BOOM"

        font_size = int(min(width, height) * 0.12 * params.scale)

        if text != self._last_text:
            random.seed(hash(text) & 0xFFFFFF)
            self._particles = self._generate_target_positions(text, width, height, font_size)
            random.seed()
            self._last_text = text

        if not self._particles:
            return

        # Cycle: assemble (0-0.4), hold (0.4-0.6), explode (0.6-1.0)
        cycle = (t * speed / self._phase_duration) % 1.0

        font = QFont("Segoe UI", max(font_size, 16))
        font.setBold(True)
        painter.setFont(font)
        fm = painter.fontMetrics()

        for i, p in enumerate(self._particles):
            if cycle < 0.4:
                # Assembling: interpolate scatter → target
                progress = cycle / 0.4
                # Ease-out cubic
                progress = 1.0 - (1.0 - progress) ** 3
                x = p['scatter_x'] + (p['target_x'] - p['scatter_x']) * progress
                y = p['scatter_y'] + (p['target_y'] - p['scatter_y']) * progress
                rot = p['rot'] * (1.0 - progress)
            elif cycle < 0.6:
                # Held in place
                x, y, rot = p['target_x'], p['target_y'], 0.0
            else:
                # Exploding outward
                progress = (cycle - 0.6) / 0.4
                progress = progress ** 2  # ease-in
                angle = math.atan2(p['scatter_x'] - width / 2, p['scatter_y'] - height / 2)
                dist = max(width, height) * 0.8 * progress
                x = p['target_x'] + math.sin(angle + i) * dist
                y = p['target_y'] + math.cos(angle + i) * dist
                rot = p['rot'] * progress * 2

            color_t = (i / max(len(self._particles), 1) + t * speed * 0.1) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)

            # Fade during explosion
            if cycle > 0.6:
                fade = 1.0 - ((cycle - 0.6) / 0.4) ** 2
            else:
                fade = 1.0
            alpha = int(255 * params.intensity * fade)

            painter.save()
            painter.translate(x, y)
            painter.rotate(rot)
            painter.setPen(QColor(r, g, b, alpha))
            ch_w = fm.horizontalAdvance(p['char'])
            painter.drawText(QRectF(-ch_w / 2, -fm.height() / 2, ch_w, fm.height()),
                             0x0084, p['char'])
            painter.restore()


# ---------------------------------------------------------------------------
#  Fireworks
# ---------------------------------------------------------------------------

class FireworksEffect(BaseVisualEffect):
    name = "Fireworks"
    description = "Bursting fireworks rockets exploding in the sky"

    def __init__(self):
        super().__init__()
        self._rockets: list[dict] = []
        self._sparks: list[dict] = []
        self._last_t = 0.0
        self._init = False

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QRadialGradient, QBrush
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 5))
        dt = t - self._last_t if self._init else 0.016
        self._last_t = t
        self._init = True
        dt = min(dt, 0.05)
        speed = params.speed

        # Spawn rockets
        if random.random() < 0.06 * speed:
            self._rockets.append({
                'x': random.uniform(width * 0.1, width * 0.9),
                'y': height,
                'vy': -random.uniform(300, 500) * speed,
                'target_y': random.uniform(height * 0.1, height * 0.45),
                'color_t': random.random(),
            })

        alive_rockets = []
        for rk in self._rockets:
            rk['y'] += rk['vy'] * dt
            # Trail
            r, g, b = _get_palette_color(params.colors, rk['color_t'])
            painter.setPen(QPen(QColor(r, g, b, int(200 * params.intensity)), 2))
            painter.drawLine(QPointF(rk['x'], rk['y']), QPointF(rk['x'], rk['y'] + 15))
            if rk['y'] <= rk['target_y']:
                # Explode
                num = max(20, params.particle_count // 2)
                for _ in range(num):
                    angle = random.uniform(0, math.pi * 2)
                    vel = random.uniform(80, 250) * speed
                    self._sparks.append({
                        'x': rk['x'], 'y': rk['y'],
                        'vx': math.cos(angle) * vel,
                        'vy': math.sin(angle) * vel,
                        'life': random.uniform(0.6, 1.5),
                        'age': 0.0,
                        'color_t': rk['color_t'] + random.uniform(-0.1, 0.1),
                    })
            else:
                alive_rockets.append(rk)
        self._rockets = alive_rockets

        alive_sparks = []
        for sp in self._sparks:
            sp['x'] += sp['vx'] * dt
            sp['y'] += sp['vy'] * dt
            sp['vy'] += 200 * dt  # gravity
            sp['vx'] *= 0.99
            sp['age'] += dt
            if sp['age'] < sp['life']:
                fade = 1.0 - sp['age'] / sp['life']
                r, g, b = _get_palette_color(params.colors, sp['color_t'] % 1.0)
                alpha = int(255 * fade * params.intensity)
                size = 3 * fade * params.scale
                grad = QRadialGradient(QPointF(sp['x'], sp['y']), max(size, 1))
                grad.setColorAt(0.0, QColor(255, 255, 220, alpha))
                grad.setColorAt(0.4, QColor(r, g, b, alpha))
                grad.setColorAt(1.0, QColor(r, g, b, 0))
                painter.setPen(QPen(QColor(0, 0, 0, 0)))
                painter.setBrush(QBrush(grad))
                painter.drawEllipse(QPointF(sp['x'], sp['y']), size, size)
                alive_sparks.append(sp)
        self._sparks = alive_sparks[-2000:]  # cap


# ---------------------------------------------------------------------------
#  Spiral Hypnotic
# ---------------------------------------------------------------------------

class SpiralEffect(BaseVisualEffect):
    name = "Spiral"
    description = "Hypnotic rotating spiral pattern"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        speed = params.speed
        cx, cy = width / 2, height / 2
        max_r = math.hypot(cx, cy) * params.scale
        arms = max(2, params.line_count)
        thickness = max(1, params.line_thickness)

        for arm in range(arms):
            arm_offset = (arm / arms) * math.pi * 2
            color_t = (arm / arms + t * speed * 0.1) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)
            pen = QPen(QColor(r, g, b, int(220 * params.intensity)), thickness)
            painter.setPen(pen)

            prev = None
            for i in range(300):
                frac = i / 300
                radius = frac * max_r
                angle = frac * math.pi * 8 + arm_offset + t * speed * 2
                px = cx + radius * math.cos(angle)
                py = cy + radius * math.sin(angle)
                pt = QPointF(px, py)
                if prev is not None:
                    painter.drawLine(prev, pt)
                prev = pt


# ---------------------------------------------------------------------------
#  Rain
# ---------------------------------------------------------------------------

class RainEffect(BaseVisualEffect):
    name = "Rain"
    description = "Realistic rain streaks with splash effects"

    def __init__(self):
        super().__init__()
        self._drops: list[dict] = []
        self._splashes: list[dict] = []
        self._init = False
        self._last_t = 0.0

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen
        from PyQt6.QtCore import QPointF

        # Dark sky gradient
        painter.fillRect(0, 0, width, height, QColor(10, 15, 25))
        dt = t - self._last_t if self._init else 0.016
        self._last_t = t
        self._init = True
        dt = min(dt, 0.05)
        speed = params.speed
        count = max(20, params.particle_count)

        while len(self._drops) < count:
            self._drops.append({
                'x': random.uniform(-50, width + 50),
                'y': random.uniform(-height, 0),
                'speed': random.uniform(600, 1000) * speed,
                'length': random.uniform(15, 35),
                'alpha': random.randint(80, 200),
            })

        alive = []
        for d in self._drops:
            d['y'] += d['speed'] * dt
            d['x'] += d['speed'] * 0.15 * dt  # wind slant
            if d['y'] > height:
                self._splashes.append({'x': d['x'], 'y': height, 'age': 0.0, 'life': 0.2})
                d['y'] = random.uniform(-60, -10)
                d['x'] = random.uniform(-50, width + 50)
            alpha = int(d['alpha'] * params.intensity)
            r, g, b = _get_palette_color(params.colors, 0.6)
            pen = QPen(QColor(r, g, b, alpha), 1)
            painter.setPen(pen)
            painter.drawLine(QPointF(d['x'], d['y']),
                             QPointF(d['x'] + d['length'] * 0.15, d['y'] + d['length']))
            alive.append(d)
        self._drops = alive

        # Splashes
        alive_s = []
        for s in self._splashes:
            s['age'] += dt
            if s['age'] < s['life']:
                fade = 1.0 - s['age'] / s['life']
                spread = s['age'] * 60
                alpha = int(150 * fade * params.intensity)
                painter.setPen(QPen(QColor(180, 200, 220, alpha), 1))
                for dx in (-1, 0, 1):
                    painter.drawLine(QPointF(s['x'] + dx * spread, s['y']),
                                     QPointF(s['x'] + dx * spread * 1.5, s['y'] - spread * 0.5))
                alive_s.append(s)
        self._splashes = alive_s


# ---------------------------------------------------------------------------
#  Laser Show
# ---------------------------------------------------------------------------

class LaserShowEffect(BaseVisualEffect):
    name = "Laser Show"
    description = "Sweeping laser beams with fan patterns"
    default_speed = 0.0

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        speed = params.speed
        num_beams = max(3, params.line_count * 2)
        thickness = max(1, params.line_thickness)

        sources = [
            (width * 0.2, 0), (width * 0.5, 0), (width * 0.8, 0),
            (0, height * 0.3), (width, height * 0.3),
        ]

        for i in range(num_beams):
            src = sources[i % len(sources)]
            base_angle = math.sin(t * speed * 1.5 + i * 0.8) * 0.7 + math.pi / 2
            fan_offset = math.sin(t * speed * 0.7 + i * 1.1) * 0.3

            color_t = (i / num_beams + t * speed * 0.05) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)
            alpha = int(180 * params.intensity)

            angle = base_angle + fan_offset
            length = max(width, height) * 1.5
            ex = src[0] + math.cos(angle) * length
            ey = src[1] + math.sin(angle) * length

            # Glow layers
            for layer in range(3):
                w = thickness + (3 - layer) * 3
                a = alpha // (layer + 1)
                painter.setPen(QPen(QColor(r, g, b, a), w))
                painter.drawLine(QPointF(src[0], src[1]), QPointF(ex, ey))

            # Bright core
            painter.setPen(QPen(QColor(255, 255, 255, alpha // 2), max(1, thickness - 1)))
            painter.drawLine(QPointF(src[0], src[1]), QPointF(ex, ey))


# ---------------------------------------------------------------------------
#  Waterfall
# ---------------------------------------------------------------------------

class WaterfallEffect(BaseVisualEffect):
    name = "Waterfall"
    description = "Cascading waterfall of colorful particles"

    def __init__(self):
        super().__init__()
        self._particles: list[dict] = []
        self._init = False
        self._last_t = 0.0

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QBrush
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 10))
        dt = t - self._last_t if self._init else 0.016
        self._last_t = t
        self._init = True
        dt = min(dt, 0.05)
        speed = params.speed
        count = max(30, params.particle_count)

        # Spawn from top center area
        while len(self._particles) < count:
            self._particles.append({
                'x': random.uniform(width * 0.3, width * 0.7),
                'y': random.uniform(-20, 0),
                'vx': random.uniform(-30, 30),
                'vy': random.uniform(100, 300) * speed,
                'size': random.uniform(2, 6) * params.scale,
                'color_t': random.random(),
                'alpha': random.uniform(0.5, 1.0),
            })

        alive = []
        for p in self._particles:
            p['x'] += p['vx'] * dt
            p['y'] += p['vy'] * dt
            p['vy'] += 150 * dt  # gravity
            # Horizontal drift toward center waterfall columns
            p['vx'] += (width / 2 - p['x']) * 0.5 * dt

            if p['y'] > height + 20:
                p['y'] = random.uniform(-20, 0)
                p['x'] = random.uniform(width * 0.3, width * 0.7)
                p['vy'] = random.uniform(100, 300) * speed
                p['vx'] = random.uniform(-30, 30)

            r, g, b = _get_palette_color(params.colors, p['color_t'])
            alpha = int(255 * p['alpha'] * params.intensity)
            painter.setPen(QPen(QColor(0, 0, 0, 0)))
            painter.setBrush(QBrush(QColor(r, g, b, alpha)))
            painter.drawEllipse(QPointF(p['x'], p['y']), p['size'], p['size'])
            alive.append(p)
        self._particles = alive

        # Mist at bottom
        for i in range(8):
            mx = width * 0.15 + i * width * 0.1
            my = height - random.uniform(0, 30)
            mist_alpha = int(40 * params.intensity * abs(math.sin(t * 0.5 + i)))
            painter.setBrush(QBrush(QColor(200, 220, 255, mist_alpha)))
            painter.drawEllipse(QPointF(mx, my), 40 * params.scale, 15 * params.scale)


# ---------------------------------------------------------------------------
#  Electric Arc / Tesla Coil
# ---------------------------------------------------------------------------

class ElectricArcEffect(BaseVisualEffect):
    name = "Electric Arc"
    description = "Tesla coil electric arcs crackling between points"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QRadialGradient, QBrush
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 5))
        speed = params.speed
        num_arcs = max(2, params.line_count)

        # Arc endpoints
        random.seed(int(t * speed * 15))
        for arc_i in range(num_arcs):
            # Two anchor points
            x1 = width * (0.15 + 0.7 * (arc_i / max(num_arcs - 1, 1)))
            y1 = height * 0.1
            x2 = x1 + random.uniform(-width * 0.1, width * 0.1)
            y2 = height * 0.9

            color_t = (arc_i / num_arcs + t * 0.1) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)

            # Build jagged path
            segments = 20
            points = []
            for s in range(segments + 1):
                frac = s / segments
                mx = x1 + (x2 - x1) * frac
                my = y1 + (y2 - y1) * frac
                if 0 < s < segments:
                    jitter = width * 0.08 * (1.0 - abs(frac - 0.5) * 2)
                    mx += random.uniform(-jitter, jitter)
                    my += random.uniform(-jitter * 0.3, jitter * 0.3)
                points.append(QPointF(mx, my))

            # Glow layers
            for layer in (6, 3, 1):
                alpha = int((80 if layer > 3 else 180 if layer > 1 else 255) * params.intensity)
                color = QColor(r, g, b, alpha) if layer > 1 else QColor(220, 240, 255, alpha)
                pen = QPen(color, layer)
                painter.setPen(pen)
                for j in range(len(points) - 1):
                    painter.drawLine(points[j], points[j + 1])

            # Glow at endpoints
            for px, py in [(x1, y1), (x2, y2)]:
                grad = QRadialGradient(QPointF(px, py), 20 * params.scale)
                grad.setColorAt(0.0, QColor(r, g, b, int(100 * params.intensity)))
                grad.setColorAt(1.0, QColor(r, g, b, 0))
                painter.setPen(QPen(QColor(0, 0, 0, 0)))
                painter.setBrush(QBrush(grad))
                painter.drawEllipse(QPointF(px, py), 20 * params.scale, 20 * params.scale)
        random.seed()


# ---------------------------------------------------------------------------
#  Fluid / Ink in Water
# ---------------------------------------------------------------------------

class FluidSimEffect(BaseVisualEffect):
    name = "Fluid Ink"
    description = "Colorful ink-in-water fluid simulation"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QRadialGradient, QBrush, QPen
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(5, 5, 10))
        speed = params.speed
        num_blobs = max(4, params.particle_count // 10)

        for i in range(num_blobs):
            # Each blob follows a smooth Lissajous-like path
            fx = 0.3 + 0.2 * (i % 3)
            fy = 0.5 + 0.15 * (i % 4)
            bx = width * (0.5 + 0.35 * math.sin(t * speed * fx + i * 1.7))
            by = height * (0.5 + 0.35 * math.cos(t * speed * fy + i * 2.3))

            # Blob radius oscillates
            base_r = min(width, height) * 0.15 * params.scale
            radius = base_r * (0.6 + 0.4 * math.sin(t * speed * 0.8 + i * 1.1))

            color_t = (i / num_blobs + t * speed * 0.03) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)
            alpha = int(70 * params.intensity)

            # Multiple overlapping gradients for fluid look
            for sub in range(3):
                offset_x = math.sin(t * speed * 1.5 + sub * 2.1 + i) * radius * 0.3
                offset_y = math.cos(t * speed * 1.2 + sub * 1.7 + i) * radius * 0.3
                sub_r = radius * (0.7 + sub * 0.15)
                grad = QRadialGradient(QPointF(bx + offset_x, by + offset_y), sub_r)
                grad.setColorAt(0.0, QColor(r, g, b, alpha))
                grad.setColorAt(0.5, QColor(r, g, b, alpha // 2))
                grad.setColorAt(1.0, QColor(r, g, b, 0))
                painter.setPen(QPen(QColor(0, 0, 0, 0)))
                painter.setBrush(QBrush(grad))
                painter.drawEllipse(QPointF(bx + offset_x, by + offset_y), sub_r, sub_r)


# ---------------------------------------------------------------------------
#  Sunburst / Starburst
# ---------------------------------------------------------------------------

class SunburstEffect(BaseVisualEffect):
    name = "Sunburst"
    description = "Radiating starburst rays from center"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QRadialGradient, QBrush
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        speed = params.speed
        cx, cy = width / 2, height / 2
        max_len = math.hypot(cx, cy)
        num_rays = max(6, params.line_count * 4)
        thickness = max(1, params.line_thickness)

        # Central glow
        glow_r = min(width, height) * 0.2 * params.scale
        r0, g0, b0 = _get_palette_color(params.colors, (t * speed * 0.05) % 1.0)
        grad = QRadialGradient(QPointF(cx, cy), glow_r)
        grad.setColorAt(0.0, QColor(255, 255, 200, int(150 * params.intensity)))
        grad.setColorAt(0.4, QColor(r0, g0, b0, int(80 * params.intensity)))
        grad.setColorAt(1.0, QColor(r0, g0, b0, 0))
        painter.setPen(QPen(QColor(0, 0, 0, 0)))
        painter.setBrush(QBrush(grad))
        painter.drawEllipse(QPointF(cx, cy), glow_r, glow_r)

        # Rotating rays
        for i in range(num_rays):
            angle = (i / num_rays) * math.pi * 2 + t * speed * 0.5
            ray_len = max_len * (0.5 + 0.5 * abs(math.sin(t * speed * 2 + i * 0.7)))

            color_t = (i / num_rays + t * speed * 0.08) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)
            alpha = int(160 * params.intensity)

            ex = cx + math.cos(angle) * ray_len
            ey = cy + math.sin(angle) * ray_len

            painter.setPen(QPen(QColor(r, g, b, alpha), thickness))
            painter.drawLine(QPointF(cx, cy), QPointF(ex, ey))


# ---------------------------------------------------------------------------
#  Digital Clock  (default 12-hour, animated)
# ---------------------------------------------------------------------------

class DigitalClockEffect(BaseVisualEffect):
    name = "Digital Clock"
    description = "Animated digital clock — Custom Text: 24h, date, or leave blank for 12h"

    def __init__(self):
        super().__init__()
        self._prev_sec = -1
        self._flash_t = 0.0
        self._particles: list[dict] = []

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QFont, QRadialGradient, QBrush, QPen
        from PyQt6.QtCore import QRectF, QPointF
        import time as _time

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        speed = params.speed
        now = _time.localtime()
        sec = now.tm_sec

        # ---- format (default 12h) ----
        fmt = (params.custom.get('text', '') or '').strip().lower()
        if fmt == '24h':
            display = f"{now.tm_hour:02d}:{now.tm_min:02d}:{now.tm_sec:02d}"
        elif fmt == 'date':
            display = _time.strftime("%Y-%m-%d  %H:%M:%S", now)
        else:  # default 12-hour
            h = now.tm_hour % 12 or 12
            ampm = ' AM' if now.tm_hour < 12 else ' PM'
            display = f"{h}:{now.tm_min:02d}:{now.tm_sec:02d}{ampm}"

        # Detect second tick → trigger flash
        if sec != self._prev_sec:
            self._flash_t = t
            self._prev_sec = sec

        flash_age = t - self._flash_t
        flash_intensity = max(0.0, 1.0 - flash_age * 3.0)  # fades over ~0.33s

        # ---- palette colour that slowly cycles ----
        r, g, b = _get_palette_color(params.colors, (t * speed * 0.04) % 1.0)
        alpha = int(255 * params.intensity)
        cx, cy = width / 2, height / 2

        # ---- animated background scan-line ----
        scan_y = (t * speed * 120) % (height + 40) - 20
        scan_grad = QRadialGradient(QPointF(cx, scan_y), width * 0.6)
        scan_grad.setColorAt(0.0, QColor(r, g, b, int(18 * params.intensity)))
        scan_grad.setColorAt(1.0, QColor(0, 0, 0, 0))
        painter.setPen(QPen(QColor(0, 0, 0, 0)))
        painter.setBrush(QBrush(scan_grad))
        painter.drawRect(0, 0, width, height)

        # ---- pulsing centre glow (brighter on tick) ----
        glow_r = min(width, height) * (0.45 + 0.1 * flash_intensity)
        grad = QRadialGradient(QPointF(cx, cy), glow_r)
        base_glow = int((30 + 50 * flash_intensity) * params.intensity)
        grad.setColorAt(0.0, QColor(r, g, b, base_glow))
        grad.setColorAt(1.0, QColor(0, 0, 0, 0))
        painter.setBrush(QBrush(grad))
        painter.drawRect(0, 0, width, height)

        # ---- colon blink (smooth sine) ----
        blink = abs(math.sin(t * math.pi)) > 0.3
        display_draw = display if blink else display.replace(':', ' ')

        # ---- font ----
        font_size = int(min(width, height) * 0.2 * params.scale)
        font = QFont("Consolas", max(font_size, 20))
        font.setBold(True)
        painter.setFont(font)

        # ---- text layers: shadow → colour glow → bright core ----
        # deep shadow
        painter.setPen(QColor(0, 0, 0, alpha // 2))
        painter.drawText(QRectF(4, 4, width, height), 0x0084, display_draw)
        # colour glow (slightly offset, blurred look)
        glow_alpha = int(alpha * (0.35 + 0.3 * flash_intensity))
        painter.setPen(QColor(r, g, b, glow_alpha))
        for dx, dy in [(-2, 0), (2, 0), (0, -2), (0, 2)]:
            painter.drawText(QRectF(dx, dy, width, height), 0x0084, display_draw)
        # bright core
        core_r = min(255, r + int(60 * flash_intensity))
        core_g = min(255, g + int(60 * flash_intensity))
        core_b = min(255, b + int(60 * flash_intensity))
        painter.setPen(QColor(core_r, core_g, core_b, alpha))
        painter.drawText(QRectF(0, 0, width, height), 0x0084, display_draw)

        # ---- small sparkle particles on each tick ----
        if flash_age < 0.05:
            for _ in range(6):
                ang = random.uniform(0, math.pi * 2)
                vel = random.uniform(40, 150)
                self._particles.append({
                    'x': cx + random.uniform(-width * 0.25, width * 0.25),
                    'y': cy + random.uniform(-10, 10),
                    'vx': math.cos(ang) * vel,
                    'vy': math.sin(ang) * vel - 40,
                    'life': random.uniform(0.3, 0.8), 'age': 0.0,
                })

        alive = []
        for p in self._particles:
            p['x'] += p['vx'] * 0.016
            p['y'] += p['vy'] * 0.016
            p['vy'] += 80 * 0.016
            p['age'] += 0.016
            if p['age'] < p['life']:
                fade = 1.0 - p['age'] / p['life']
                pa = int(180 * fade * params.intensity)
                sz = 2 * fade * params.scale
                painter.setPen(QPen(QColor(0, 0, 0, 0)))
                painter.setBrush(QBrush(QColor(core_r, core_g, core_b, pa)))
                painter.drawEllipse(QPointF(p['x'], p['y']), sz, sz)
                alive.append(p)
        self._particles = alive[-200:]


# ---------------------------------------------------------------------------
#  Infinity Mirror
# ---------------------------------------------------------------------------

class InfinityMirrorEffect(BaseVisualEffect):
    name = "Infinity Mirror"
    description = "Recursive shrinking frames creating infinite depth"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen
        from PyQt6.QtCore import QRectF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        speed = params.speed
        num_layers = max(5, params.line_count * 3)
        thickness = max(1, params.line_thickness)

        cx, cy = width / 2, height / 2
        rotation = t * speed * 0.3

        for i in range(num_layers):
            frac = i / num_layers
            scale = 1.0 - frac * 0.85
            color_t = (frac + t * speed * 0.15) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)
            alpha = int((1.0 - frac * 0.7) * 255 * params.intensity)

            w2 = width * scale / 2
            h2 = height * scale / 2

            painter.save()
            painter.translate(cx, cy)
            painter.rotate(rotation * (i + 1) * 0.5)
            painter.setPen(QPen(QColor(r, g, b, alpha), thickness))
            painter.drawRect(QRectF(-w2, -h2, w2 * 2, h2 * 2))
            painter.restore()


# ---------------------------------------------------------------------------
#  Pendulum Wave
# ---------------------------------------------------------------------------

class PendulumWaveEffect(BaseVisualEffect):
    name = "Pendulum Wave"
    description = "Mesmerizing pendulum wave physics simulation"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QBrush
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(5, 5, 15))
        speed = params.speed
        num = max(8, params.line_count * 4)
        ball_size = max(4, min(width, height) * 0.02 * params.scale)

        anchor_y = height * 0.05
        max_len = height * 0.7

        for i in range(num):
            x = width * (0.1 + 0.8 * i / (num - 1))
            # Each pendulum has slightly different frequency
            freq = 0.5 + i * 0.03
            length = max_len * (0.6 + 0.4 * (i / num))
            angle = math.sin(t * speed * freq * math.pi * 2) * 0.6

            bx = x + math.sin(angle) * length
            by = anchor_y + math.cos(angle) * length

            # String
            color_t = (i / num + t * speed * 0.05) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)
            painter.setPen(QPen(QColor(100, 100, 100, int(100 * params.intensity)), 1))
            painter.drawLine(QPointF(x, anchor_y), QPointF(bx, by))

            # Ball
            alpha = int(255 * params.intensity)
            painter.setPen(QPen(QColor(0, 0, 0, 0)))
            painter.setBrush(QBrush(QColor(r, g, b, alpha)))
            painter.drawEllipse(QPointF(bx, by), ball_size, ball_size)

            # Trail glow
            painter.setBrush(QBrush(QColor(r, g, b, alpha // 4)))
            painter.drawEllipse(QPointF(bx, by), ball_size * 2, ball_size * 2)


# ---------------------------------------------------------------------------
#  Volcanic Eruption
# ---------------------------------------------------------------------------

class VolcanicEffect(BaseVisualEffect):
    name = "Volcanic"
    description = "Volcanic eruption with lava and flying embers"

    def __init__(self):
        super().__init__()
        self._embers: list[dict] = []
        self._init = False
        self._last_t = 0.0

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QBrush, QLinearGradient
        from PyQt6.QtCore import QPointF, QRectF

        # Dark red sky
        sky = QLinearGradient(0, 0, 0, height)
        sky.setColorAt(0.0, QColor(15, 0, 0))
        sky.setColorAt(0.6, QColor(40, 5, 0))
        sky.setColorAt(1.0, QColor(20, 0, 0))
        painter.fillRect(0, 0, width, height, QBrush(sky))

        dt = t - self._last_t if self._init else 0.016
        self._last_t = t
        self._init = True
        dt = min(dt, 0.05)
        speed = params.speed

        # Volcano shape
        vent_x = width / 2
        vent_y = height * 0.65
        painter.setPen(QPen(QColor(0, 0, 0, 0)))
        painter.setBrush(QBrush(QColor(30, 15, 5)))
        volcano = [QPointF(0, height), QPointF(width * 0.25, vent_y + height * 0.1),
                   QPointF(vent_x - width * 0.06, vent_y),
                   QPointF(vent_x + width * 0.06, vent_y),
                   QPointF(width * 0.75, vent_y + height * 0.1), QPointF(width, height)]
        from PyQt6.QtGui import QPolygonF
        painter.drawPolygon(QPolygonF(volcano))

        # Lava glow at vent
        from PyQt6.QtGui import QRadialGradient
        glow_r = width * 0.15
        grad = QRadialGradient(QPointF(vent_x, vent_y), glow_r)
        grad.setColorAt(0.0, QColor(255, 150, 0, int(200 * params.intensity)))
        grad.setColorAt(0.4, QColor(255, 50, 0, int(100 * params.intensity)))
        grad.setColorAt(1.0, QColor(200, 0, 0, 0))
        painter.setBrush(QBrush(grad))
        painter.drawEllipse(QPointF(vent_x, vent_y), glow_r, glow_r * 0.5)

        # Spawn embers
        for _ in range(int(3 * speed)):
            if len(self._embers) < max(50, params.particle_count):
                self._embers.append({
                    'x': vent_x + random.uniform(-15, 15),
                    'y': vent_y,
                    'vx': random.uniform(-80, 80) * speed,
                    'vy': random.uniform(-400, -150) * speed,
                    'size': random.uniform(2, 6) * params.scale,
                    'life': random.uniform(1.0, 3.0),
                    'age': 0.0,
                    'color_t': random.random(),
                })

        alive = []
        for e in self._embers:
            e['x'] += e['vx'] * dt
            e['y'] += e['vy'] * dt
            e['vy'] += 200 * dt  # gravity
            e['age'] += dt
            if e['age'] < e['life']:
                fade = 1.0 - e['age'] / e['life']
                r, g, b = _get_palette_color(params.colors, e['color_t'])
                r = min(255, r + int(100 * fade))
                alpha = int(255 * fade * params.intensity)
                painter.setPen(QPen(QColor(0, 0, 0, 0)))
                painter.setBrush(QBrush(QColor(r, g, b, alpha)))
                painter.drawEllipse(QPointF(e['x'], e['y']), e['size'] * fade, e['size'] * fade)
                alive.append(e)
        self._embers = alive


# ---------------------------------------------------------------------------
#  Binary Rain
# ---------------------------------------------------------------------------

class BinaryRainEffect(BaseVisualEffect):
    name = "Binary Rain"
    description = "Falling binary 0s and 1s in columns"

    def __init__(self):
        super().__init__()
        self._columns: list[dict] = []
        self._init_w = 0

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QFont
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        speed = params.speed
        font_size = max(10, int(14 * params.scale))
        col_w = font_size + 2
        num_cols = width // col_w

        if self._init_w != width or len(self._columns) != num_cols:
            self._columns = []
            for i in range(num_cols):
                self._columns.append({
                    'y': random.uniform(-height, 0),
                    'speed': random.uniform(60, 180) * speed,
                    'length': random.randint(8, 25),
                })
            self._init_w = width

        font = QFont("Consolas", font_size)
        painter.setFont(font)
        fm = painter.fontMetrics()
        ch_h = fm.height()

        for i, col in enumerate(self._columns):
            col['y'] += col['speed'] * 0.016  # approximate dt
            x = i * col_w + col_w / 2
            head_y = col['y']

            if head_y > height + col['length'] * ch_h:
                col['y'] = random.uniform(-height * 0.5, 0)
                col['speed'] = random.uniform(60, 180) * speed
                head_y = col['y']

            color_t = (i / max(num_cols, 1) + t * speed * 0.02) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)

            random.seed(i * 1000 + int(t * 3))
            for j in range(col['length']):
                cy = head_y - j * ch_h
                if cy < -ch_h or cy > height + ch_h:
                    continue
                fade = 1.0 - j / col['length']
                alpha = int(255 * fade * params.intensity)
                if j == 0:
                    painter.setPen(QColor(255, 255, 255, alpha))
                else:
                    painter.setPen(QColor(r, g, b, alpha))
                ch = str(random.randint(0, 1))
                painter.drawText(QPointF(x, cy), ch)
            random.seed()


# ---------------------------------------------------------------------------
#  Oscilloscope / Lissajous
# ---------------------------------------------------------------------------

class OscilloscopeEffect(BaseVisualEffect):
    name = "Oscilloscope"
    description = "Lissajous figures like a vintage oscilloscope"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 5, 0))
        speed = params.speed
        cx, cy = width / 2, height / 2
        amp_x = width * 0.4 * params.scale
        amp_y = height * 0.4 * params.scale

        # Lissajous parameters slowly morph
        a = 3 + math.sin(t * speed * 0.1) * 2
        b = 2 + math.cos(t * speed * 0.13) * 2
        delta = t * speed * 0.3

        num_points = 500
        thickness = max(1, params.line_thickness)

        prev = None
        for i in range(num_points):
            frac = i / num_points
            angle = frac * math.pi * 2 * 4
            px = cx + amp_x * math.sin(a * angle + delta)
            py = cy + amp_y * math.sin(b * angle)

            color_t = (frac + t * speed * 0.05) % 1.0
            r, g, b_c = _get_palette_color(params.colors, color_t)
            alpha = int(200 * params.intensity)

            pt = QPointF(px, py)
            if prev is not None:
                painter.setPen(QPen(QColor(r, g, b_c, alpha), thickness))
                painter.drawLine(prev, pt)
            prev = pt

        # Glow afterimage
        painter.setPen(QPen(QColor(0, 0, 0, 0)))
        from PyQt6.QtGui import QRadialGradient, QBrush
        glow = QRadialGradient(QPointF(cx, cy), max(amp_x, amp_y))
        glow.setColorAt(0.0, QColor(0, 40, 0, int(20 * params.intensity)))
        glow.setColorAt(1.0, QColor(0, 0, 0, 0))
        painter.setBrush(QBrush(glow))
        painter.drawRect(0, 0, width, height)


# ---------------------------------------------------------------------------
#  Tie Dye
# ---------------------------------------------------------------------------

class TieDyeEffect(BaseVisualEffect):
    name = "Tie Dye"
    description = "Swirling tie-dye color patterns"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QRadialGradient, QBrush, QPen
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        speed = params.speed
        cx, cy = width / 2, height / 2
        num_swirls = max(3, params.line_count)

        for i in range(num_swirls):
            angle = (i / num_swirls) * math.pi * 2 + t * speed * 0.5
            dist = min(width, height) * 0.25 * params.scale
            sx = cx + math.cos(angle) * dist * math.sin(t * speed * 0.3 + i)
            sy = cy + math.sin(angle) * dist * math.cos(t * speed * 0.4 + i)

            color_t = (i / num_swirls + t * speed * 0.08) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)
            radius = min(width, height) * 0.35 * params.scale

            # Spiral-ish gradient with rotation
            grad = QRadialGradient(QPointF(sx, sy), radius)
            alpha = int(90 * params.intensity)
            grad.setColorAt(0.0, QColor(r, g, b, alpha))
            grad.setColorAt(0.3, QColor(r, g, b, alpha // 2))
            grad.setColorAt(0.6, QColor(r, g, b, alpha // 4))
            grad.setColorAt(1.0, QColor(r, g, b, 0))
            painter.setPen(QPen(QColor(0, 0, 0, 0)))
            painter.setBrush(QBrush(grad))
            painter.drawEllipse(QPointF(sx, sy), radius, radius)

        # Overlay spinning thin arcs for tie-dye spiral lines
        num_arcs = 12
        for i in range(num_arcs):
            arc_angle = (i / num_arcs) * math.pi * 2
            spin = t * speed * 1.5
            color_t = (i / num_arcs + t * speed * 0.1) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)
            alpha = int(80 * params.intensity)
            pen = QPen(QColor(r, g, b, alpha), max(2, params.line_thickness))
            painter.setPen(pen)

            prev = None
            for j in range(60):
                frac = j / 60
                r_dist = frac * min(width, height) * 0.5 * params.scale
                a = arc_angle + frac * math.pi * 3 + spin
                px = cx + r_dist * math.cos(a)
                py = cy + r_dist * math.sin(a)
                pt = QPointF(px, py)
                if prev is not None:
                    painter.drawLine(prev, pt)
                prev = pt


# ---------------------------------------------------------------------------
#  Shatter
# ---------------------------------------------------------------------------

class ShatterEffect(BaseVisualEffect):
    name = "Shatter"
    description = "Screen shatters into triangular shards"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QBrush, QPolygonF
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        speed = params.speed
        cycle = (t * speed * 0.3) % 2.0  # 0-1 assemble, 1-2 explode
        if cycle > 1.0:
            progress = cycle - 1.0  # explode phase
            exploding = True
        else:
            progress = 1.0 - cycle  # assemble phase
            exploding = False

        # Generate deterministic triangular grid
        cols = max(4, params.line_count * 2)
        rows = max(3, int(cols * height / width))
        cell_w = width / cols
        cell_h = height / rows

        random.seed(42)
        for row in range(rows):
            for col in range(cols):
                x0 = col * cell_w
                y0 = row * cell_h
                # Two triangles per cell
                for tri in range(2):
                    if tri == 0:
                        pts = [QPointF(x0, y0), QPointF(x0 + cell_w, y0), QPointF(x0, y0 + cell_h)]
                    else:
                        pts = [QPointF(x0 + cell_w, y0), QPointF(x0 + cell_w, y0 + cell_h), QPointF(x0, y0 + cell_h)]

                    # Center of triangle
                    tcx = sum(p.x() for p in pts) / 3
                    tcy = sum(p.y() for p in pts) / 3

                    # Explosion offset
                    rand_angle = random.uniform(0, math.pi * 2)
                    rand_dist = random.uniform(0.5, 1.5)
                    offset_x = math.cos(rand_angle) * progress * max(width, height) * 0.5 * rand_dist
                    offset_y = math.sin(rand_angle) * progress * max(width, height) * 0.5 * rand_dist
                    rot = progress * random.uniform(-180, 180)

                    color_t = ((row * cols + col + tri) / (rows * cols * 2) + t * speed * 0.05) % 1.0
                    r, g, b = _get_palette_color(params.colors, color_t)
                    fade = max(0.0, 1.0 - progress * 0.8) if exploding else 1.0
                    alpha = int(200 * params.intensity * fade)

                    painter.save()
                    painter.translate(tcx + offset_x, tcy + offset_y)
                    painter.rotate(rot)

                    moved = [QPointF(p.x() - tcx, p.y() - tcy) for p in pts]
                    painter.setBrush(QBrush(QColor(r, g, b, alpha)))
                    painter.setPen(QPen(QColor(min(r + 40, 255), min(g + 40, 255), min(b + 40, 255), alpha // 2), 1))
                    painter.drawPolygon(QPolygonF(moved))
                    painter.restore()
        random.seed()


# ---------------------------------------------------------------------------
#  Particle Vortex / Tornado
# ---------------------------------------------------------------------------

class ParticleVortexEffect(BaseVisualEffect):
    name = "Particle Vortex"
    description = "Particles swirling into a central tornado vortex"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QBrush, QPen
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 5))
        speed = params.speed
        cx, cy = width / 2, height / 2
        count = max(30, params.particle_count)

        random.seed(12345)
        for i in range(count):
            # Spiral orbit
            base_angle = random.uniform(0, math.pi * 2)
            base_dist = random.uniform(0.05, 1.0)
            orbit_speed = (1.0 - base_dist * 0.6) * speed * 2.5

            angle = base_angle + t * orbit_speed + i * 0.1
            # Radius pulses — closer particles orbit faster
            radius = base_dist * min(width, height) * 0.45 * params.scale
            radius *= (0.8 + 0.2 * math.sin(t * speed * 0.5 + i))

            px = cx + math.cos(angle) * radius
            py = cy + math.sin(angle) * radius * 0.6  # slight vertical compression

            size = (1.5 + (1.0 - base_dist) * 4) * params.scale
            color_t = (base_dist + t * speed * 0.05) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)
            alpha = int((0.3 + 0.7 * (1.0 - base_dist)) * 255 * params.intensity)

            painter.setPen(QPen(QColor(0, 0, 0, 0)))
            painter.setBrush(QBrush(QColor(r, g, b, alpha)))
            painter.drawEllipse(QPointF(px, py), size, size)
        random.seed()

        # Central glow
        from PyQt6.QtGui import QRadialGradient
        glow = QRadialGradient(QPointF(cx, cy), min(width, height) * 0.08)
        r0, g0, b0 = _get_palette_color(params.colors, (t * speed * 0.1) % 1.0)
        glow.setColorAt(0.0, QColor(255, 255, 255, int(100 * params.intensity)))
        glow.setColorAt(0.5, QColor(r0, g0, b0, int(60 * params.intensity)))
        glow.setColorAt(1.0, QColor(0, 0, 0, 0))
        painter.setBrush(QBrush(glow))
        painter.drawEllipse(QPointF(cx, cy), min(width, height) * 0.08, min(width, height) * 0.08)


# ---------------------------------------------------------------------------
#  Cellular Automata
# ---------------------------------------------------------------------------

class CellularAutomataEffect(BaseVisualEffect):
    name = "Cellular Automata"
    description = "Conway's Game of Life evolving patterns"

    def __init__(self):
        super().__init__()
        self._grid = None
        self._cols = 0
        self._rows = 0
        self._last_step = 0.0
        self._generation = 0

    def _init_grid(self, cols, rows, density):
        self._cols = cols
        self._rows = rows
        self._grid = [[1 if random.random() < density else 0 for _ in range(cols)] for _ in range(rows)]
        self._generation = 0

    def _step(self):
        g = self._grid
        rows, cols = self._rows, self._cols
        new = [[0] * cols for _ in range(rows)]
        for r in range(rows):
            for c in range(cols):
                neighbors = 0
                for dr in (-1, 0, 1):
                    for dc in (-1, 0, 1):
                        if dr == 0 and dc == 0:
                            continue
                        nr, nc = (r + dr) % rows, (c + dc) % cols
                        neighbors += g[nr][nc]
                if g[r][c]:
                    new[r][c] = 1 if neighbors in (2, 3) else 0
                else:
                    new[r][c] = 1 if neighbors == 3 else 0
        self._grid = new
        self._generation += 1
        # Reset if stale (no live cells or too many generations)
        if self._generation > 500 or sum(sum(row) for row in new) == 0:
            self._init_grid(cols, rows, 0.3)

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QBrush, QPen
        from PyQt6.QtCore import QRectF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        cell_size = max(4, int(10 * params.scale))
        cols = width // cell_size
        rows = height // cell_size

        if self._grid is None or self._cols != cols or self._rows != rows:
            self._init_grid(cols, rows, params.density)

        step_interval = 0.15 / max(0.1, params.speed)
        if t - self._last_step >= step_interval:
            self._step()
            self._last_step = t

        painter.setPen(QPen(QColor(0, 0, 0, 0)))
        for r in range(min(rows, self._rows)):
            for c in range(min(cols, self._cols)):
                if self._grid[r][c]:
                    color_t = ((r + c) / (rows + cols) + t * params.speed * 0.02) % 1.0
                    rv, gv, bv = _get_palette_color(params.colors, color_t)
                    alpha = int(220 * params.intensity)
                    painter.setBrush(QBrush(QColor(rv, gv, bv, alpha)))
                    painter.drawRect(QRectF(c * cell_size, r * cell_size, cell_size - 1, cell_size - 1))


# ---------------------------------------------------------------------------
#  Geometric Tunnel
# ---------------------------------------------------------------------------

class GeometricTunnelEffect(BaseVisualEffect):
    name = "Geometric Tunnel"
    description = "Flying through a tunnel of rotating geometric shapes"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 5))
        speed = params.speed
        cx, cy = width / 2, height / 2
        num_rings = max(8, params.line_count * 3)
        sides = max(3, int(params.density * 10) + 3)  # 3-13 sided polygons
        thickness = max(1, params.line_thickness)

        for i in range(num_rings):
            # Each ring recedes into the tunnel
            depth = ((i / num_rings) + t * speed * 0.4) % 1.0
            scale = 0.05 + depth * 0.95
            radius = min(width, height) * 0.5 * scale * params.scale

            rotation = t * speed * 0.8 + depth * math.pi * 0.5

            color_t = (depth + t * speed * 0.05) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)
            alpha = int((1.0 - depth * 0.6) * 200 * params.intensity)

            painter.setPen(QPen(QColor(r, g, b, alpha), thickness))

            points = []
            for s in range(sides):
                angle = (s / sides) * math.pi * 2 + rotation
                px = cx + radius * math.cos(angle)
                py = cy + radius * math.sin(angle)
                points.append(QPointF(px, py))

            for s in range(sides):
                painter.drawLine(points[s], points[(s + 1) % sides])


# ---------------------------------------------------------------------------
#  Waveform Rings
# ---------------------------------------------------------------------------

class WaveformRingsEffect(BaseVisualEffect):
    name = "Waveform Rings"
    description = "Expanding concentric rings with waveform distortion"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        speed = params.speed
        cx, cy = width / 2, height / 2
        max_r = math.hypot(cx, cy)
        num_rings = max(5, params.line_count * 2)
        thickness = max(1, params.line_thickness)

        for ring_i in range(num_rings):
            base_r = ((ring_i / num_rings + t * speed * 0.2) % 1.0) * max_r

            color_t = (ring_i / num_rings + t * speed * 0.05) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)
            fade = 1.0 - base_r / max_r
            alpha = int(200 * fade * params.intensity)

            painter.setPen(QPen(QColor(r, g, b, alpha), thickness))

            segments = 120
            prev = None
            for s in range(segments + 1):
                angle = (s / segments) * math.pi * 2
                # Distort radius with waveform
                wave = math.sin(angle * 6 + t * speed * 4 + ring_i) * base_r * 0.08
                wave += math.sin(angle * 3 - t * speed * 2) * base_r * 0.05
                dist = base_r + wave
                px = cx + dist * math.cos(angle)
                py = cy + dist * math.sin(angle)
                pt = QPointF(px, py)
                if prev is not None:
                    painter.drawLine(prev, pt)
                prev = pt


# ---------------------------------------------------------------------------
#  Neon Tubes
# ---------------------------------------------------------------------------

class NeonTubesEffect(BaseVisualEffect):
    name = "Neon Tubes"
    description = "Glowing horizontal neon tube strips like a light fixture"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QLinearGradient, QBrush
        from PyQt6.QtCore import QRectF

        painter.fillRect(0, 0, width, height, QColor(5, 5, 10))
        speed = params.speed
        num_tubes = max(2, params.line_count)
        tube_h = max(4, height / (num_tubes * 2.5))
        gap = (height - num_tubes * tube_h) / (num_tubes + 1)

        for i in range(num_tubes):
            y = gap + i * (tube_h + gap)
            color_t = (i / num_tubes + t * speed * 0.1) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)

            # Flicker
            flicker_seed = int(t * 6 + i * 50)
            random.seed(flicker_seed)
            flicker = 0.7 + 0.3 * random.random()
            random.seed()
            brightness = params.intensity * flicker

            # Outer glow
            glow_h = tube_h * 3
            grad = QLinearGradient(0, y - glow_h / 2, 0, y + tube_h + glow_h / 2)
            ga = int(40 * brightness)
            grad.setColorAt(0.0, QColor(r, g, b, 0))
            grad.setColorAt(0.3, QColor(r, g, b, ga))
            grad.setColorAt(0.5, QColor(r, g, b, ga * 2))
            grad.setColorAt(0.7, QColor(r, g, b, ga))
            grad.setColorAt(1.0, QColor(r, g, b, 0))
            painter.setPen(QPen(QColor(0, 0, 0, 0)))
            painter.setBrush(QBrush(grad))
            painter.drawRect(QRectF(0, y - glow_h / 2, width, tube_h + glow_h))

            # Bright tube core
            core_alpha = int(220 * brightness)
            painter.fillRect(QRectF(width * 0.02, y, width * 0.96, tube_h),
                             QColor(r, g, b, core_alpha))
            # White highlight
            painter.fillRect(QRectF(width * 0.02, y + tube_h * 0.2, width * 0.96, tube_h * 0.2),
                             QColor(255, 255, 255, int(60 * brightness)))


# ---------------------------------------------------------------------------
#  Constellation
# ---------------------------------------------------------------------------

class ConstellationEffect(BaseVisualEffect):
    name = "Constellation"
    description = "Slowly drifting stars that connect when close together"

    def __init__(self):
        super().__init__()
        self._stars: list[dict] = []
        self._init = False

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QBrush
        from PyQt6.QtCore import QPointF

        painter.fillRect(0, 0, width, height, QColor(2, 2, 8))
        speed = params.speed
        count = max(15, params.particle_count // 3)

        if not self._init or len(self._stars) != count:
            self._stars = []
            random.seed(9876)
            for _ in range(count):
                self._stars.append({
                    'x': random.uniform(0, width),
                    'y': random.uniform(0, height),
                    'vx': random.uniform(-20, 20) * speed,
                    'vy': random.uniform(-20, 20) * speed,
                    'size': random.uniform(1.5, 4),
                })
            random.seed()
            self._init = True

        dt = 0.016
        connect_dist = min(width, height) * 0.15 * params.scale

        # Update positions
        for s in self._stars:
            s['x'] += s['vx'] * dt
            s['y'] += s['vy'] * dt
            if s['x'] < 0 or s['x'] > width:
                s['vx'] *= -1
            if s['y'] < 0 or s['y'] > height:
                s['vy'] *= -1
            s['x'] = max(0, min(width, s['x']))
            s['y'] = max(0, min(height, s['y']))

        # Draw connections
        for i in range(len(self._stars)):
            for j in range(i + 1, len(self._stars)):
                dx = self._stars[i]['x'] - self._stars[j]['x']
                dy = self._stars[i]['y'] - self._stars[j]['y']
                dist = math.hypot(dx, dy)
                if dist < connect_dist:
                    fade = 1.0 - dist / connect_dist
                    r, g, b = _get_palette_color(params.colors, (i + j) / (len(self._stars) * 2))
                    alpha = int(80 * fade * params.intensity)
                    painter.setPen(QPen(QColor(r, g, b, alpha), 1))
                    painter.drawLine(QPointF(self._stars[i]['x'], self._stars[i]['y']),
                                     QPointF(self._stars[j]['x'], self._stars[j]['y']))

        # Draw stars
        for i, s in enumerate(self._stars):
            twinkle = 0.6 + 0.4 * abs(math.sin(t * 2 + i * 0.7))
            alpha = int(255 * twinkle * params.intensity)
            color_t = (i / count + t * speed * 0.02) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)
            painter.setPen(QPen(QColor(0, 0, 0, 0)))
            painter.setBrush(QBrush(QColor(r, g, b, alpha)))
            painter.drawEllipse(QPointF(s['x'], s['y']), s['size'] * params.scale, s['size'] * params.scale)


# ---------------------------------------------------------------------------
#  Wipe Transition
# ---------------------------------------------------------------------------

class WipeEffect(BaseVisualEffect):
    name = "Color Wipe"
    description = "Smooth color wipe transitions across the screen"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QLinearGradient, QBrush

        speed = params.speed
        num_colors = len(params.colors) if params.colors else 3
        cycle_duration = num_colors / max(speed * 0.3, 0.1)
        phase = (t / cycle_duration) % 1.0
        idx = int(phase * num_colors) % num_colors
        next_idx = (idx + 1) % num_colors
        blend = (phase * num_colors) % 1.0

        r1, g1, b1 = _hex_to_rgb(params.colors[idx % len(params.colors)])
        r2, g2, b2 = _hex_to_rgb(params.colors[next_idx % len(params.colors)])

        # Wipe direction based on bounce direction
        direction = params.direction
        if direction == 'bounce':
            wipe_frac = abs(math.sin(t * speed * 0.5))
        elif direction == 'reverse':
            wipe_frac = 1.0 - blend
        else:
            wipe_frac = blend

        alpha = int(255 * params.intensity)
        grad = QLinearGradient(0, 0, width, 0)
        edge = max(0.01, min(0.99, wipe_frac))
        grad.setColorAt(0.0, QColor(r2, g2, b2, alpha))
        grad.setColorAt(max(0, edge - 0.05), QColor(r2, g2, b2, alpha))
        grad.setColorAt(min(1, edge + 0.05), QColor(r1, g1, b1, alpha))
        grad.setColorAt(1.0, QColor(r1, g1, b1, alpha))
        painter.fillRect(0, 0, width, height, QBrush(grad))


# ---------------------------------------------------------------------------
#  Analog Clock (circle with moving hands)
# ---------------------------------------------------------------------------

class AnalogClockEffect(BaseVisualEffect):
    name = "Analog Clock"
    description = "Classic round clock with smoothly moving hour, minute, and second hands"

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QBrush, QRadialGradient, QPainter as _QPainter
        from PyQt6.QtCore import QPointF, QRectF, Qt

        painter.setRenderHint(_QPainter.RenderHint.Antialiasing)
        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))

        speed = params.speed
        import time as _time
        _now_ts = _time.time()
        now = _time.localtime(_now_ts)
        frac = _now_ts % 1.0          # true sub-second fraction from wall clock
        sec = now.tm_sec + frac       # smooth second hand
        minute = now.tm_min + sec / 60.0
        hour = (now.tm_hour % 12) + minute / 60.0

        cx, cy = width / 2, height / 2
        radius = min(width, height) * 0.4 * params.scale
        alpha = int(255 * params.intensity)

        r0, g0, b0 = _get_palette_color(params.colors, (t * speed * 0.03) % 1.0)

        # ---- outer glow ----
        glow = QRadialGradient(QPointF(cx, cy), radius * 1.4)
        glow.setColorAt(0.0, QColor(r0, g0, b0, int(25 * params.intensity)))
        glow.setColorAt(1.0, QColor(0, 0, 0, 0))
        painter.setPen(QPen(QColor(0, 0, 0, 0)))
        painter.setBrush(QBrush(glow))
        painter.drawEllipse(QPointF(cx, cy), radius * 1.4, radius * 1.4)

        # ---- face background ----
        face_grad = QRadialGradient(QPointF(cx, cy), radius)
        face_grad.setColorAt(0.0, QColor(0, 0, 0, alpha))
        face_grad.setColorAt(0.85, QColor(0, 0, 0, alpha))
        face_grad.setColorAt(1.0, QColor(0, 0, 0, alpha))
        painter.setBrush(QBrush(face_grad))
        painter.setPen(QPen(QColor(r0, g0, b0, int(alpha * 0.6)), max(2, radius * 0.02)))
        painter.drawEllipse(QPointF(cx, cy), radius, radius)

        # ---- tick marks ----
        for i in range(60):
            angle = math.radians(i * 6 - 90)
            is_hour_mark = (i % 5 == 0)
            inner = radius * (0.82 if is_hour_mark else 0.90)
            outer = radius * 0.95
            thick = max(2, radius * 0.02) if is_hour_mark else max(1, radius * 0.008)
            c_t = (i / 60 + t * speed * 0.02) % 1.0
            mr, mg, mb = _get_palette_color(params.colors, c_t) if is_hour_mark else (160, 160, 180)
            painter.setPen(QPen(QColor(mr, mg, mb, alpha), thick))
            painter.drawLine(
                QPointF(cx + inner * math.cos(angle), cy + inner * math.sin(angle)),
                QPointF(cx + outer * math.cos(angle), cy + outer * math.sin(angle)),
            )

        # ---- hour numbers ----
        from PyQt6.QtGui import QFont
        num_size = max(10, int(radius * 0.15))
        font = QFont("Segoe UI", num_size)
        font.setBold(True)
        painter.setFont(font)
        for i in range(1, 13):
            angle = math.radians(i * 30 - 90)
            nx = cx + radius * 0.72 * math.cos(angle)
            ny = cy + radius * 0.72 * math.sin(angle)
            nr, ng, nb = _get_palette_color(params.colors, (i / 12 + t * speed * 0.02) % 1.0)
            painter.setPen(QColor(nr, ng, nb, alpha))
            rect = QRectF(nx - num_size, ny - num_size * 0.6, num_size * 2, num_size * 1.2)
            painter.drawText(rect, 0x0084, str(i))  # AlignCenter

        # ---- helper to draw a hand ----
        def _draw_hand(angle_deg, length_frac, width_px, color, shadow=True):
            angle = math.radians(angle_deg - 90)
            tip_x = cx + radius * length_frac * math.cos(angle)
            tip_y = cy + radius * length_frac * math.sin(angle)
            tail_frac = 0.12
            tail_x = cx - radius * tail_frac * math.cos(angle)
            tail_y = cy - radius * tail_frac * math.sin(angle)
            if shadow:
                painter.setPen(QPen(QColor(0, 0, 0, alpha // 3), width_px + 2,
                                    cap=Qt.PenCapStyle.RoundCap))
                painter.drawLine(QPointF(tail_x + 3, tail_y + 3),
                                 QPointF(tip_x + 3, tip_y + 3))
            pen = QPen(color, width_px, cap=Qt.PenCapStyle.RoundCap)
            painter.setPen(pen)
            painter.drawLine(QPointF(tail_x, tail_y), QPointF(tip_x, tip_y))

        # ---- hour hand ----
        hour_angle = hour * 30  # 360/12
        hr, hg, hb = _get_palette_color(params.colors, 0.0)
        _draw_hand(hour_angle, 0.50, max(4, radius * 0.05),
                   QColor(hr, hg, hb, alpha))

        # ---- minute hand ----
        min_angle = minute * 6  # 360/60
        mr2, mg2, mb2 = _get_palette_color(params.colors, 0.33)
        _draw_hand(min_angle, 0.70, max(3, radius * 0.035),
                   QColor(mr2, mg2, mb2, alpha))

        # ---- second hand (thin, with sweep) ----
        sec_angle = sec * 6  # 360/60
        sr, sg, sb = _get_palette_color(params.colors, 0.66)
        _draw_hand(sec_angle, 0.80, max(1, radius * 0.015),
                   QColor(sr, sg, sb, alpha))

        # ---- centre hub ----
        hub_r = max(4, radius * 0.05)
        painter.setPen(QPen(QColor(0, 0, 0, 0)))
        hub_grad = QRadialGradient(QPointF(cx, cy), hub_r)
        hub_grad.setColorAt(0.0, QColor(220, 220, 230, alpha))
        hub_grad.setColorAt(0.6, QColor(r0, g0, b0, alpha))
        hub_grad.setColorAt(1.0, QColor(r0 // 2, g0 // 2, b0 // 2, alpha))
        painter.setBrush(QBrush(hub_grad))
        painter.drawEllipse(QPointF(cx, cy), hub_r, hub_r)

        # ---- subtle second-hand trail glow ----
        trail_angle = math.radians(sec_angle - 90)
        trail_len = radius * 0.80
        trail_grad = QRadialGradient(
            QPointF(cx + trail_len * 0.5 * math.cos(trail_angle),
                    cy + trail_len * 0.5 * math.sin(trail_angle)),
            trail_len * 0.3)
        trail_grad.setColorAt(0.0, QColor(sr, sg, sb, int(30 * params.intensity)))
        trail_grad.setColorAt(1.0, QColor(sr, sg, sb, 0))
        painter.setBrush(QBrush(trail_grad))
        painter.drawEllipse(
            QPointF(cx + trail_len * 0.5 * math.cos(trail_angle),
                    cy + trail_len * 0.5 * math.sin(trail_angle)),
            trail_len * 0.3, trail_len * 0.3)


# ---------------------------------------------------------------------------
#  Beat Pulse  (mic-reactive full-screen pulse)
# ---------------------------------------------------------------------------

class BeatPulseEffect(BaseVisualEffect):
    name = "Beat Pulse"
    description = "Full-screen colour pulse that reacts to microphone beats"

    def __init__(self):
        super().__init__()
        self._flash: float = 0.0
        self._prev_count: int = 0

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QRadialGradient, QBrush, QPen
        from PyQt6.QtCore import QPointF

        mic = MicBeatDetector.get()
        speed = params.speed

        # Detect new beat
        if mic.beat_count != self._prev_count:
            self._flash = 1.0
            self._prev_count = mic.beat_count

        # Decay flash
        self._flash = max(0.0, self._flash - 0.04 * speed)

        # Background darkens between beats
        bg_bright = int(5 + 20 * self._flash)
        painter.fillRect(0, 0, width, height, QColor(bg_bright, bg_bright, bg_bright))

        cx, cy = width / 2, height / 2
        max_r = math.hypot(cx, cy)

        # Pulsing ring
        ring_r = max_r * (0.2 + 0.8 * self._flash) * params.scale
        color_t = (t * speed * 0.08) % 1.0
        r, g, b = _get_palette_color(params.colors, color_t)
        alpha = int(255 * self._flash * params.intensity)

        grad = QRadialGradient(QPointF(cx, cy), max(ring_r, 1))
        grad.setColorAt(0.0, QColor(255, 255, 255, alpha))
        grad.setColorAt(0.3, QColor(r, g, b, alpha))
        grad.setColorAt(0.7, QColor(r, g, b, alpha // 3))
        grad.setColorAt(1.0, QColor(r, g, b, 0))
        painter.setPen(QPen(QColor(0, 0, 0, 0)))
        painter.setBrush(QBrush(grad))
        painter.drawEllipse(QPointF(cx, cy), ring_r, ring_r)

        # Bass-driven secondary glow
        bass = mic.bass_energy
        if bass > 0.01:
            bass_r = max_r * 0.6 * bass * params.scale
            r2, g2, b2 = _get_palette_color(params.colors, (color_t + 0.5) % 1.0)
            ba = int(120 * bass * params.intensity)
            grad2 = QRadialGradient(QPointF(cx, cy), max(bass_r, 1))
            grad2.setColorAt(0.0, QColor(r2, g2, b2, ba))
            grad2.setColorAt(1.0, QColor(r2, g2, b2, 0))
            painter.setBrush(QBrush(grad2))
            painter.drawEllipse(QPointF(cx, cy), bass_r, bass_r)

        # Energy meter bar at bottom
        bar_h = max(4, height * 0.03)
        bar_w = width * mic.energy
        r3, g3, b3 = _get_palette_color(params.colors, mic.energy)
        painter.fillRect(0, int(height - bar_h), int(bar_w), int(bar_h),
                         QColor(r3, g3, b3, int(200 * params.intensity)))


# ---------------------------------------------------------------------------
#  Beat Spectrum  (mic-reactive frequency band bars)
# ---------------------------------------------------------------------------

class BeatSpectrumEffect(BaseVisualEffect):
    name = "Beat Spectrum"
    description = "Equalizer frequency bars driven by live microphone input"

    def __init__(self):
        super().__init__()
        self._display_bars: list[float] = [0.0] * 32
        self._peak_bars: list[float] = [0.0] * 32
        self._prev_count: int = 0
        self._flash: float = 0.0

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QBrush, QLinearGradient
        from PyQt6.QtCore import QRectF

        mic = MicBeatDetector.get()
        speed = params.speed
        num_bars = max(8, params.line_count * 4)

        # Ensure bar arrays match
        if len(self._display_bars) != num_bars:
            self._display_bars = [0.0] * num_bars
            self._peak_bars = [0.0] * num_bars

        painter.fillRect(0, 0, width, height, QColor(0, 0, 5))

        # Beat flash
        if mic.beat_count != self._prev_count:
            self._flash = 1.0
            self._prev_count = mic.beat_count
        self._flash = max(0.0, self._flash - 0.06 * speed)

        # Map mic bands to bar heights with some interpolation
        bass = mic.bass_energy
        mid = mic.mid_energy
        treble = mic.treble_energy
        energy = mic.energy

        for i in range(num_bars):
            frac = i / max(num_bars - 1, 1)
            # Interpolate bass→mid→treble across the bar range
            if frac < 0.33:
                target = bass * (1.0 + random.uniform(-0.15, 0.15))
            elif frac < 0.66:
                target = mid * (1.0 + random.uniform(-0.15, 0.15))
            else:
                target = treble * (1.0 + random.uniform(-0.15, 0.15))
            # Add overall energy
            target = max(target, energy * 0.3)
            target = min(1.0, target)

            # Smooth rise/fall
            if target > self._display_bars[i]:
                self._display_bars[i] += (target - self._display_bars[i]) * 0.5
            else:
                self._display_bars[i] += (target - self._display_bars[i]) * 0.15

            # Peak hold
            if self._display_bars[i] > self._peak_bars[i]:
                self._peak_bars[i] = self._display_bars[i]
            else:
                self._peak_bars[i] = max(0.0, self._peak_bars[i] - 0.008 * speed)

        # Draw bars
        gap = max(2, width * 0.005)
        bar_w = (width - gap * (num_bars + 1)) / num_bars
        bottom_margin = height * 0.05

        for i in range(num_bars):
            x = gap + i * (bar_w + gap)
            bar_h = self._display_bars[i] * (height - bottom_margin * 2)
            y = height - bottom_margin - bar_h

            color_t = (i / num_bars + t * speed * 0.05) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)
            alpha = int(220 * params.intensity)

            # Gradient from dark at bottom to bright at top
            grad = QLinearGradient(0, height - bottom_margin, 0, y)
            grad.setColorAt(0.0, QColor(r // 3, g // 3, b // 3, alpha))
            grad.setColorAt(1.0, QColor(r, g, b, alpha))
            painter.setPen(QPen(QColor(0, 0, 0, 0)))
            painter.setBrush(QBrush(grad))

            if params.rounded:
                painter.drawRoundedRect(QRectF(x, y, bar_w, bar_h), 3, 3)
            else:
                painter.drawRect(QRectF(x, y, bar_w, bar_h))

            # Peak marker
            peak_y = height - bottom_margin - self._peak_bars[i] * (height - bottom_margin * 2)
            painter.fillRect(QRectF(x, peak_y - 2, bar_w, 3),
                             QColor(255, 255, 255, int(180 * params.intensity)))

        # Beat flash overlay
        if self._flash > 0.01:
            fa = int(30 * self._flash * params.intensity)
            r0, g0, b0 = _get_palette_color(params.colors, 0.0)
            painter.fillRect(0, 0, width, height, QColor(r0, g0, b0, fa))


# ---------------------------------------------------------------------------
#  Beat Rings  (mic-reactive expanding rings)
# ---------------------------------------------------------------------------

class BeatRingsEffect(BaseVisualEffect):
    name = "Beat Rings"
    description = "Expanding coloured rings spawned on every detected beat"

    def __init__(self):
        super().__init__()
        self._rings: list[dict] = []
        self._prev_count: int = 0

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen
        from PyQt6.QtCore import QPointF

        mic = MicBeatDetector.get()
        speed = params.speed

        painter.fillRect(0, 0, width, height, QColor(0, 0, 5))

        cx, cy = width / 2, height / 2
        max_r = math.hypot(cx, cy) * 1.2

        # Spawn ring on beat
        if mic.beat_count != self._prev_count:
            diff = mic.beat_count - self._prev_count
            self._prev_count = mic.beat_count
            for _ in range(min(diff, 3)):
                self._rings.append({
                    'radius': 0.0,
                    'speed': random.uniform(200, 450) * speed,
                    'thickness': max(2, params.line_thickness) + random.uniform(0, 4),
                    'color_t': random.random(),
                    'intensity': mic.beat_intensity,
                    'x': cx + random.uniform(-width * 0.1, width * 0.1),
                    'y': cy + random.uniform(-height * 0.1, height * 0.1),
                })

        # Also spawn gentler rings based on energy (even without beat)
        if mic.energy > 0.15 and random.random() < mic.energy * 0.3:
            self._rings.append({
                'radius': 0.0,
                'speed': random.uniform(80, 200) * speed,
                'thickness': max(1, params.line_thickness - 1),
                'color_t': random.random(),
                'intensity': mic.energy * 0.5,
                'x': cx + random.uniform(-width * 0.2, width * 0.2),
                'y': cy + random.uniform(-height * 0.2, height * 0.2),
            })

        alive = []
        dt = 0.016  # approximate per-frame
        for ring in self._rings:
            ring['radius'] += ring['speed'] * dt
            if ring['radius'] < max_r:
                fade = 1.0 - ring['radius'] / max_r
                r, g, b = _get_palette_color(params.colors, ring['color_t'])
                alpha = int(255 * fade * ring['intensity'] * params.intensity)
                pen = QPen(QColor(r, g, b, max(0, min(255, alpha))),
                           ring['thickness'] * fade)
                painter.setPen(pen)
                painter.drawEllipse(QPointF(ring['x'], ring['y']),
                                    ring['radius'] * params.scale,
                                    ring['radius'] * params.scale)
                alive.append(ring)
        self._rings = alive[-150:]  # cap

        # Central energy glow
        if mic.energy > 0.02:
            from PyQt6.QtGui import QRadialGradient, QBrush
            glow_r = min(width, height) * 0.15 * mic.energy * params.scale
            r0, g0, b0 = _get_palette_color(params.colors, (t * speed * 0.1) % 1.0)
            ga = int(80 * mic.energy * params.intensity)
            grad = QRadialGradient(QPointF(cx, cy), max(glow_r, 1))
            grad.setColorAt(0.0, QColor(r0, g0, b0, ga))
            grad.setColorAt(1.0, QColor(r0, g0, b0, 0))
            painter.setPen(QPen(QColor(0, 0, 0, 0)))
            painter.setBrush(QBrush(grad))
            painter.drawEllipse(QPointF(cx, cy), glow_r, glow_r)


# ---------------------------------------------------------------------------
#  Beat Waveform  (live mic waveform + beat flash)
# ---------------------------------------------------------------------------

class BeatWaveformEffect(BaseVisualEffect):
    name = "Beat Waveform"
    description = "Live microphone waveform that flashes and distorts on beats"

    def __init__(self):
        super().__init__()
        self._prev_count: int = 0
        self._flash: float = 0.0
        self._wave_history: list[float] = []

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QLinearGradient, QBrush
        from PyQt6.QtCore import QPointF

        mic = MicBeatDetector.get()
        speed = params.speed

        # Dark background with subtle energy-based tint
        bg_r = int(mic.bass_energy * 20)
        bg_b = int(mic.treble_energy * 20)
        painter.fillRect(0, 0, width, height, QColor(bg_r, 0, bg_b))

        # Beat flash
        if mic.beat_count != self._prev_count:
            self._flash = 1.0
            self._prev_count = mic.beat_count
        self._flash = max(0.0, self._flash - 0.05 * speed)

        cy = height / 2
        energy = mic.energy

        # Store energy in scrolling history for the waveform
        self._wave_history.append(energy)
        if len(self._wave_history) > width:
            self._wave_history = self._wave_history[-width:]

        n = len(self._wave_history)
        thickness = max(1, params.line_thickness)

        # Draw waveform as a symmetric oscillating line
        prev_top = None
        prev_bot = None
        for px in range(min(n, width)):
            idx = n - width + px if n > width else px
            if idx < 0:
                continue
            e = self._wave_history[idx]
            # Oscillate based on time + position for visual interest
            wave = math.sin(px * 0.05 + t * speed * 4) * 0.6 + math.sin(px * 0.02 + t * speed * 2) * 0.4
            amp = e * height * 0.35 * params.intensity * wave
            # On beat, amplify
            amp *= (1.0 + self._flash * 2.0)

            top = QPointF(px, cy - amp)
            bot = QPointF(px, cy + amp)

            color_t = (px / max(width, 1) + t * speed * 0.05) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)
            alpha = int(200 * params.intensity)

            if prev_top is not None:
                painter.setPen(QPen(QColor(r, g, b, alpha), thickness))
                painter.drawLine(prev_top, top)
                painter.setPen(QPen(QColor(r, g, b, alpha // 2), thickness))
                painter.drawLine(prev_bot, bot)

            prev_top = top
            prev_bot = bot

        # Centre line glow on beat
        if self._flash > 0.01:
            flash_alpha = int(60 * self._flash * params.intensity)
            r0, g0, b0 = _get_palette_color(params.colors, 0.5)
            grad = QLinearGradient(0, cy - height * 0.15, 0, cy + height * 0.15)
            grad.setColorAt(0.0, QColor(r0, g0, b0, 0))
            grad.setColorAt(0.5, QColor(r0, g0, b0, flash_alpha))
            grad.setColorAt(1.0, QColor(r0, g0, b0, 0))
            painter.fillRect(0, int(cy - height * 0.15), width, int(height * 0.3),
                             QBrush(grad))

        # Band energy indicators - three small circles
        indicators = [
            (width * 0.15, mic.bass_energy, "B"),
            (width * 0.50, mic.mid_energy, "M"),
            (width * 0.85, mic.treble_energy, "T"),
        ]
        from PyQt6.QtGui import QFont
        font = QFont("Consolas", max(8, int(min(width, height) * 0.025)))
        painter.setFont(font)
        for ix, (ix_x, ie, label) in enumerate(indicators):
            ir, ig, ib = _get_palette_color(params.colors, ix / 3)
            ia = int(200 * ie * params.intensity)
            sz = max(8, min(width, height) * 0.03 * (0.5 + ie * 2))
            from PyQt6.QtGui import QRadialGradient
            ig2 = QRadialGradient(QPointF(ix_x, height * 0.9), sz)
            ig2.setColorAt(0.0, QColor(ir, ig, ib, ia))
            ig2.setColorAt(1.0, QColor(ir, ig, ib, 0))
            painter.setPen(QPen(QColor(0, 0, 0, 0)))
            painter.setBrush(QBrush(ig2))
            painter.drawEllipse(QPointF(ix_x, height * 0.9), sz, sz)
            painter.setPen(QColor(ir, ig, ib, int(180 * params.intensity)))
            from PyQt6.QtCore import QRectF
            painter.drawText(QRectF(ix_x - 15, height * 0.9 - 8, 30, 16),
                             0x0084, label)


# ---------------------------------------------------------------------------
#  Beat Shockwave  (full-screen concentric shockwaves on beat)
# ---------------------------------------------------------------------------

class BeatShockwaveEffect(BaseVisualEffect):
    name = "Beat Shockwave"
    description = "Massive concentric shockwaves explode from centre on every beat"

    def __init__(self):
        super().__init__()
        self._waves: list[dict] = []
        self._prev_count: int = 0
        self._bg_flash: float = 0.0

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QRadialGradient, QBrush
        from PyQt6.QtCore import QPointF

        mic = MicBeatDetector.get()
        speed = params.speed
        cx, cy = width / 2, height / 2
        max_r = math.hypot(cx, cy) * 1.5

        # bg flash
        if mic.beat_count != self._prev_count:
            self._bg_flash = 1.0
            for _ in range(min(mic.beat_count - self._prev_count, 3)):
                self._waves.append({
                    'r': 0.0, 'speed': random.uniform(400, 800) * speed,
                    'thick': random.uniform(8, 30) * params.scale,
                    'color_t': random.random(),
                    'intensity': mic.beat_intensity,
                })
            self._prev_count = mic.beat_count
        self._bg_flash = max(0.0, self._bg_flash - 0.04 * speed)

        # background
        bg_v = int(8 + 30 * self._bg_flash * mic.bass_energy)
        painter.fillRect(0, 0, width, height, QColor(bg_v, bg_v // 2, bg_v // 3))

        # energy ambient glow
        if mic.energy > 0.05:
            er, eg, eb = _get_palette_color(params.colors, (t * 0.05) % 1.0)
            ea = int(40 * mic.energy * params.intensity)
            g = QRadialGradient(QPointF(cx, cy), max_r * 0.6)
            g.setColorAt(0.0, QColor(er, eg, eb, ea))
            g.setColorAt(1.0, QColor(0, 0, 0, 0))
            painter.setPen(QPen(QColor(0, 0, 0, 0)))
            painter.setBrush(QBrush(g))
            painter.drawRect(0, 0, width, height)

        alive = []
        for w in self._waves:
            w['r'] += w['speed'] * 0.016
            if w['r'] < max_r:
                fade = 1.0 - w['r'] / max_r
                r, g_, b = _get_palette_color(params.colors, w['color_t'])
                alpha = int(220 * fade * w['intensity'] * params.intensity)
                thick = w['thick'] * fade

                # outer glow
                painter.setPen(QPen(QColor(r, g_, b, alpha // 3), thick * 2.5))
                painter.drawEllipse(QPointF(cx, cy), w['r'], w['r'])
                # bright core
                painter.setPen(QPen(QColor(min(r + 60, 255), min(g_ + 60, 255),
                                          min(b + 60, 255), alpha), thick))
                painter.drawEllipse(QPointF(cx, cy), w['r'], w['r'])
                alive.append(w)
        self._waves = alive[-30:]


# ---------------------------------------------------------------------------
#  Beat Kaleidoscope  (rotating kaleidoscope driven by mic)
# ---------------------------------------------------------------------------

class BeatKaleidoscopeEffect(BaseVisualEffect):
    name = "Beat Kaleidoscope"
    description = "Kaleidoscope pattern that rotates and pulses with mic beats"

    def __init__(self):
        super().__init__()
        self._prev_count: int = 0
        self._flash: float = 0.0
        self._spin_speed: float = 0.5

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QBrush
        from PyQt6.QtCore import QPointF

        mic = MicBeatDetector.get()
        speed = params.speed

        if mic.beat_count != self._prev_count:
            self._flash = 1.0
            self._spin_speed = 2.0 + mic.beat_intensity * 3.0
            self._prev_count = mic.beat_count
        self._flash = max(0.0, self._flash - 0.03 * speed)
        self._spin_speed = max(0.3, self._spin_speed * 0.98)

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        cx, cy = width / 2, height / 2
        max_r = min(width, height) * 0.48 * params.scale

        segments = max(6, params.line_count * 2)
        segment_angle = math.pi * 2 / segments
        rotation = t * speed * self._spin_speed

        layers = max(8, int(20 * params.density))
        for layer in range(layers):
            layer_frac = layer / layers
            r_dist = max_r * layer_frac

            # Modulate by energy bands
            band_mod = 1.0
            if layer_frac < 0.33:
                band_mod = 1.0 + mic.bass_energy * 2.0
            elif layer_frac < 0.66:
                band_mod = 1.0 + mic.mid_energy * 1.5
            else:
                band_mod = 1.0 + mic.treble_energy * 1.0
            r_dist *= min(band_mod, 2.0)

            for seg in range(segments):
                angle = seg * segment_angle + rotation + layer * 0.1
                nx = cx + r_dist * math.cos(angle)
                ny = cy + r_dist * math.sin(angle)

                color_t = (layer_frac + seg / segments + t * speed * 0.05) % 1.0
                r, g, b = _get_palette_color(params.colors, color_t)
                bright = 1.0 + self._flash * 0.5
                a = int(min(255, 180 * params.intensity * bright * (1.0 - layer_frac * 0.5)))

                size = max(3, (max_r * 0.05) * (1.0 + mic.energy) * params.scale)
                painter.setPen(QPen(QColor(0, 0, 0, 0)))
                painter.setBrush(QBrush(QColor(min(int(r * bright), 255),
                                               min(int(g * bright), 255),
                                               min(int(b * bright), 255), a)))
                painter.drawEllipse(QPointF(nx, ny), size, size)

                # Connect adjacent layers
                if layer > 0:
                    prev_r = max_r * ((layer - 1) / layers)
                    if layer_frac < 0.33:
                        prev_r *= min(1.0 + mic.bass_energy * 2.0, 2.0)
                    elif layer_frac < 0.66:
                        prev_r *= min(1.0 + mic.mid_energy * 1.5, 2.0)
                    prev_angle = angle - 0.1
                    px = cx + prev_r * math.cos(prev_angle)
                    py = cy + prev_r * math.sin(prev_angle)
                    painter.setPen(QPen(QColor(r, g, b, a // 3), 1))
                    painter.drawLine(QPointF(px, py), QPointF(nx, ny))


# ---------------------------------------------------------------------------
#  Beat Terrain  (3D terrain mesh that deforms with bass)
# ---------------------------------------------------------------------------

class BeatTerrainEffect(BaseVisualEffect):
    name = "Beat Terrain"
    description = "Perspective grid terrain that deforms dramatically on beats"

    def __init__(self):
        super().__init__()
        self._prev_count: int = 0
        self._impact: float = 0.0

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen
        from PyQt6.QtCore import QPointF

        mic = MicBeatDetector.get()
        speed = params.speed

        if mic.beat_count != self._prev_count:
            self._impact = 1.0
            self._prev_count = mic.beat_count
        self._impact = max(0.0, self._impact - 0.03 * speed)

        painter.fillRect(0, 0, width, height, QColor(0, 0, 8))

        cols = max(20, int(40 * params.density))
        rows = max(15, int(30 * params.density))
        horizon = height * 0.35
        bass = mic.bass_energy

        def project(col, row):
            fx = (col / cols - 0.5) * 2.0
            fy = row / rows
            depth = 0.1 + fy * 0.9
            # Height from noise + beat impact
            wave = math.sin(col * 0.5 + t * speed * 2) * math.cos(row * 0.3 + t * speed)
            beat_h = self._impact * 0.6 * math.sin(col * 0.8 + row * 0.5)
            h = (wave * 0.15 + beat_h + bass * 0.4 * math.sin(col * 0.3)) * (1.0 - fy * 0.3)
            sx = width / 2 + fx * width * 0.6 / depth
            sy = horizon + fy * (height - horizon) - h * height * 0.3 / depth
            return QPointF(sx, sy), depth

        for row in range(rows):
            for col in range(cols):
                p1, d1 = project(col, row)
                color_t = (row / rows + t * speed * 0.03) % 1.0
                r, g, b = _get_palette_color(params.colors, color_t)
                bright = 1.0 + self._impact * 0.8
                a = int(min(255, (200 - row * 3) * params.intensity * bright))

                if col < cols - 1:
                    p2, _ = project(col + 1, row)
                    painter.setPen(QPen(QColor(min(int(r * bright), 255),
                                               min(int(g * bright), 255),
                                               min(int(b * bright), 255), max(0, a)),
                                       max(1, params.line_thickness - 1)))
                    painter.drawLine(p1, p2)
                if row < rows - 1:
                    p3, _ = project(col, row + 1)
                    painter.setPen(QPen(QColor(r, g, b, max(0, a // 2)), 1))
                    painter.drawLine(p1, p3)

        # Sky glow on beat
        if self._impact > 0.05:
            from PyQt6.QtGui import QLinearGradient, QBrush
            g = QLinearGradient(0, 0, 0, horizon)
            r0, g0, b0 = _get_palette_color(params.colors, (t * 0.1) % 1.0)
            ia = int(50 * self._impact * params.intensity)
            g.setColorAt(0.0, QColor(r0, g0, b0, ia))
            g.setColorAt(1.0, QColor(0, 0, 0, 0))
            painter.fillRect(0, 0, width, int(horizon), QBrush(g))


# ---------------------------------------------------------------------------
#  Beat Starburst  (radiating lines that stretch on beat)
# ---------------------------------------------------------------------------

class BeatStarburstEffect(BaseVisualEffect):
    name = "Beat Starburst"
    description = "Star rays that explode outward from centre on every beat"

    def __init__(self):
        super().__init__()
        self._prev_count: int = 0
        self._burst: float = 0.0
        self._ray_offsets: list[float] = [random.uniform(0, 1) for _ in range(60)]

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QRadialGradient, QBrush
        from PyQt6.QtCore import QPointF

        mic = MicBeatDetector.get()
        speed = params.speed

        if mic.beat_count != self._prev_count:
            self._burst = 1.0
            self._prev_count = mic.beat_count
        self._burst = max(0.0, self._burst - 0.025 * speed)

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        cx, cy = width / 2, height / 2
        max_len = math.hypot(cx, cy)
        num_rays = max(12, params.line_count * 6)

        # Ensure offsets match
        while len(self._ray_offsets) < num_rays:
            self._ray_offsets.append(random.uniform(0, 1))

        # Centre glow
        glow_size = max_len * (0.15 + 0.5 * self._burst + 0.2 * mic.energy)
        r0, g0, b0 = _get_palette_color(params.colors, (t * speed * 0.05) % 1.0)
        ga = int((40 + 150 * self._burst) * params.intensity)
        grad = QRadialGradient(QPointF(cx, cy), max(glow_size, 1))
        grad.setColorAt(0.0, QColor(255, 255, 255, ga // 2))
        grad.setColorAt(0.2, QColor(r0, g0, b0, ga))
        grad.setColorAt(1.0, QColor(r0, g0, b0, 0))
        painter.setPen(QPen(QColor(0, 0, 0, 0)))
        painter.setBrush(QBrush(grad))
        painter.drawEllipse(QPointF(cx, cy), glow_size, glow_size)

        for i in range(num_rays):
            angle = (i / num_rays) * math.pi * 2 + t * speed * 0.3
            off = self._ray_offsets[i % len(self._ray_offsets)]

            # Ray length driven by energy + burst
            base_len = max_len * 0.2
            energy_len = max_len * 0.4 * mic.energy
            burst_len = max_len * 0.8 * self._burst * (0.5 + off * 0.5)
            ray_len = base_len + energy_len + burst_len

            # Thickness
            thick = max(1, params.line_thickness) * (1.0 + self._burst * 3 * off)

            color_t = (i / num_rays + t * speed * 0.03) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)
            alpha = int(min(255, (100 + 155 * self._burst) * params.intensity))

            ex = cx + math.cos(angle) * ray_len
            ey = cy + math.sin(angle) * ray_len

            # Glow layer
            painter.setPen(QPen(QColor(r, g, b, alpha // 3), thick * 3))
            painter.drawLine(QPointF(cx, cy), QPointF(ex, ey))
            # Core
            painter.setPen(QPen(QColor(min(r + 80, 255), min(g + 80, 255),
                                       min(b + 80, 255), alpha), thick))
            painter.drawLine(QPointF(cx, cy), QPointF(ex, ey))


# ---------------------------------------------------------------------------
#  Beat Tiles  (grid tiles that light up on beat like a dance floor)
# ---------------------------------------------------------------------------

class BeatTilesEffect(BaseVisualEffect):
    name = "Beat Tiles"
    description = "Dance-floor grid tiles that flash and ripple on beats"

    def __init__(self):
        super().__init__()
        self._prev_count: int = 0
        self._tile_energy: list[list[float]] = []
        self._cols = 0
        self._rows = 0

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QBrush, QPen
        from PyQt6.QtCore import QRectF

        mic = MicBeatDetector.get()
        speed = params.speed

        cols = max(6, params.line_count * 3)
        rows = max(4, int(cols * height / width))
        tile_w = width / cols
        tile_h = height / rows

        # Reinit grid on size change
        if cols != self._cols or rows != self._rows:
            self._tile_energy = [[0.0] * cols for _ in range(rows)]
            self._cols = cols
            self._rows = rows

        # On beat: splash energy from a random epicentre
        if mic.beat_count != self._prev_count:
            diff = mic.beat_count - self._prev_count
            self._prev_count = mic.beat_count
            for _ in range(min(diff, 3)):
                er = random.randint(0, rows - 1)
                ec = random.randint(0, cols - 1)
                for rr in range(rows):
                    for cc in range(cols):
                        dist = math.hypot(rr - er, cc - ec)
                        energy = max(0.0, mic.beat_intensity * (1.0 - dist / max(rows, cols) * 0.8))
                        self._tile_energy[rr][cc] = min(1.0, self._tile_energy[rr][cc] + energy)

        # Also add ambient energy from mic
        for rr in range(rows):
            for cc in range(cols):
                # Band mapped to rows
                frac = rr / max(rows - 1, 1)
                if frac < 0.33:
                    self._tile_energy[rr][cc] = max(self._tile_energy[rr][cc],
                                                    mic.bass_energy * 0.4)
                elif frac < 0.66:
                    self._tile_energy[rr][cc] = max(self._tile_energy[rr][cc],
                                                    mic.mid_energy * 0.3)

        painter.fillRect(0, 0, width, height, QColor(5, 5, 8))
        gap = max(1, int(tile_w * 0.06))

        for rr in range(rows):
            for cc in range(cols):
                e = self._tile_energy[rr][cc]
                x = cc * tile_w + gap
                y = rr * tile_h + gap
                tw = tile_w - gap * 2
                th = tile_h - gap * 2

                color_t = ((rr + cc) / (rows + cols) + t * speed * 0.03) % 1.0
                r, g, b = _get_palette_color(params.colors, color_t)
                bright = e
                alpha = int(max(15, 255 * bright) * params.intensity)

                painter.setPen(QPen(QColor(r, g, b, min(alpha, 100)), 1))
                painter.setBrush(QBrush(QColor(int(r * bright), int(g * bright),
                                               int(b * bright), alpha)))
                if params.rounded:
                    painter.drawRoundedRect(QRectF(x, y, tw, th), 4, 4)
                else:
                    painter.drawRect(QRectF(x, y, tw, th))

                # Decay
                self._tile_energy[rr][cc] = max(0.0, e - 0.03 * speed)


# ---------------------------------------------------------------------------
#  Beat Helix  (double helix that pumps with bass)
# ---------------------------------------------------------------------------

class BeatHelixEffect(BaseVisualEffect):
    name = "Beat Helix"
    description = "Double helix DNA strands that pulse and twist with the beat"

    def __init__(self):
        super().__init__()
        self._prev_count: int = 0
        self._pump: float = 0.0

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QBrush
        from PyQt6.QtCore import QPointF

        mic = MicBeatDetector.get()
        speed = params.speed

        if mic.beat_count != self._prev_count:
            self._pump = 1.0
            self._prev_count = mic.beat_count
        self._pump = max(0.0, self._pump - 0.03 * speed)

        painter.fillRect(0, 0, width, height, QColor(0, 0, 5))
        cx = width / 2
        amp_base = width * 0.25 * params.scale
        amp = amp_base * (1.0 + self._pump * 0.6 + mic.bass_energy * 0.5)
        segments = max(80, int(height * 0.5))
        twist_speed = speed * (2.0 + self._pump * 4.0)

        thickness = max(2, params.line_thickness)

        prev_a = prev_b = None
        for i in range(segments):
            frac = i / segments
            y = frac * height
            angle = frac * math.pi * 6 + t * twist_speed

            # Energy modulation per segment
            seg_energy = mic.energy * math.sin(frac * math.pi * 4 + t * 2) * 0.3
            local_amp = amp * (1.0 + seg_energy)

            xa = cx + local_amp * math.sin(angle)
            xb = cx - local_amp * math.sin(angle)

            color_t1 = (frac + t * speed * 0.05) % 1.0
            color_t2 = (frac + 0.5 + t * speed * 0.05) % 1.0
            r1, g1, b1 = _get_palette_color(params.colors, color_t1)
            r2, g2, b2 = _get_palette_color(params.colors, color_t2)
            bright = 1.0 + self._pump * 0.5
            a = int(min(255, 220 * params.intensity * bright))

            pa = QPointF(xa, y)
            pb = QPointF(xb, y)
            if prev_a is not None:
                painter.setPen(QPen(QColor(min(int(r1 * bright), 255),
                                          min(int(g1 * bright), 255),
                                          min(int(b1 * bright), 255), a), thickness))
                painter.drawLine(prev_a, pa)
                painter.setPen(QPen(QColor(min(int(r2 * bright), 255),
                                          min(int(g2 * bright), 255),
                                          min(int(b2 * bright), 255), a), thickness))
                painter.drawLine(prev_b, pb)

            # Cross-links on beat or every Nth segment
            if i % max(3, segments // 15) == 0:
                link_a = int(80 * params.intensity * (0.3 + self._pump * 0.7))
                painter.setPen(QPen(QColor(200, 200, 220, link_a), 1))
                painter.drawLine(pa, pb)

            prev_a = pa
            prev_b = pb

        # Glow balls at strand intersections
        for i in range(0, segments, max(1, segments // 10)):
            frac = i / segments
            y = frac * height
            angle = frac * math.pi * 6 + t * twist_speed
            if abs(math.sin(angle)) < 0.1:
                ix = cx
                r0, g0, b0 = _get_palette_color(params.colors, frac)
                ga = int(120 * params.intensity * (0.5 + self._pump * 0.5))
                painter.setPen(QPen(QColor(0, 0, 0, 0)))
                painter.setBrush(QBrush(QColor(r0, g0, b0, ga)))
                sz = max(4, 10 * params.scale * (1 + self._pump))
                painter.drawEllipse(QPointF(ix, y), sz, sz)


# ---------------------------------------------------------------------------
#  Beat Lightning  (forked lightning on beat)
# ---------------------------------------------------------------------------

class BeatLightningEffect(BaseVisualEffect):
    name = "Beat Lightning"
    description = "Massive forked lightning bolts that strike on every beat"

    def __init__(self):
        super().__init__()
        self._prev_count: int = 0
        self._bolts: list[dict] = []
        self._bg_flash: float = 0.0

    def _make_bolt(self, x1, y1, x2, y2, depth=0):
        """Recursively generate a jagged bolt path with forks."""
        points = []
        segments = max(5, 15 - depth * 3)
        forks = []
        for i in range(segments + 1):
            frac = i / segments
            mx = x1 + (x2 - x1) * frac
            my = y1 + (y2 - y1) * frac
            if 0 < i < segments:
                jitter = (abs(x2 - x1) + abs(y2 - y1)) * 0.12 / (depth + 1)
                mx += random.uniform(-jitter, jitter)
                my += random.uniform(-jitter * 0.5, jitter * 0.5)
            points.append((mx, my))
            # Random fork
            if depth < 2 and i > 1 and i < segments - 1 and random.random() < 0.25:
                fork_end_x = mx + random.uniform(-100, 100)
                fork_end_y = my + random.uniform(50, 150)
                forks.append(self._make_bolt(mx, my, fork_end_x, fork_end_y, depth + 1))
        return {'points': points, 'forks': forks, 'depth': depth}

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen
        from PyQt6.QtCore import QPointF

        mic = MicBeatDetector.get()
        speed = params.speed

        if mic.beat_count != self._prev_count:
            self._bg_flash = 1.0
            self._bolts.clear()
            for _ in range(random.randint(1, 3)):
                sx = random.uniform(width * 0.1, width * 0.9)
                self._bolts.append({
                    'bolt': self._make_bolt(sx, 0, sx + random.uniform(-100, 100), height),
                    'life': random.uniform(0.2, 0.5),
                    'age': 0.0,
                    'color_t': random.random(),
                })
            self._prev_count = mic.beat_count
        self._bg_flash = max(0.0, self._bg_flash - 0.06 * speed)

        # Background: flash white then dark
        bg_v = int(200 * self._bg_flash)
        painter.fillRect(0, 0, width, height, QColor(bg_v, bg_v, int(bg_v * 0.9)))

        def draw_bolt(bolt_data, parent_alpha):
            pts = bolt_data['points']
            depth = bolt_data['depth']
            for j in range(len(pts) - 1):
                x1, y1 = pts[j]
                x2, y2 = pts[j + 1]
                for layer_w, alpha_mul in [(8 - depth * 2, 0.2), (4 - depth, 0.5), (2, 1.0)]:
                    a = int(parent_alpha * alpha_mul)
                    w = max(1, layer_w)
                    if layer_w > 4:
                        painter.setPen(QPen(QColor(r, g, b, max(0, a)), w))
                    else:
                        painter.setPen(QPen(QColor(min(r + 100, 255), min(g + 100, 255),
                                                   255, max(0, a)), w))
                    painter.drawLine(QPointF(x1, y1), QPointF(x2, y2))
            for fork in bolt_data['forks']:
                draw_bolt(fork, int(parent_alpha * 0.6))

        alive = []
        for bolt_entry in self._bolts:
            bolt_entry['age'] += 0.016 * speed
            if bolt_entry['age'] < bolt_entry['life']:
                fade = 1.0 - bolt_entry['age'] / bolt_entry['life']
                r, g, b = _get_palette_color(params.colors, bolt_entry['color_t'])
                # Override for lightning: blueish-white bias
                r = min(255, r + 100)
                g = min(255, g + 100)
                b = 255
                alpha = int(255 * fade * params.intensity)
                draw_bolt(bolt_entry['bolt'], alpha)
                alive.append(bolt_entry)
        self._bolts = alive


# ---------------------------------------------------------------------------
#  Beat Particle Fountain  (fountain that erupts on beat)
# ---------------------------------------------------------------------------

class BeatFountainEffect(BaseVisualEffect):
    name = "Beat Fountain"
    description = "Particle fountain that erupts powerfully on every beat"

    def __init__(self):
        super().__init__()
        self._particles: list[dict] = []
        self._prev_count: int = 0
        self._init = False
        self._last_t: float = 0.0

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QBrush
        from PyQt6.QtCore import QPointF

        mic = MicBeatDetector.get()
        speed = params.speed
        dt = t - self._last_t if self._init else 0.016
        self._last_t = t
        self._init = True
        dt = min(dt, 0.05)

        painter.fillRect(0, 0, width, height, QColor(0, 0, 5))
        cx = width / 2
        base_y = height * 0.85

        # On beat: big eruption
        if mic.beat_count != self._prev_count:
            burst = max(20, int(params.particle_count * mic.beat_intensity))
            for _ in range(burst):
                angle = random.uniform(-math.pi * 0.8, -math.pi * 0.2)
                vel = random.uniform(200, 700) * speed * mic.beat_intensity
                self._particles.append({
                    'x': cx + random.uniform(-20, 20),
                    'y': base_y,
                    'vx': math.cos(angle) * vel + random.uniform(-40, 40),
                    'vy': math.sin(angle) * vel,
                    'life': random.uniform(0.8, 2.5),
                    'age': 0.0,
                    'color_t': random.random(),
                    'size': random.uniform(2, 7) * params.scale,
                })
            self._prev_count = mic.beat_count

        # Continuous drizzle based on energy
        if mic.energy > 0.05 and random.random() < mic.energy:
            angle = random.uniform(-math.pi * 0.7, -math.pi * 0.3)
            vel = random.uniform(80, 250) * speed * mic.energy
            self._particles.append({
                'x': cx + random.uniform(-30, 30),
                'y': base_y,
                'vx': math.cos(angle) * vel,
                'vy': math.sin(angle) * vel,
                'life': random.uniform(0.5, 1.5),
                'age': 0.0,
                'color_t': random.random(),
                'size': random.uniform(1, 4) * params.scale,
            })

        alive = []
        for p in self._particles:
            p['x'] += p['vx'] * dt
            p['y'] += p['vy'] * dt
            p['vy'] += 400 * dt  # gravity
            p['age'] += dt

            if p['age'] < p['life'] and 0 <= p['x'] <= width and p['y'] <= height + 20:
                fade = 1.0 - p['age'] / p['life']
                r, g, b = _get_palette_color(params.colors, p['color_t'])
                alpha = int(255 * fade * params.intensity)
                sz = p['size'] * fade

                painter.setPen(QPen(QColor(0, 0, 0, 0)))
                painter.setBrush(QBrush(QColor(r, g, b, alpha)))
                painter.drawEllipse(QPointF(p['x'], p['y']), sz, sz)
                alive.append(p)

        self._particles = alive[-3000:]

        # Base glow
        from PyQt6.QtGui import QRadialGradient
        r0, g0, b0 = _get_palette_color(params.colors, (t * 0.1) % 1.0)
        glow_r = width * 0.15 * (0.5 + mic.energy)
        ga = int(60 * mic.energy * params.intensity)
        grad = QRadialGradient(QPointF(cx, base_y), max(glow_r, 1))
        grad.setColorAt(0.0, QColor(r0, g0, b0, ga))
        grad.setColorAt(1.0, QColor(r0, g0, b0, 0))
        painter.setBrush(QBrush(grad))
        painter.drawEllipse(QPointF(cx, base_y), glow_r, glow_r * 0.3)


# ---------------------------------------------------------------------------
#  Beat Mandala  (sacred geometry pattern pulsing with audio)
# ---------------------------------------------------------------------------

class BeatMandalaEffect(BaseVisualEffect):
    name = "Beat Mandala"
    description = "Sacred geometry mandala that blooms and rotates with the beat"

    def __init__(self):
        super().__init__()
        self._prev_count: int = 0
        self._bloom: float = 0.0
        self._spin_boost: float = 0.0

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QRadialGradient, QBrush
        from PyQt6.QtCore import QPointF

        mic = MicBeatDetector.get()
        speed = params.speed

        if mic.beat_count != self._prev_count:
            self._bloom = 1.0
            self._spin_boost = 3.0
            self._prev_count = mic.beat_count
        self._bloom = max(0.0, self._bloom - 0.025 * speed)
        self._spin_boost = max(0.0, self._spin_boost * 0.97)

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))
        cx, cy = width / 2, height / 2
        max_r = min(width, height) * 0.48 * params.scale
        rotation = t * speed * (0.3 + self._spin_boost)
        petals = max(6, params.line_count * 2)
        rings = max(4, int(8 * params.density))

        # Centre glow
        glow_sz = max_r * (0.3 + 0.5 * self._bloom + mic.energy * 0.3)
        r0, g0, b0 = _get_palette_color(params.colors, (t * speed * 0.04) % 1.0)
        ga = int((30 + 120 * self._bloom) * params.intensity)
        grad = QRadialGradient(QPointF(cx, cy), max(glow_sz, 1))
        grad.setColorAt(0.0, QColor(255, 255, 255, ga // 2))
        grad.setColorAt(0.3, QColor(r0, g0, b0, ga))
        grad.setColorAt(1.0, QColor(0, 0, 0, 0))
        painter.setPen(QPen(QColor(0, 0, 0, 0)))
        painter.setBrush(QBrush(grad))
        painter.drawEllipse(QPointF(cx, cy), glow_sz, glow_sz)

        thickness = max(1, params.line_thickness)

        for ring in range(rings):
            ring_frac = (ring + 1) / rings
            r_dist = max_r * ring_frac
            # Modulate radius by beat and energy bands
            if ring_frac < 0.4:
                r_dist *= (1.0 + mic.bass_energy * 0.5 + self._bloom * 0.3)
            elif ring_frac < 0.7:
                r_dist *= (1.0 + mic.mid_energy * 0.3 + self._bloom * 0.2)
            else:
                r_dist *= (1.0 + mic.treble_energy * 0.2 + self._bloom * 0.15)

            ring_rot = rotation + ring * 0.15
            color_t = (ring_frac + t * speed * 0.04) % 1.0

            for p in range(petals):
                angle = (p / petals) * math.pi * 2 + ring_rot
                next_angle = ((p + 1) / petals) * math.pi * 2 + ring_rot

                px1 = cx + r_dist * math.cos(angle)
                py1 = cy + r_dist * math.sin(angle)
                px2 = cx + r_dist * math.cos(next_angle)
                py2 = cy + r_dist * math.sin(next_angle)

                # Inner connect
                inner_r = r_dist * 0.6
                ix1 = cx + inner_r * math.cos(angle + math.pi / petals)
                iy1 = cy + inner_r * math.sin(angle + math.pi / petals)

                r, g, b = _get_palette_color(params.colors, (color_t + p / petals) % 1.0)
                bright = 1.0 + self._bloom * 0.4
                a = int(min(255, (150 + 100 * self._bloom) * params.intensity))

                col = QColor(min(int(r * bright), 255), min(int(g * bright), 255),
                             min(int(b * bright), 255), a)
                painter.setPen(QPen(col, thickness))
                painter.drawLine(QPointF(px1, py1), QPointF(px2, py2))
                painter.setPen(QPen(col, max(1, thickness - 1)))
                painter.drawLine(QPointF(px1, py1), QPointF(ix1, iy1))
                painter.drawLine(QPointF(px2, py2), QPointF(ix1, iy1))


# ---------------------------------------------------------------------------
#  Beat Glitch Grid  (full-screen random block glitch on beat)
# ---------------------------------------------------------------------------

class BeatGlitchEffect(BaseVisualEffect):
    name = "Beat Glitch"
    description = "Full-screen glitch blocks that scramble on every beat"

    def __init__(self):
        super().__init__()
        self._prev_count: int = 0
        self._glitch_time: float = 0.0
        self._blocks: list[dict] = []

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QBrush, QPen
        from PyQt6.QtCore import QRectF

        mic = MicBeatDetector.get()
        speed = params.speed

        # On beat: generate new glitch blocks
        if mic.beat_count != self._prev_count:
            self._glitch_time = t
            self._blocks.clear()
            num_blocks = random.randint(8, 30)
            for _ in range(num_blocks):
                bw = random.uniform(width * 0.05, width * 0.5)
                bh = random.uniform(height * 0.01, height * 0.15)
                self._blocks.append({
                    'x': random.uniform(-bw * 0.2, width - bw * 0.8),
                    'y': random.uniform(0, height - bh),
                    'w': bw, 'h': bh,
                    'color_t': random.random(),
                    'offset_x': random.uniform(-50, 50),
                    'alpha': random.uniform(0.3, 1.0),
                    'scanlines': random.random() > 0.5,
                })
            self._prev_count = mic.beat_count

        glitch_age = t - self._glitch_time
        glitch_active = glitch_age < 0.3 / max(speed * 0.5, 0.1)

        # Base colour from energy
        bg_r = int(mic.bass_energy * 15)
        bg_g = int(mic.mid_energy * 10)
        bg_b = int(mic.treble_energy * 20)
        painter.fillRect(0, 0, width, height, QColor(bg_r, bg_g, bg_b))

        if glitch_active:
            fade = max(0.0, 1.0 - glitch_age * 4 * speed)
            for blk in self._blocks:
                r, g, b = _get_palette_color(params.colors, blk['color_t'])
                alpha = int(255 * blk['alpha'] * fade * params.intensity)

                # Horizontal shift on glitch
                shift = blk['offset_x'] * fade * (1.0 + mic.energy)
                bx = blk['x'] + shift
                by = blk['y']
                bw = blk['w']
                bh = blk['h']

                painter.setPen(QPen(QColor(0, 0, 0, 0)))
                painter.setBrush(QBrush(QColor(r, g, b, alpha)))
                painter.drawRect(QRectF(bx, by, bw, bh))

                if blk['scanlines']:
                    for sl in range(0, int(bh), 3):
                        painter.fillRect(QRectF(bx, by + sl, bw, 1),
                                         QColor(0, 0, 0, alpha // 3))

            # Random full-width scan lines
            for _ in range(int(5 * fade)):
                sy = random.uniform(0, height)
                sh = random.uniform(1, 4)
                r, g, b = _get_palette_color(params.colors, random.random())
                painter.fillRect(QRectF(0, sy, width, sh),
                                 QColor(r, g, b, int(100 * fade * params.intensity)))
        else:
            # Ambient: subtle flickering scan lines driven by energy
            if mic.energy > 0.05:
                for _ in range(int(mic.energy * 8)):
                    sy = random.uniform(0, height)
                    r, g, b = _get_palette_color(params.colors, random.random())
                    a = int(40 * mic.energy * params.intensity)
                    painter.fillRect(QRectF(0, sy, width, 2), QColor(r, g, b, a))


# ---------------------------------------------------------------------------
#  Beat Orbit  (orbiting planets that speed up on beat)
# ---------------------------------------------------------------------------

class BeatOrbitEffect(BaseVisualEffect):
    name = "Beat Orbit"
    description = "Orbiting circles that speed up and grow on beats"

    def __init__(self):
        super().__init__()
        self._prev_count: int = 0
        self._boost: float = 0.0
        self._orbits: list[dict] = []
        self._init = False

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QBrush, QRadialGradient
        from PyQt6.QtCore import QPointF

        mic = MicBeatDetector.get()
        speed = params.speed
        cx, cy = width / 2, height / 2

        if not self._init:
            num_orbits = max(4, params.particle_count // 10)
            self._orbits = []
            for i in range(num_orbits):
                self._orbits.append({
                    'dist': min(width, height) * (0.08 + 0.37 * (i / num_orbits)),
                    'speed': (0.5 + i * 0.3) * speed,
                    'size': max(4, min(width, height) * 0.015 * (1.5 - i / num_orbits)),
                    'offset': random.uniform(0, math.pi * 2),
                    'color_t': i / num_orbits,
                })
            self._init = True

        if mic.beat_count != self._prev_count:
            self._boost = 1.0
            self._prev_count = mic.beat_count
        self._boost = max(0.0, self._boost - 0.03 * speed)

        painter.fillRect(0, 0, width, height, QColor(0, 0, 5))

        # Central star
        star_r = min(width, height) * 0.05 * (1.0 + self._boost * 0.5 + mic.energy * 0.5) * params.scale
        r0, g0, b0 = _get_palette_color(params.colors, (t * 0.03) % 1.0)
        sg = QRadialGradient(QPointF(cx, cy), max(star_r * 2, 1))
        sg.setColorAt(0.0, QColor(255, 255, 240, int(200 * params.intensity)))
        sg.setColorAt(0.3, QColor(r0, g0, b0, int(120 * params.intensity)))
        sg.setColorAt(1.0, QColor(r0, g0, b0, 0))
        painter.setPen(QPen(QColor(0, 0, 0, 0)))
        painter.setBrush(QBrush(sg))
        painter.drawEllipse(QPointF(cx, cy), star_r * 2, star_r * 2)

        # Orbit paths + planets
        for orb in self._orbits:
            dist = orb['dist'] * params.scale * (1.0 + mic.energy * 0.2)
            orb_speed = orb['speed'] * (1.0 + self._boost * 3.0)
            angle = orb['offset'] + t * orb_speed

            # Orbit ring
            r, g, b = _get_palette_color(params.colors, orb['color_t'])
            ring_a = int(30 * params.intensity)
            painter.setPen(QPen(QColor(r, g, b, ring_a), 1))
            painter.setBrush(QBrush(QColor(0, 0, 0, 0)))
            painter.drawEllipse(QPointF(cx, cy), dist, dist * 0.6)  # slight perspective

            # Planet position
            px = cx + dist * math.cos(angle)
            py = cy + dist * 0.6 * math.sin(angle)
            planet_size = orb['size'] * params.scale * (1.0 + self._boost * 0.8 + mic.bass_energy * 0.5)

            # Planet glow
            pg = QRadialGradient(QPointF(px, py), planet_size * 2)
            pa = int(180 * params.intensity)
            pg.setColorAt(0.0, QColor(min(r + 60, 255), min(g + 60, 255), min(b + 60, 255), pa))
            pg.setColorAt(0.4, QColor(r, g, b, pa))
            pg.setColorAt(1.0, QColor(r, g, b, 0))
            painter.setPen(QPen(QColor(0, 0, 0, 0)))
            painter.setBrush(QBrush(pg))
            painter.drawEllipse(QPointF(px, py), planet_size * 2, planet_size * 2)

            # Trail
            trail_pts = 8
            for ti in range(1, trail_pts):
                ta = angle - ti * 0.08 * orb_speed * 0.1
                tx = cx + dist * math.cos(ta)
                ty = cy + dist * 0.6 * math.sin(ta)
                trail_fade = 1.0 - ti / trail_pts
                trail_a = int(60 * trail_fade * params.intensity)
                trail_sz = planet_size * trail_fade * 0.7
                painter.setBrush(QBrush(QColor(r, g, b, trail_a)))
                painter.drawEllipse(QPointF(tx, ty), trail_sz, trail_sz)


# ---------------------------------------------------------------------------
#  Beat Aurora  (northern lights that surge with beats)
# ---------------------------------------------------------------------------

class BeatAuroraEffect(BaseVisualEffect):
    name = "Beat Aurora"
    description = "Northern lights curtain that surges and brightens on beats"

    def __init__(self):
        super().__init__()
        self._prev_count: int = 0
        self._surge: float = 0.0

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QLinearGradient, QBrush
        from PyQt6.QtCore import QPointF, QRectF

        mic = MicBeatDetector.get()
        speed = params.speed

        if mic.beat_count != self._prev_count:
            self._surge = 1.0
            self._prev_count = mic.beat_count
        self._surge = max(0.0, self._surge - 0.02 * speed)

        # Dark sky
        sky = QLinearGradient(0, 0, 0, height)
        sky.setColorAt(0.0, QColor(0, 2, 15))
        sky.setColorAt(1.0, QColor(0, 0, 5))
        painter.fillRect(0, 0, width, height, QBrush(sky))

        num_curtains = max(3, params.line_count)
        points_per = max(20, int(width * 0.05))

        for c in range(num_curtains):
            curtain_t = c / num_curtains
            color_t = (curtain_t + t * speed * 0.03) % 1.0
            r, g, b = _get_palette_color(params.colors, color_t)

            # Vertical position modulated by energy band
            base_y = height * (0.1 + curtain_t * 0.3)
            if curtain_t < 0.33:
                band_mod = mic.bass_energy
            elif curtain_t < 0.66:
                band_mod = mic.mid_energy
            else:
                band_mod = mic.treble_energy

            bright = 1.0 + self._surge * 1.5 + band_mod * 1.0
            amplitude = height * 0.15 * (1.0 + self._surge * 0.8 + band_mod * 0.6)
            drape_height = height * (0.2 + 0.3 * (band_mod + self._surge * 0.5))

            for i in range(points_per):
                frac = i / (points_per - 1)
                x = frac * width
                # Smooth wave
                wave = math.sin(frac * math.pi * 3 + t * speed * 1.5 + c * 2) * 0.5
                wave += math.sin(frac * math.pi * 5 + t * speed * 0.8 + c) * 0.3
                wave += math.sin(frac * math.pi * 1.5 + t * speed * 2.5) * 0.2
                top_y = base_y + wave * amplitude
                bot_y = top_y + drape_height

                # Vertical gradient column
                col_w = max(2, width / points_per + 1)
                grad = QLinearGradient(0, top_y, 0, bot_y)
                a_top = int(min(255, (100 + 155 * self._surge) * bright * params.intensity))
                grad.setColorAt(0.0, QColor(r, g, b, 0))
                grad.setColorAt(0.2, QColor(min(int(r * bright), 255),
                                            min(int(g * bright), 255),
                                            min(int(b * bright), 255), a_top))
                grad.setColorAt(0.6, QColor(r, g, b, a_top // 2))
                grad.setColorAt(1.0, QColor(r, g, b, 0))
                painter.setPen(QPen(QColor(0, 0, 0, 0)))
                painter.setBrush(QBrush(grad))
                painter.drawRect(QRectF(x, top_y, col_w, bot_y - top_y))


# ---------------------------------------------------------------------------
#  Beat Supernova  (full-screen explosion that fills every pixel on beat)
# ---------------------------------------------------------------------------

class BeatSupernovaEffect(BaseVisualEffect):
    name = "Beat Supernova"
    description = "Massive full-screen colour explosion that fills the entire display on every beat"

    def __init__(self):
        super().__init__()
        self._prev_count: int = 0
        self._flash: float = 0.0
        self._debris: list[dict] = []
        self._core_hue: float = 0.0

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QBrush, QRadialGradient, QLinearGradient
        from PyQt6.QtCore import QPointF, QRectF

        mic = MicBeatDetector.get()
        speed = params.speed
        cx, cy = width / 2, height / 2
        diag = math.hypot(cx, cy)

        if mic.beat_count != self._prev_count:
            self._flash = 1.0
            self._core_hue = random.random()
            # Spawn debris rays filling the screen
            for _ in range(random.randint(40, 80)):
                angle = random.uniform(0, math.pi * 2)
                self._debris.append({
                    'angle': angle, 'speed': random.uniform(600, 2000) * speed,
                    'length': random.uniform(diag * 0.3, diag * 1.2),
                    'pos': 0.0, 'width': random.uniform(3, 20) * params.scale,
                    'color_t': random.random(), 'life': random.uniform(0.4, 1.2),
                    'age': 0.0,
                })
            self._prev_count = mic.beat_count
        self._flash = max(0.0, self._flash - 0.03 * speed)

        # Background: white flash → colour wash → black
        if self._flash > 0.7:
            v = int(255 * ((self._flash - 0.7) / 0.3))
            painter.fillRect(0, 0, width, height, QColor(v, v, v))
        elif self._flash > 0.0:
            r0, g0, b0 = _get_palette_color(params.colors, self._core_hue)
            v = self._flash / 0.7
            painter.fillRect(0, 0, width, height,
                             QColor(int(r0 * v), int(g0 * v), int(b0 * v)))
        else:
            painter.fillRect(0, 0, width, height, QColor(0, 0, 0))

        # Full-screen radial energy wash
        energy_r = diag * (0.5 + mic.energy * 1.5 + self._flash)
        r1, g1, b1 = _get_palette_color(params.colors, (t * speed * 0.06) % 1.0)
        ea = int(min(255, (40 + 200 * self._flash) * params.intensity))
        eg = QRadialGradient(QPointF(cx, cy), max(energy_r, 1))
        eg.setColorAt(0.0, QColor(r1, g1, b1, ea))
        eg.setColorAt(0.5, QColor(r1, g1, b1, ea // 3))
        eg.setColorAt(1.0, QColor(0, 0, 0, 0))
        painter.setPen(QPen(QColor(0, 0, 0, 0)))
        painter.setBrush(QBrush(eg))
        painter.drawRect(0, 0, width, height)

        # Debris streaks
        alive = []
        for d in self._debris:
            d['pos'] += d['speed'] * 0.016
            d['age'] += 0.016 * speed
            if d['age'] < d['life']:
                fade = 1.0 - d['age'] / d['life']
                r, g, b = _get_palette_color(params.colors, d['color_t'])
                alpha = int(255 * fade * params.intensity)
                tail = max(0, d['pos'] - d['length'])
                cos_a = math.cos(d['angle'])
                sin_a = math.sin(d['angle'])
                x1 = cx + cos_a * tail
                y1 = cy + sin_a * tail
                x2 = cx + cos_a * d['pos']
                y2 = cy + sin_a * d['pos']
                # Glow
                painter.setPen(QPen(QColor(r, g, b, alpha // 3), d['width'] * 2.5))
                painter.drawLine(QPointF(x1, y1), QPointF(x2, y2))
                # Core
                painter.setPen(QPen(QColor(min(r + 80, 255), min(g + 80, 255),
                                           min(b + 80, 255), alpha), d['width']))
                painter.drawLine(QPointF(x1, y1), QPointF(x2, y2))
                alive.append(d)
        self._debris = alive[-300:]

        # Bass shockwave ring
        if mic.bass_energy > 0.1:
            ring_r = diag * mic.bass_energy * 1.2 * params.scale
            rb, gb, bb = _get_palette_color(params.colors, 0.8)
            ba = int(100 * mic.bass_energy * params.intensity)
            painter.setPen(QPen(QColor(rb, gb, bb, ba), max(3, 12 * mic.bass_energy)))
            painter.setBrush(QBrush(QColor(0, 0, 0, 0)))
            painter.drawEllipse(QPointF(cx, cy), ring_r, ring_r)


# ---------------------------------------------------------------------------
#  Beat Tsunami  (horizontal waves that crash across the full screen)
# ---------------------------------------------------------------------------

class BeatTsunamiEffect(BaseVisualEffect):
    name = "Beat Tsunami"
    description = "Massive horizontal colour waves that crash across the entire screen on beats"

    def __init__(self):
        super().__init__()
        self._prev_count: int = 0
        self._waves: list[dict] = []

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QBrush, QLinearGradient
        from PyQt6.QtCore import QRectF

        mic = MicBeatDetector.get()
        speed = params.speed

        if mic.beat_count != self._prev_count:
            # Spawn full-height waves from alternating sides
            side = mic.beat_count % 2  # 0=left, 1=right
            for i in range(random.randint(3, 6)):
                self._waves.append({
                    'x': -width * 0.3 if side == 0 else width * 1.3,
                    'vx': random.uniform(600, 1400) * speed * (1 if side == 0 else -1),
                    'width': random.uniform(width * 0.15, width * 0.5),
                    'color_t': random.random(),
                    'intensity': mic.beat_intensity,
                    'life': random.uniform(0.8, 2.0),
                    'age': 0.0,
                    'wave_phase': random.uniform(0, math.pi * 2),
                    'y_offset': random.uniform(-height * 0.1, height * 0.1),
                })
            self._prev_count = mic.beat_count

        # Background: bass colour tint
        bg_r = int(8 + mic.bass_energy * 30)
        bg_b = int(12 + mic.treble_energy * 25)
        painter.fillRect(0, 0, width, height, QColor(bg_r, 0, bg_b))

        alive = []
        for w in self._waves:
            w['x'] += w['vx'] * 0.016
            w['age'] += 0.016 * speed
            if w['age'] < w['life']:
                fade = 1.0 - (w['age'] / w['life']) ** 0.5
                r, g, b = _get_palette_color(params.colors, w['color_t'])
                alpha = int(220 * fade * w['intensity'] * params.intensity)

                # Draw as tall vertical band with wavy edges
                for row in range(0, height, max(2, height // 80)):
                    wave_off = math.sin(row * 0.02 + t * speed * 3 + w['wave_phase']) * w['width'] * 0.3
                    bx = w['x'] + wave_off
                    bw = w['width'] * (0.7 + 0.3 * math.sin(row * 0.01 + t))
                    row_h = max(3, height // 60)

                    row_alpha = int(alpha * (0.6 + 0.4 * math.sin(row * 0.03 + t * 2)))

                    grad = QLinearGradient(bx, 0, bx + bw, 0)
                    grad.setColorAt(0.0, QColor(r, g, b, 0))
                    grad.setColorAt(0.3, QColor(r, g, b, max(0, min(255, row_alpha))))
                    grad.setColorAt(0.7, QColor(r, g, b, max(0, min(255, row_alpha))))
                    grad.setColorAt(1.0, QColor(r, g, b, 0))
                    painter.setPen(QPen(QColor(0, 0, 0, 0)))
                    painter.setBrush(QBrush(grad))
                    painter.drawRect(QRectF(bx, row + w['y_offset'], bw, row_h))
                alive.append(w)
        self._waves = alive[-40:]

        # Energy line at a random height
        if mic.energy > 0.1:
            ey = height * (0.3 + 0.4 * math.sin(t * 0.5))
            r0, g0, b0 = _get_palette_color(params.colors, (t * 0.1) % 1.0)
            ea = int(60 * mic.energy * params.intensity)
            painter.fillRect(0, int(ey - 2), width, 4, QColor(r0, g0, b0, ea))


# ---------------------------------------------------------------------------
#  Beat Vortex  (spiralling full-screen vortex driven by audio)
# ---------------------------------------------------------------------------

class BeatVortexEffect(BaseVisualEffect):
    name = "Beat Vortex"
    description = "Full-screen spiralling vortex that spins faster and expands with every beat"

    def __init__(self):
        super().__init__()
        self._prev_count: int = 0
        self._spin: float = 1.0
        self._expand: float = 0.0
        self._arms_angle: float = 0.0

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QBrush, QRadialGradient
        from PyQt6.QtCore import QPointF

        mic = MicBeatDetector.get()
        speed = params.speed
        cx, cy = width / 2, height / 2
        diag = math.hypot(cx, cy)

        if mic.beat_count != self._prev_count:
            self._spin = 5.0 + mic.beat_intensity * 8.0
            self._expand = 1.0
            self._prev_count = mic.beat_count
        self._spin = max(0.5, self._spin * 0.97)
        self._expand = max(0.0, self._expand - 0.02 * speed)
        self._arms_angle += self._spin * speed * 0.016

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))

        num_arms = max(3, params.line_count)
        points_per_arm = max(40, int(80 * params.density))
        max_dist = diag * (1.0 + self._expand * 0.5) * params.scale

        for arm in range(num_arms):
            arm_base = (arm / num_arms) * math.pi * 2 + self._arms_angle
            prev_pt = None
            for i in range(points_per_arm):
                frac = i / (points_per_arm - 1)
                dist = frac * max_dist

                # Spiral tightness modulated by bass
                spiral_tight = 3.0 + mic.bass_energy * 4.0 + self._expand * 2.0
                angle = arm_base + frac * spiral_tight * math.pi

                # Wobble from energy
                wobble = math.sin(frac * 8 + t * speed * 3) * dist * 0.05 * mic.energy
                px = cx + (dist + wobble) * math.cos(angle)
                py = cy + (dist + wobble) * math.sin(angle)

                color_t = (frac + arm / num_arms + t * speed * 0.04) % 1.0
                r, g, b = _get_palette_color(params.colors, color_t)
                bright = 1.0 + self._expand * 1.5
                a = int(min(255, (80 + 175 * (1.0 - frac * 0.7)) * params.intensity * bright))

                # Point size grows with distance and beat
                sz = max(2, (4 + 12 * frac * (1 + self._expand)) * params.scale)
                pt = QPointF(px, py)

                if prev_pt is not None:
                    painter.setPen(QPen(QColor(r, g, b, max(0, a // 2)),
                                       max(1, params.line_thickness)))
                    painter.drawLine(prev_pt, pt)

                painter.setPen(QPen(QColor(0, 0, 0, 0)))
                painter.setBrush(QBrush(QColor(min(int(r * bright), 255),
                                               min(int(g * bright), 255),
                                               min(int(b * bright), 255), max(0, a))))
                painter.drawEllipse(pt, sz, sz)
                prev_pt = pt

        # Centre glow
        glow_r = diag * 0.2 * (1.0 + self._expand * 2 + mic.energy)
        r0, g0, b0 = _get_palette_color(params.colors, (t * speed * 0.05) % 1.0)
        ga = int(min(255, (50 + 180 * self._expand) * params.intensity))
        gg = QRadialGradient(QPointF(cx, cy), max(glow_r, 1))
        gg.setColorAt(0.0, QColor(255, 255, 255, ga // 2))
        gg.setColorAt(0.3, QColor(r0, g0, b0, ga))
        gg.setColorAt(1.0, QColor(0, 0, 0, 0))
        painter.setPen(QPen(QColor(0, 0, 0, 0)))
        painter.setBrush(QBrush(gg))
        painter.drawEllipse(QPointF(cx, cy), glow_r, glow_r)


# ---------------------------------------------------------------------------
#  Beat Strobe Matrix  (full-screen flashing grid synced to beat)
# ---------------------------------------------------------------------------

class BeatStrobeMatrixEffect(BaseVisualEffect):
    name = "Beat Strobe Matrix"
    description = "Full-screen flashing colour grid that strobes intensely on every beat"

    def __init__(self):
        super().__init__()
        self._prev_count: int = 0
        self._flash: float = 0.0
        self._pattern: list[list[float]] = []
        self._cols = 0
        self._rows = 0

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QBrush, QPen
        from PyQt6.QtCore import QRectF

        mic = MicBeatDetector.get()
        speed = params.speed

        cols = max(8, params.line_count * 4)
        rows = max(6, int(cols * height / width))
        cell_w = width / cols
        cell_h = height / rows

        if cols != self._cols or rows != self._rows:
            self._pattern = [[random.random() for _ in range(cols)] for _ in range(rows)]
            self._cols = cols
            self._rows = rows

        if mic.beat_count != self._prev_count:
            self._flash = 1.0
            # Randomize pattern on beat
            self._pattern = [[random.random() for _ in range(cols)] for _ in range(rows)]
            self._prev_count = mic.beat_count
        self._flash = max(0.0, self._flash - 0.08 * speed)

        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))

        for rr in range(rows):
            for cc in range(cols):
                p = self._pattern[rr][cc]
                # Cell brightness = pattern * (flash + energy)
                bright = p * (self._flash * 1.5 + mic.energy * 0.5)
                bright = min(1.0, bright)

                if bright < 0.02:
                    continue

                x = cc * cell_w
                y = rr * cell_h

                color_t = (p + t * speed * 0.08) % 1.0
                r, g, b = _get_palette_color(params.colors, color_t)
                a = int(255 * bright * params.intensity)

                painter.setPen(QPen(QColor(0, 0, 0, 0)))
                painter.setBrush(QBrush(QColor(r, g, b, max(0, min(255, a)))))
                painter.drawRect(QRectF(x + 1, y + 1, cell_w - 2, cell_h - 2))

        # Full-screen flash overlay on beat
        if self._flash > 0.5:
            ov = int(200 * (self._flash - 0.5) * 2 * params.intensity)
            r0, g0, b0 = _get_palette_color(params.colors, 0.0)
            painter.fillRect(0, 0, width, height, QColor(r0, g0, b0, max(0, min(255, ov))))


# ---------------------------------------------------------------------------
#  Beat Plasma Morph  (plasma that warps and intensifies with audio)
# ---------------------------------------------------------------------------

class BeatPlasmaMorphEffect(BaseVisualEffect):
    name = "Beat Plasma Morph"
    description = "Full-screen plasma that warps, shifts, and intensifies with every beat"

    def __init__(self):
        super().__init__()
        self._prev_count: int = 0
        self._warp: float = 0.0
        self._phase_offset: float = 0.0

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor
        from PyQt6.QtCore import QRectF

        mic = MicBeatDetector.get()
        speed = params.speed

        if mic.beat_count != self._prev_count:
            self._warp = 1.0
            self._phase_offset += random.uniform(0.5, 2.0)
            self._prev_count = mic.beat_count
        self._warp = max(0.0, self._warp - 0.02 * speed)

        # Render plasma at reduced resolution for performance
        step = max(4, int(8 - params.density * 6))
        bass = mic.bass_energy
        mid = mic.mid_energy
        treble = mic.treble_energy
        tt = t * speed
        warp = self._warp
        phase = self._phase_offset
        intensity = params.intensity

        for y in range(0, height, step):
            fy = y / height
            for x in range(0, width, step):
                fx = x / width

                # Multi-layer plasma formula warped by audio
                v1 = math.sin(fx * 6 + tt * 1.5 + phase)
                v2 = math.sin(fy * 8 + tt * 1.2 + bass * 4)
                v3 = math.sin((fx + fy) * 5 + tt * 0.8 + mid * 3)
                v4 = math.sin(math.hypot(fx - 0.5, fy - 0.5) * 12 + tt * 2 + treble * 5)

                # Warp distortion on beat
                v = (v1 + v2 + v3 + v4) / 4.0
                v += warp * math.sin(fx * 10 + fy * 10 + tt * 5) * 0.5

                # Map to 0..1
                v = (v + 1.0) / 2.0
                # Boost brightness with energy
                v = min(1.0, v * (0.6 + mic.energy * 0.8 + warp * 0.6))

                color_t = (v + tt * 0.02) % 1.0
                r, g, b = _get_palette_color(params.colors, color_t)
                a = int(255 * v * intensity)
                painter.fillRect(QRectF(x, y, step, step),
                                 QColor(r, g, b, max(0, min(255, a))))


# ---------------------------------------------------------------------------
#  Beat Meteor Shower  (diagonal streaks raining across the screen)
# ---------------------------------------------------------------------------

class BeatMeteorShowerEffect(BaseVisualEffect):
    name = "Beat Meteor Shower"
    description = "Full-screen diagonal meteors that rain down intensely on every beat"

    def __init__(self):
        super().__init__()
        self._prev_count: int = 0
        self._meteors: list[dict] = []
        self._init: bool = False
        self._last_t: float = 0.0

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QRadialGradient, QBrush
        from PyQt6.QtCore import QPointF

        mic = MicBeatDetector.get()
        speed = params.speed
        dt = t - self._last_t if self._init else 0.016
        self._last_t = t
        self._init = True
        dt = min(dt, 0.05)
        diag = math.hypot(width, height)

        # Beat burst: spawn a swarm
        if mic.beat_count != self._prev_count:
            for _ in range(random.randint(15, 40)):
                angle = random.uniform(math.pi * 0.6, math.pi * 0.85)  # roughly top-right to bottom-left
                spd = random.uniform(500, 1500) * speed * mic.beat_intensity
                self._meteors.append({
                    'x': random.uniform(-width * 0.1, width * 1.2),
                    'y': random.uniform(-height * 0.3, -10),
                    'vx': math.cos(angle) * spd,
                    'vy': -math.sin(angle) * spd,  # downward
                    'length': random.uniform(40, 200) * params.scale,
                    'width': random.uniform(1, 5) * params.scale,
                    'color_t': random.random(),
                    'life': random.uniform(0.5, 1.5),
                    'age': 0.0,
                })
            self._prev_count = mic.beat_count

        # Ambient meteors from energy
        if mic.energy > 0.1 and random.random() < mic.energy * 0.6:
            angle = random.uniform(math.pi * 0.6, math.pi * 0.85)
            spd = random.uniform(200, 600) * speed * mic.energy
            self._meteors.append({
                'x': random.uniform(0, width * 1.1),
                'y': random.uniform(-50, -5),
                'vx': math.cos(angle) * spd,
                'vy': -math.sin(angle) * spd,
                'length': random.uniform(20, 80) * params.scale,
                'width': random.uniform(1, 3) * params.scale,
                'color_t': random.random(),
                'life': random.uniform(0.5, 1.2),
                'age': 0.0,
            })

        # Subtle background glow from bass
        bg_v = int(5 + mic.bass_energy * 15)
        painter.fillRect(0, 0, width, height, QColor(bg_v, bg_v // 3, bg_v // 2))

        alive = []
        for m in self._meteors:
            m['x'] += m['vx'] * dt
            m['y'] -= m['vy'] * dt  # vy is negative (downward)
            m['age'] += dt * speed

            if m['age'] < m['life'] and -100 < m['x'] < width + 100 and m['y'] < height + 100:
                fade = 1.0 - m['age'] / m['life']
                r, g, b = _get_palette_color(params.colors, m['color_t'])
                alpha = int(255 * fade * params.intensity)

                # Trail behind the meteor
                angle = math.atan2(-m['vy'], m['vx'])
                tail_x = m['x'] - math.cos(angle) * m['length']
                tail_y = m['y'] + math.sin(angle) * m['length']

                # Glow layer
                painter.setPen(QPen(QColor(r, g, b, max(0, alpha // 3)), m['width'] * 4))
                painter.drawLine(QPointF(tail_x, tail_y), QPointF(m['x'], m['y']))
                # Core bright layer
                painter.setPen(QPen(QColor(min(r + 100, 255), min(g + 100, 255),
                                           min(b + 100, 255), max(0, alpha)), m['width']))
                painter.drawLine(QPointF(tail_x, tail_y), QPointF(m['x'], m['y']))

                # Head glow
                head_sz = m['width'] * 2 * fade
                painter.setPen(QPen(QColor(0, 0, 0, 0)))
                painter.setBrush(QBrush(QColor(255, 255, 255, max(0, alpha // 2))))
                painter.drawEllipse(QPointF(m['x'], m['y']), head_sz, head_sz)
                alive.append(m)
        self._meteors = alive[-500:]


# ---------------------------------------------------------------------------
#  Beat Earthquake  (the whole screen shakes and shifts on beat)
# ---------------------------------------------------------------------------

class BeatEarthquakeEffect(BaseVisualEffect):
    name = "Beat Earthquake"
    description = "Full-screen colour blocks that violently shake and shift with every beat"

    def __init__(self):
        super().__init__()
        self._prev_count: int = 0
        self._shake: float = 0.0
        self._blocks: list[dict] = []
        self._offset_x: float = 0.0
        self._offset_y: float = 0.0

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QBrush, QLinearGradient
        from PyQt6.QtCore import QRectF

        mic = MicBeatDetector.get()
        speed = params.speed

        if mic.beat_count != self._prev_count:
            self._shake = 1.0
            # Generate fractured blocks
            self._blocks.clear()
            for _ in range(random.randint(10, 25)):
                bw = random.uniform(width * 0.1, width * 0.6)
                bh = random.uniform(height * 0.1, height * 0.5)
                self._blocks.append({
                    'x': random.uniform(-bw * 0.2, width),
                    'y': random.uniform(-bh * 0.2, height),
                    'w': bw, 'h': bh,
                    'color_t': random.random(),
                    'shift_x': random.uniform(-80, 80),
                    'shift_y': random.uniform(-60, 60),
                })
            self._prev_count = mic.beat_count
        self._shake = max(0.0, self._shake - 0.04 * speed)

        # Screen shake offset
        if self._shake > 0.01:
            self._offset_x = self._shake * random.uniform(-30, 30) * mic.bass_energy
            self._offset_y = self._shake * random.uniform(-20, 20) * mic.bass_energy
        else:
            self._offset_x *= 0.9
            self._offset_y *= 0.9

        painter.save()
        painter.translate(self._offset_x, self._offset_y)

        # Background: energy-driven colour
        bg_r = int(10 + mic.bass_energy * 40)
        bg_g = int(5 + mic.mid_energy * 20)
        bg_b = int(15 + mic.treble_energy * 35)
        painter.fillRect(-50, -50, width + 100, height + 100, QColor(bg_r, bg_g, bg_b))

        # Shifting colour blocks
        for blk in self._blocks:
            fade = self._shake
            if fade < 0.01:
                continue
            r, g, b = _get_palette_color(params.colors, blk['color_t'])
            alpha = int(200 * fade * params.intensity)
            sx = blk['x'] + blk['shift_x'] * self._shake
            sy = blk['y'] + blk['shift_y'] * self._shake

            painter.setPen(QPen(QColor(0, 0, 0, 0)))
            painter.setBrush(QBrush(QColor(r, g, b, max(0, min(255, alpha)))))
            painter.drawRect(QRectF(sx, sy, blk['w'], blk['h']))

        # Full-screen horizontal scan lines for roughness
        num_scans = int(8 + 20 * self._shake)
        for _ in range(num_scans):
            sy = random.uniform(0, height)
            sh = random.uniform(1, 5 + self._shake * 10)
            r, g, b = _get_palette_color(params.colors, random.random())
            sa = int((30 + 120 * self._shake) * mic.energy * params.intensity)
            painter.fillRect(QRectF(-50, sy, width + 100, sh),
                             QColor(r, g, b, max(0, min(255, sa))))

        # Vertical fracture lines
        if self._shake > 0.2:
            for _ in range(int(self._shake * 6)):
                fx = random.uniform(0, width)
                r, g, b = _get_palette_color(params.colors, random.random())
                fa = int(180 * self._shake * params.intensity)
                painter.setPen(QPen(QColor(r, g, b, max(0, min(255, fa))),
                                    random.uniform(1, 4)))
                painter.drawLine(QPointF(fx, 0), QPointF(fx + random.uniform(-20, 20), height))

        painter.restore()


# ---------------------------------------------------------------------------
#  Beat Radar  (rotating radar sweep that pulses with audio)
# ---------------------------------------------------------------------------

class BeatRadarEffect(BaseVisualEffect):
    name = "Beat Radar"
    description = "Full-screen radar sweep that accelerates and flashes blips on every beat"

    def __init__(self):
        super().__init__()
        self._prev_count: int = 0
        self._sweep_angle: float = 0.0
        self._sweep_speed: float = 1.0
        self._blips: list[dict] = []

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QBrush, QRadialGradient, QConicalGradient
        from PyQt6.QtCore import QPointF, QRectF

        mic = MicBeatDetector.get()
        speed = params.speed
        cx, cy = width / 2, height / 2
        radius = math.hypot(cx, cy) * params.scale

        if mic.beat_count != self._prev_count:
            self._sweep_speed = 4.0 + mic.beat_intensity * 6.0
            # Spawn blips
            for _ in range(random.randint(5, 15)):
                angle = random.uniform(0, math.pi * 2)
                dist = random.uniform(radius * 0.1, radius * 0.9)
                self._blips.append({
                    'x': cx + dist * math.cos(angle),
                    'y': cy + dist * math.sin(angle),
                    'size': random.uniform(4, 20) * params.scale,
                    'color_t': random.random(),
                    'life': random.uniform(0.5, 2.0),
                    'age': 0.0,
                })
            self._prev_count = mic.beat_count
        self._sweep_speed = max(0.8, self._sweep_speed * 0.97)
        self._sweep_angle += self._sweep_speed * speed * 0.016 * math.pi * 2

        # Background
        painter.fillRect(0, 0, width, height, QColor(0, 5, 0))

        # Range rings
        r0, g0, b0 = _get_palette_color(params.colors, (t * speed * 0.03) % 1.0)
        for i in range(1, 5):
            ring_r = radius * i / 4
            ra = int(25 * params.intensity)
            painter.setPen(QPen(QColor(r0, g0, b0, ra), 1))
            painter.setBrush(QBrush(QColor(0, 0, 0, 0)))
            painter.drawEllipse(QPointF(cx, cy), ring_r, ring_r)

        # Sweep trail (conical gradient)
        sweep_deg = math.degrees(self._sweep_angle) % 360
        for trail in range(30):
            trail_angle = self._sweep_angle - trail * 0.03
            fade = 1.0 - trail / 30
            ta = int(min(255, (60 + 120 * mic.energy) * fade * params.intensity))
            cos_a = math.cos(trail_angle)
            sin_a = math.sin(trail_angle)
            painter.setPen(QPen(QColor(r0, g0, b0, max(0, ta)), max(2, 4 - trail // 10)))
            painter.drawLine(QPointF(cx, cy),
                             QPointF(cx + radius * cos_a, cy + radius * sin_a))

        # Blips
        alive = []
        for blip in self._blips:
            blip['age'] += 0.016 * speed
            if blip['age'] < blip['life']:
                fade = 1.0 - blip['age'] / blip['life']
                r, g, b = _get_palette_color(params.colors, blip['color_t'])
                ba = int(255 * fade * params.intensity)
                sz = blip['size'] * (0.5 + 0.5 * fade)

                # Glow
                bg = QRadialGradient(QPointF(blip['x'], blip['y']), sz * 2)
                bg.setColorAt(0.0, QColor(r, g, b, max(0, ba)))
                bg.setColorAt(0.5, QColor(r, g, b, max(0, ba // 2)))
                bg.setColorAt(1.0, QColor(r, g, b, 0))
                painter.setPen(QPen(QColor(0, 0, 0, 0)))
                painter.setBrush(QBrush(bg))
                painter.drawEllipse(QPointF(blip['x'], blip['y']), sz * 2, sz * 2)
                alive.append(blip)
        self._blips = alive[-200:]

        # Cross-hairs
        ha = int(40 * params.intensity)
        painter.setPen(QPen(QColor(r0, g0, b0, ha), 1))
        painter.drawLine(QPointF(cx, cy - radius), QPointF(cx, cy + radius))
        painter.drawLine(QPointF(cx - radius, cy), QPointF(cx + radius, cy))


# ---------------------------------------------------------------------------
#  Beat Galaxy Spin  (spiral galaxy that pulses with audio)
# ---------------------------------------------------------------------------

class BeatGalaxySpinEffect(BaseVisualEffect):
    name = "Beat Galaxy Spin"
    description = "Spiral galaxy full of stars that spins and flares with every beat"

    def __init__(self):
        super().__init__()
        self._prev_count: int = 0
        self._flare: float = 0.0
        self._spin_boost: float = 0.0
        self._stars: list[dict] = []
        self._init: bool = False

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QBrush, QRadialGradient
        from PyQt6.QtCore import QPointF

        mic = MicBeatDetector.get()
        speed = params.speed
        cx, cy = width / 2, height / 2
        diag = math.hypot(cx, cy)

        if not self._init:
            num_stars = max(200, params.particle_count * 5)
            self._stars = []
            for _ in range(num_stars):
                arm = random.randint(0, 2)
                dist = random.uniform(0, 1) ** 0.5  # sqrt for uniform disc
                angle_offset = arm * (math.pi * 2 / 3) + dist * 2.5  # spiral
                angle_offset += random.gauss(0, 0.15)  # scatter
                self._stars.append({
                    'dist': dist,
                    'angle_base': angle_offset,
                    'size': random.uniform(1, 4),
                    'color_t': random.random(),
                    'bright': random.uniform(0.3, 1.0),
                })
            self._init = True

        if mic.beat_count != self._prev_count:
            self._flare = 1.0
            self._spin_boost = 3.0 + mic.beat_intensity * 5
            self._prev_count = mic.beat_count
        self._flare = max(0.0, self._flare - 0.025 * speed)
        self._spin_boost = max(0.0, self._spin_boost * 0.97)

        painter.fillRect(0, 0, width, height, QColor(0, 0, 3))

        rotation = t * speed * (0.15 + self._spin_boost * 0.3)
        max_r = diag * 0.8 * params.scale

        # Core glow
        core_r = max_r * (0.15 + self._flare * 0.2 + mic.energy * 0.1)
        r0, g0, b0 = _get_palette_color(params.colors, (t * speed * 0.04) % 1.0)
        ga = int(min(255, (60 + 180 * self._flare) * params.intensity))
        cg = QRadialGradient(QPointF(cx, cy), max(core_r, 1))
        cg.setColorAt(0.0, QColor(255, 255, 240, ga))
        cg.setColorAt(0.3, QColor(r0, g0, b0, ga // 2))
        cg.setColorAt(1.0, QColor(0, 0, 0, 0))
        painter.setPen(QPen(QColor(0, 0, 0, 0)))
        painter.setBrush(QBrush(cg))
        painter.drawEllipse(QPointF(cx, cy), core_r, core_r)

        # Draw stars
        for s in self._stars:
            r_px = s['dist'] * max_r
            # Expand on beat
            r_px *= (1.0 + self._flare * 0.3)
            angle = s['angle_base'] + rotation - s['dist'] * 0.5  # differential rotation

            sx = cx + r_px * math.cos(angle)
            sy = cy + r_px * math.sin(angle) * 0.6  # slight tilt

            bright = s['bright'] * (0.5 + mic.energy * 0.5 + self._flare * 0.8)
            bright = min(1.0, bright)
            r, g, b = _get_palette_color(params.colors, s['color_t'])
            a = int(255 * bright * params.intensity)
            sz = s['size'] * params.scale * (1.0 + self._flare * 0.5)

            painter.setPen(QPen(QColor(0, 0, 0, 0)))
            painter.setBrush(QBrush(QColor(r, g, b, max(0, min(255, a)))))
            painter.drawEllipse(QPointF(sx, sy), sz, sz)

        # Beat flare streaks from centre
        if self._flare > 0.2:
            num_streaks = 8
            for i in range(num_streaks):
                angle = i / num_streaks * math.pi * 2 + rotation
                streak_len = diag * 0.6 * self._flare
                r, g, b = _get_palette_color(params.colors, i / num_streaks)
                sa = int(100 * self._flare * params.intensity)
                painter.setPen(QPen(QColor(r, g, b, max(0, sa)), max(1, 3 * self._flare)))
                painter.drawLine(QPointF(cx, cy),
                                 QPointF(cx + streak_len * math.cos(angle),
                                         cy + streak_len * math.sin(angle) * 0.6))


# ---------------------------------------------------------------------------
#  Beat Pixel Flood  (colour flood that fills screen from edges on beat)
# ---------------------------------------------------------------------------

class BeatPixelFloodEffect(BaseVisualEffect):
    name = "Beat Pixel Flood"
    description = "Colour flood waves that rush in from all edges and fill the screen on every beat"

    def __init__(self):
        super().__init__()
        self._prev_count: int = 0
        self._floods: list[dict] = []

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QBrush, QPen, QRadialGradient
        from PyQt6.QtCore import QRectF, QPointF

        mic = MicBeatDetector.get()
        speed = params.speed
        cx, cy = width / 2, height / 2

        if mic.beat_count != self._prev_count:
            # Spawn floods from all four edges
            for edge in range(4):
                self._floods.append({
                    'edge': edge,  # 0=top, 1=right, 2=bottom, 3=left
                    'progress': 0.0,
                    'speed': random.uniform(1.5, 4.0) * speed,
                    'color_t': random.random(),
                    'intensity': mic.beat_intensity,
                    'life': random.uniform(0.6, 1.5),
                    'age': 0.0,
                })
            self._prev_count = mic.beat_count

        # Dark base with energy tint
        er, eg, eb = _get_palette_color(params.colors, (t * speed * 0.05) % 1.0)
        bg_a = int(15 * mic.energy)
        painter.fillRect(0, 0, width, height, QColor(int(er * 0.05), int(eg * 0.05), int(eb * 0.05)))

        alive = []
        for flood in self._floods:
            flood['progress'] += flood['speed'] * 0.016
            flood['age'] += 0.016 * speed

            if flood['age'] < flood['life'] and flood['progress'] < 1.5:
                fade = 1.0 - flood['age'] / flood['life']
                r, g, b = _get_palette_color(params.colors, flood['color_t'])
                alpha = int(200 * fade * flood['intensity'] * params.intensity)
                prog = min(flood['progress'], 1.0)

                edge = flood['edge']
                if edge == 0:  # top
                    h = height * prog
                    painter.fillRect(QRectF(0, 0, width, h),
                                     QColor(r, g, b, max(0, min(255, alpha))))
                elif edge == 2:  # bottom
                    h = height * prog
                    painter.fillRect(QRectF(0, height - h, width, h),
                                     QColor(r, g, b, max(0, min(255, alpha))))
                elif edge == 3:  # left
                    w = width * prog
                    painter.fillRect(QRectF(0, 0, w, height),
                                     QColor(r, g, b, max(0, min(255, alpha))))
                elif edge == 1:  # right
                    w = width * prog
                    painter.fillRect(QRectF(width - w, 0, w, height),
                                     QColor(r, g, b, max(0, min(255, alpha))))
                alive.append(flood)
        self._floods = alive[-40:]

        # Centre energy pulse
        if mic.energy > 0.05:
            pulse_r = min(width, height) * 0.3 * mic.energy * params.scale
            r0, g0, b0 = _get_palette_color(params.colors, 0.5)
            pa = int(80 * mic.energy * params.intensity)
            pg = QRadialGradient(QPointF(cx, cy), max(pulse_r, 1))
            pg.setColorAt(0.0, QColor(r0, g0, b0, max(0, pa)))
            pg.setColorAt(1.0, QColor(0, 0, 0, 0))
            painter.setPen(QPen(QColor(0, 0, 0, 0)))
            painter.setBrush(QBrush(pg))
            painter.drawEllipse(QPointF(cx, cy), pulse_r, pulse_r)


# ---------------------------------------------------------------------------
#  Beat Firework Storm  (overlapping fireworks filling the whole sky)
# ---------------------------------------------------------------------------

class BeatFireworkStormEffect(BaseVisualEffect):
    name = "Beat Firework Storm"
    description = "Overlapping firework bursts across the entire screen on every beat"

    def __init__(self):
        super().__init__()
        self._prev_count: int = 0
        self._bursts: list[dict] = []
        self._init: bool = False
        self._last_t: float = 0.0

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QColor, QPen, QBrush
        from PyQt6.QtCore import QPointF

        mic = MicBeatDetector.get()
        speed = params.speed
        dt = t - self._last_t if self._init else 0.016
        self._last_t = t
        self._init = True
        dt = min(dt, 0.05)

        # Background: subtle flash then dark
        bg = int(5 + mic.energy * 10)
        painter.fillRect(0, 0, width, height, QColor(bg, bg // 2, bg))

        # Beat: launch bursts across the whole screen
        if mic.beat_count != self._prev_count:
            for _ in range(random.randint(4, 10)):
                bx = random.uniform(width * 0.05, width * 0.95)
                by = random.uniform(height * 0.1, height * 0.7)
                num_particles = random.randint(30, 80)
                color_t = random.random()
                for p in range(num_particles):
                    angle = random.uniform(0, math.pi * 2)
                    vel = random.uniform(100, 500) * speed * mic.beat_intensity
                    self._bursts.append({
                        'x': bx, 'y': by,
                        'vx': math.cos(angle) * vel,
                        'vy': math.sin(angle) * vel,
                        'life': random.uniform(0.5, 1.8),
                        'age': 0.0,
                        'color_t': color_t + random.uniform(-0.05, 0.05),
                        'size': random.uniform(1, 4) * params.scale,
                        'trail': random.random() > 0.5,
                    })
            self._prev_count = mic.beat_count

        # Ambient sparkle from energy
        if mic.energy > 0.15 and random.random() < mic.energy * 0.3:
            bx = random.uniform(0, width)
            by = random.uniform(0, height * 0.8)
            for _ in range(random.randint(5, 15)):
                angle = random.uniform(0, math.pi * 2)
                vel = random.uniform(30, 150) * speed * mic.energy
                self._bursts.append({
                    'x': bx, 'y': by,
                    'vx': math.cos(angle) * vel,
                    'vy': math.sin(angle) * vel,
                    'life': random.uniform(0.3, 0.8),
                    'age': 0.0,
                    'color_t': random.random(),
                    'size': random.uniform(1, 2) * params.scale,
                    'trail': False,
                })

        alive = []
        for p in self._bursts:
            p['x'] += p['vx'] * dt
            p['y'] += p['vy'] * dt
            p['vy'] += 150 * dt  # gravity
            p['vx'] *= 0.99  # drag
            p['vy'] *= 0.99
            p['age'] += dt * speed

            if p['age'] < p['life']:
                fade = 1.0 - (p['age'] / p['life']) ** 0.7
                r, g, b = _get_palette_color(params.colors, p['color_t'])
                alpha = int(255 * fade * params.intensity)
                sz = p['size'] * fade

                painter.setPen(QPen(QColor(0, 0, 0, 0)))
                painter.setBrush(QBrush(QColor(r, g, b, max(0, min(255, alpha)))))
                painter.drawEllipse(QPointF(p['x'], p['y']), sz, sz)

                # Fading trail dot
                if p['trail'] and fade > 0.3:
                    ta = int(alpha * 0.3)
                    tsz = sz * 0.5
                    painter.setBrush(QBrush(QColor(r, g, b, max(0, min(255, ta)))))
                    painter.drawEllipse(QPointF(p['x'] - p['vx'] * dt * 3,
                                                p['y'] - p['vy'] * dt * 3), tsz, tsz)
                alive.append(p)
        self._bursts = alive[-5000:]


# ---------------------------------------------------------------------------
#  Fixture-Aware Beat-Reactive Effects
# ---------------------------------------------------------------------------

class FixtureBeatPulseEffect(BaseVisualEffect):
    """Pulsing circles at each fixture position that throb to the beat."""
    name = "Fixture Aware Beat Pulse"
    description = "Pulsing circles at fixture positions, sized and coloured by beat intensity."

    def __init__(self):
        super().__init__()
        self._prev_count = 0
        self._flash_t: list[float] = []  # per-fixture last-beat time

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QBrush, QColor
        from PyQt6.QtCore import Qt, QPointF
        bd = MicBeatDetector.get()
        is_beat = getattr(bd, 'is_beat', False)
        intensity = getattr(bd, 'beat_intensity', 0.0)
        energy = getattr(bd, 'energy', 0.0)
        bass = getattr(bd, 'bass_energy', 0.0)
        count = getattr(bd, 'beat_count', 0)
        # Periodic render-side diagnostic (every ~5s at 30fps = every 150 frames)
        if not hasattr(self, '_rdiag_n'):
            self._rdiag_n = 0
        self._rdiag_n += 1
        if self._rdiag_n % 150 == 1:
            _beat_diag(f"RENDER source={getattr(bd, 'source', '?')} energy={energy:.3f} bass={bass:.3f} beat={is_beat} count={count} avail={getattr(bd, '_available', '?')}")
        positions = getattr(params, 'fixture_positions', [])
        if not positions:
            # Fallback: generate a grid
            positions = [{'x': 0.2 + 0.2 * i, 'y': 0.3 + 0.2 * j, 'w': 0.08, 'h': 0.05}
                         for i in range(4) for j in range(3)]
        colors = params.colors or ['#ff0000', '#00ff00', '#0000ff']
        spd = params.speed

        # Ensure flash times list matches fixture count
        while len(self._flash_t) < len(positions):
            self._flash_t.append(0.0)

        new_beat = count != self._prev_count
        self._prev_count = count

        painter.setPen(Qt.PenStyle.NoPen)

        for i, fix in enumerate(positions):
            fx = fix.get('x', 0.5) * width
            fy = fix.get('y', 0.5) * height

            if new_beat:
                self._flash_t[i] = t

            age = (t - self._flash_t[i]) * spd
            flash = max(0.0, 1.0 - age * 2.5)

            # Size based on bass energy + flash
            base_r = max(width, height) * 0.03
            r = base_r * (1.0 + bass * 3.0 + flash * 4.0)

            ci = i % len(colors)
            cr, cg, cb = _hex_to_rgb(colors[ci])
            alpha = int(min(255, 80 + flash * 175 + energy * 100))
            painter.setBrush(QBrush(QColor(cr, cg, cb, alpha)))
            painter.drawEllipse(QPointF(fx, fy), r, r)

            # Inner bright core on beat
            if flash > 0.1:
                core_a = int(min(255, flash * 255))
                painter.setBrush(QBrush(QColor(255, 255, 255, core_a)))
                painter.drawEllipse(QPointF(fx, fy), r * 0.3, r * 0.3)


class FixtureBeatRippleEffect(BaseVisualEffect):
    """Expanding ripple rings emanate from fixture positions on each beat."""
    name = "Fixture Aware Beat Ripple"
    description = "Ripple rings expand outward from each fixture on every beat."

    def __init__(self):
        super().__init__()
        self._prev_count = 0
        self._ripples: list[dict] = []  # {'x','y','birth','ci'}

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QPen, QColor
        from PyQt6.QtCore import Qt, QPointF
        bd = MicBeatDetector.get()
        count = getattr(bd, 'beat_count', 0)
        intensity = getattr(bd, 'beat_intensity', 0.0)
        bass = getattr(bd, 'bass_energy', 0.0)
        positions = getattr(params, 'fixture_positions', [])
        if not positions:
            positions = [{'x': 0.2 + 0.15 * i, 'y': 0.3 + 0.2 * j, 'w': 0.08, 'h': 0.05}
                         for i in range(5) for j in range(3)]
        colors = params.colors or ['#ff0000', '#00ff00', '#0000ff']
        spd = params.speed

        new_beat = count != self._prev_count
        self._prev_count = count

        if new_beat:
            for i, fix in enumerate(positions):
                self._ripples.append({
                    'x': fix.get('x', 0.5) * width,
                    'y': fix.get('y', 0.5) * height,
                    'birth': t,
                    'ci': i % len(colors),
                    'power': intensity,
                })

        alive = []
        for rip in self._ripples:
            age = (t - rip['birth']) * spd
            if age > 2.0:
                continue
            alive.append(rip)
            fade = max(0.0, 1.0 - age / 2.0)
            r = age * max(width, height) * 0.4
            cr, cg, cb = _hex_to_rgb(colors[rip['ci'] % len(colors)])
            alpha = int(fade * 200 * rip['power'])
            pen_w = max(1, int(4 * fade * (1 + bass * 3)))
            painter.setPen(QPen(QColor(cr, cg, cb, max(0, min(255, alpha))), pen_w))
            painter.setBrush(Qt.BrushStyle.NoBrush)
            painter.drawEllipse(QPointF(rip['x'], rip['y']), r, r)

        self._ripples = alive[-500:]


class FixtureBeatBeamEffect(BaseVisualEffect):
    """Light beams shoot from fixture positions on beats, crossing the screen."""
    name = "Fixture Aware Beat Beam"
    description = "Beams of light shoot from fixture positions across the screen on each beat."

    def __init__(self):
        super().__init__()
        self._prev_count = 0
        self._beams: list[dict] = []

    def render(self, painter, width, height, t, params):
        import math as _m
        from PyQt6.QtGui import QPen, QColor
        from PyQt6.QtCore import QPointF
        bd = MicBeatDetector.get()
        count = getattr(bd, 'beat_count', 0)
        intensity = getattr(bd, 'beat_intensity', 0.0)
        bass = getattr(bd, 'bass_energy', 0.0)
        energy = getattr(bd, 'energy', 0.0)
        positions = getattr(params, 'fixture_positions', [])
        if not positions:
            positions = [{'x': 0.15 + 0.175 * i, 'y': 0.5, 'w': 0.08, 'h': 0.05}
                         for i in range(5)]
        colors = params.colors or ['#ff0000', '#00ff00', '#0000ff']
        spd = params.speed

        new_beat = count != self._prev_count
        self._prev_count = count

        if new_beat:
            for i, fix in enumerate(positions):
                angle = _m.pi * 2 * ((t * 0.7 + i * 0.618) % 1.0)
                self._beams.append({
                    'x': fix.get('x', 0.5) * width,
                    'y': fix.get('y', 0.5) * height,
                    'angle': angle,
                    'birth': t,
                    'ci': i % len(colors),
                    'power': intensity,
                })

        diag = _m.hypot(width, height)
        alive = []
        for beam in self._beams:
            age = (t - beam['birth']) * spd
            if age > 1.5:
                continue
            alive.append(beam)
            fade = max(0.0, 1.0 - age / 1.5)
            length = diag * (0.3 + age * 0.8)
            cr, cg, cb = _hex_to_rgb(colors[beam['ci'] % len(colors)])
            alpha = int(fade * 220 * beam['power'])
            bw = max(1, int(6 * fade * (1 + bass * 2)))
            ex = beam['x'] + _m.cos(beam['angle']) * length
            ey = beam['y'] + _m.sin(beam['angle']) * length
            painter.setPen(QPen(QColor(cr, cg, cb, max(0, min(255, alpha))), bw))
            painter.drawLine(QPointF(beam['x'], beam['y']), QPointF(ex, ey))

        self._beams = alive[-400:]


class FixtureBeatBoxEffect(BaseVisualEffect):
    """Colour boxes appear at fixture positions, scaling and rotating to the beat."""
    name = "Fixture Aware Beat Box"
    description = "Coloured boxes at fixture positions that scale and rotate with the beat."

    def __init__(self):
        super().__init__()
        self._prev_count = 0
        self._phase = 0.0

    def render(self, painter, width, height, t, params):
        import math as _m
        from PyQt6.QtGui import QBrush, QColor
        from PyQt6.QtCore import Qt, QRectF
        bd = MicBeatDetector.get()
        count = getattr(bd, 'beat_count', 0)
        intensity = getattr(bd, 'beat_intensity', 0.0)
        bass = getattr(bd, 'bass_energy', 0.0)
        mid = getattr(bd, 'mid_energy', 0.0)
        treble = getattr(bd, 'treble_energy', 0.0)
        energy = getattr(bd, 'energy', 0.0)
        positions = getattr(params, 'fixture_positions', [])
        if not positions:
            positions = [{'x': 0.2 + 0.2 * i, 'y': 0.3 + 0.2 * j, 'w': 0.08, 'h': 0.05}
                         for i in range(4) for j in range(3)]
        colors = params.colors or ['#ff0000', '#00ff00', '#0000ff']
        spd = params.speed

        new_beat = count != self._prev_count
        if new_beat:
            self._phase += 0.25
        self._prev_count = count

        painter.setPen(Qt.PenStyle.NoPen)

        for i, fix in enumerate(positions):
            fx = fix.get('x', 0.5) * width
            fy = fix.get('y', 0.5) * height

            base_sz = max(width, height) * 0.04
            sz = base_sz * (1.0 + bass * 3.0 + intensity * 2.0)

            ci = int((i + self._phase * 4) % len(colors))
            cr, cg, cb = _hex_to_rgb(colors[ci])

            rotation = _m.sin(t * spd * 2 + i) * 30 + mid * 45

            alpha = int(min(255, 120 + energy * 135))
            painter.save()
            painter.translate(fx, fy)
            painter.rotate(rotation)
            painter.setBrush(QBrush(QColor(cr, cg, cb, alpha)))
            half = sz / 2
            painter.drawRect(QRectF(-half, -half, sz, sz))

            # Inner highlight
            if intensity > 0.3:
                inner = sz * 0.4
                ih = inner / 2
                painter.setBrush(QBrush(QColor(255, 255, 255, int(min(255, intensity * 180)))))
                painter.drawRect(QRectF(-ih, -ih, inner, inner))

            painter.restore()


class FixtureBeatConnectEffect(BaseVisualEffect):
    """Lines connect fixtures in beat-reactive patterns, pulsing with music."""
    name = "Fixture Aware Beat Connect"
    description = "Dynamic lines connect fixtures, pulsing colours and thickness with the beat."

    def __init__(self):
        super().__init__()
        self._prev_count = 0
        self._pattern = 0  # cycles through connection patterns

    def render(self, painter, width, height, t, params):
        import math as _m
        from PyQt6.QtGui import QBrush, QPen, QColor
        from PyQt6.QtCore import Qt, QPointF
        bd = MicBeatDetector.get()
        count = getattr(bd, 'beat_count', 0)
        intensity = getattr(bd, 'beat_intensity', 0.0)
        bass = getattr(bd, 'bass_energy', 0.0)
        energy = getattr(bd, 'energy', 0.0)
        positions = getattr(params, 'fixture_positions', [])
        if not positions:
            positions = [{'x': 0.15 + 0.175 * i, 'y': 0.3 + 0.2 * j, 'w': 0.08, 'h': 0.05}
                         for i in range(5) for j in range(3)]
        colors = params.colors or ['#ff0000', '#00ff00', '#0000ff']
        spd = params.speed
        n = len(positions)
        if n < 2:
            return

        new_beat = count != self._prev_count
        if new_beat:
            self._pattern = (self._pattern + 1) % 4
        self._prev_count = count

        pts = [(fix.get('x', 0.5) * width, fix.get('y', 0.5) * height) for fix in positions]

        # Draw fixture dots
        painter.setPen(Qt.PenStyle.NoPen)
        dot_r = max(width, height) * 0.01 * (1 + bass * 2)
        for i, (px, py) in enumerate(pts):
            cr, cg, cb = _hex_to_rgb(colors[i % len(colors)])
            painter.setBrush(QBrush(QColor(cr, cg, cb, 220)))
            painter.drawEllipse(QPointF(px, py), dot_r, dot_r)

        # Connection patterns
        line_w = max(1, int(2 + bass * 6 + intensity * 4))
        phase = t * spd

        if self._pattern == 0:
            # Sequential chain
            for i in range(n - 1):
                prog = (_m.sin(phase + i * 0.5) + 1) / 2
                cr, cg, cb = _get_palette_color(colors, prog)
                alpha = int(min(255, 100 + energy * 155))
                painter.setPen(QPen(QColor(cr, cg, cb, alpha), line_w))
                painter.drawLine(QPointF(*pts[i]), QPointF(*pts[i + 1]))
        elif self._pattern == 1:
            # Star — all connect to centre
            cx = sum(p[0] for p in pts) / n
            cy = sum(p[1] for p in pts) / n
            for i, (px, py) in enumerate(pts):
                prog = (_m.sin(phase + i * 0.618) + 1) / 2
                cr, cg, cb = _get_palette_color(colors, prog)
                alpha = int(min(255, 100 + energy * 155))
                painter.setPen(QPen(QColor(cr, cg, cb, alpha), line_w))
                painter.drawLine(QPointF(px, py), QPointF(cx, cy))
        elif self._pattern == 2:
            # Every other
            for i in range(0, n - 1, 2):
                j = (i + 2) % n
                prog = (_m.sin(phase + i * 0.3) + 1) / 2
                cr, cg, cb = _get_palette_color(colors, prog)
                alpha = int(min(255, 100 + energy * 155))
                painter.setPen(QPen(QColor(cr, cg, cb, alpha), line_w))
                painter.drawLine(QPointF(*pts[i]), QPointF(*pts[j]))
        else:
            # Full mesh — every fixture to every other
            for i in range(n):
                for j in range(i + 1, n):
                    prog = (_m.sin(phase + (i + j) * 0.4) + 1) / 2
                    cr, cg, cb = _get_palette_color(colors, prog)
                    alpha = int(min(255, 60 + energy * 120))
                    painter.setPen(QPen(QColor(cr, cg, cb, alpha), max(1, line_w // 2)))
                    painter.drawLine(QPointF(*pts[i]), QPointF(*pts[j]))


class FixtureBeatWaveEffect(BaseVisualEffect):
    """Colour waves sweep across the screen through fixture positions."""
    name = "Fixture Aware Beat Wave"
    description = "Colour waves sweep through fixture positions with beat-synced colour changes."

    def __init__(self):
        super().__init__()
        self._prev_count = 0
        self._hue_offset = 0.0

    def render(self, painter, width, height, t, params):
        import math as _m
        from PyQt6.QtGui import QBrush, QColor
        from PyQt6.QtCore import Qt, QPointF
        bd = MicBeatDetector.get()
        count = getattr(bd, 'beat_count', 0)
        intensity = getattr(bd, 'beat_intensity', 0.0)
        bass = getattr(bd, 'bass_energy', 0.0)
        energy = getattr(bd, 'energy', 0.0)
        positions = getattr(params, 'fixture_positions', [])
        if not positions:
            positions = [{'x': 0.1 + 0.1 * i, 'y': 0.3 + 0.2 * j, 'w': 0.08, 'h': 0.05}
                         for i in range(8) for j in range(3)]
        colors = params.colors or ['#ff0000', '#00ff00', '#0000ff']
        spd = params.speed

        new_beat = count != self._prev_count
        if new_beat:
            self._hue_offset += 0.15
        self._prev_count = count

        painter.setPen(Qt.PenStyle.NoPen)

        wave_phase = t * spd * 3

        for i, fix in enumerate(positions):
            fx = fix.get('x', 0.5) * width
            fy = fix.get('y', 0.5) * height

            # Wave position based on x coordinate
            wave_val = (_m.sin(wave_phase + fix.get('x', 0.5) * _m.pi * 4) + 1) / 2
            # Vertical wave
            v_wave = (_m.sin(wave_phase * 0.7 + fix.get('y', 0.5) * _m.pi * 3) + 1) / 2

            combined = (wave_val + v_wave) / 2
            cr, cg, cb = _get_palette_color(colors, (combined + self._hue_offset) % 1.0)

            # Size pulses with bass
            base_sz = max(width, height) * 0.025
            sz = base_sz * (1.0 + combined * 2.0 + bass * 3.0)

            alpha = int(min(255, 100 + combined * 100 + energy * 55))
            painter.setBrush(QBrush(QColor(cr, cg, cb, alpha)))
            painter.drawEllipse(QPointF(fx, fy), sz, sz)

            # Glow halo
            halo_a = int(min(255, combined * 80 + intensity * 60))
            if halo_a > 10:
                painter.setBrush(QBrush(QColor(cr, cg, cb, halo_a)))
                painter.drawEllipse(QPointF(fx, fy), sz * 2, sz * 2)


class FixtureBeatFireEffect(BaseVisualEffect):
    """Flames rise from each fixture position, intensified by the beat."""
    name = "Fixture Aware Beat Fire"
    description = "Flames and sparks rise from each fixture position, intensified by beat and bass."

    def __init__(self):
        super().__init__()
        self._prev_count = 0
        self._sparks: list[dict] = []

    def render(self, painter, width, height, t, params):
        import math as _m
        from PyQt6.QtGui import QBrush, QColor
        from PyQt6.QtCore import Qt, QPointF
        bd = MicBeatDetector.get()
        count = getattr(bd, 'beat_count', 0)
        intensity = getattr(bd, 'beat_intensity', 0.0)
        bass = getattr(bd, 'bass_energy', 0.0)
        energy = getattr(bd, 'energy', 0.0)
        positions = getattr(params, 'fixture_positions', [])
        if not positions:
            positions = [{'x': 0.15 + 0.175 * i, 'y': 0.7, 'w': 0.08, 'h': 0.05}
                         for i in range(5)]
        spd = params.speed

        new_beat = count != self._prev_count
        self._prev_count = count
        dt = 1 / 30.0

        fire_colors = ['#ff4400', '#ff8800', '#ffcc00', '#ffff44', '#ffffff']

        # Spawn sparks from each fixture
        spawn_rate = int(2 + bass * 10 + (8 if new_beat else 0))
        for fix in positions:
            fx = fix.get('x', 0.5) * width
            fy = fix.get('y', 0.5) * height
            for _ in range(spawn_rate):
                self._sparks.append({
                    'x': fx + (hash((t, _)) % 20 - 10),
                    'y': fy,
                    'vx': (_m.sin(t * 17 + _ * 3) * 30) * spd,
                    'vy': (-40 - bass * 120 - (80 if new_beat else 0)) * spd,
                    'birth': t,
                    'life': 0.5 + energy * 1.0,
                    'sz': 3 + bass * 8,
                })

        painter.setPen(Qt.PenStyle.NoPen)
        alive = []
        for sp in self._sparks:
            age = t - sp['birth']
            if age > sp['life']:
                continue
            sp['x'] += sp['vx'] * dt
            sp['y'] += sp['vy'] * dt
            sp['vy'] += 20 * dt  # slight gravity
            sp['vx'] *= 0.98

            fade = 1.0 - age / sp['life']
            ci = min(len(fire_colors) - 1, int((1 - fade) * len(fire_colors)))
            cr, cg, cb = _hex_to_rgb(fire_colors[ci])
            alpha = int(min(255, fade * 255))
            sz = sp['sz'] * fade
            painter.setBrush(QBrush(QColor(cr, cg, cb, max(0, alpha))))
            painter.drawEllipse(QPointF(sp['x'], sp['y']), sz, sz)
            alive.append(sp)

        self._sparks = alive[-3000:]


class FixtureBeatSpotlightEffect(BaseVisualEffect):
    """Each fixture gets a spotlight cone that changes colour/size on beats."""
    name = "Fixture Aware Beat Spotlight"
    description = "Spotlight cones at fixture positions that shift colour and width on every beat."

    def __init__(self):
        super().__init__()
        self._prev_count = 0
        self._color_idx = 0
        self._beat_flash = 0.0  # decays from 1.0 on each beat

    def render(self, painter, width, height, t, params):
        import math as _m
        from PyQt6.QtGui import QLinearGradient, QPolygonF, QBrush, QColor, QPen
        from PyQt6.QtCore import Qt, QPointF

        bd = MicBeatDetector.get()
        count = getattr(bd, 'beat_count', 0)
        intensity = getattr(bd, 'beat_intensity', 0.0)
        bass = getattr(bd, 'bass_energy', 0.0)
        energy = getattr(bd, 'energy', 0.0)
        positions = getattr(params, 'fixture_positions', [])
        if not positions:
            positions = [{'x': 0.1 + 0.2 * i, 'y': 0.08, 'w': 0.08, 'h': 0.05}
                         for i in range(5)]
        colors = params.colors or ['#ff0000', '#00ff00', '#0000ff', '#ff00ff', '#00ffff']
        spd = params.speed

        new_beat = count != self._prev_count
        if new_beat:
            self._color_idx += 1
            self._beat_flash = 1.0
        self._prev_count = count

        # Decay the flash
        self._beat_flash = max(0.0, self._beat_flash - 0.03 * spd)
        flash = self._beat_flash

        painter.setPen(Qt.PenStyle.NoPen)

        for i, fix in enumerate(positions):
            fx = fix.get('x', 0.5) * width
            fy = fix.get('y', 0.5) * height

            ci = (i + self._color_idx) % len(colors)
            cr, cg, cb = _hex_to_rgb(colors[ci])

            # Cone geometry — generously sized, grows on bass/beat
            cone_length = height * (0.65 + bass * 0.5 + flash * 0.3)
            sway = _m.sin(t * spd * 0.7 + i * 1.3) * 0.04 * width
            cone_half_w = width * (0.06 + energy * 0.08 + flash * 0.05
                                    + _m.sin(t * spd * 1.1 + i * 2.0) * 0.015)

            tip_x = fx + sway
            base_y = fy + cone_length

            # Build cone polygon
            polygon = QPolygonF([
                QPointF(tip_x, fy),
                QPointF(tip_x - cone_half_w, base_y),
                QPointF(tip_x + cone_half_w, base_y),
            ])

            # Gradient from bright at source to transparent at base
            grad = QLinearGradient(QPointF(tip_x, fy), QPointF(tip_x, base_y))
            top_alpha = int(min(255, 180 + flash * 75 + intensity * 50))
            bot_alpha = int(min(120, 25 + flash * 40 + energy * 30))
            grad.setColorAt(0.0, QColor(cr, cg, cb, top_alpha))
            grad.setColorAt(0.4, QColor(cr, cg, cb, int(top_alpha * 0.55)))
            grad.setColorAt(1.0, QColor(cr, cg, cb, bot_alpha))

            painter.setBrush(QBrush(grad))
            painter.drawPolygon(polygon)

            # Inner bright core (narrower, brighter)
            core_hw = cone_half_w * 0.35
            core_poly = QPolygonF([
                QPointF(tip_x, fy),
                QPointF(tip_x - core_hw, base_y),
                QPointF(tip_x + core_hw, base_y),
            ])
            core_alpha = int(min(255, 80 + flash * 120 + intensity * 60))
            grad2 = QLinearGradient(QPointF(tip_x, fy), QPointF(tip_x, base_y))
            grad2.setColorAt(0.0, QColor(255, 255, 255, core_alpha))
            grad2.setColorAt(0.3, QColor(cr, cg, cb, int(core_alpha * 0.5)))
            grad2.setColorAt(1.0, QColor(cr, cg, cb, 0))
            painter.setBrush(QBrush(grad2))
            painter.drawPolygon(core_poly)

            # Bright source dot / lens flare
            dot_r = 6 + flash * 8
            dot_alpha = int(min(255, 200 + flash * 55))
            painter.setBrush(QBrush(QColor(255, 255, 255, dot_alpha)))
            painter.drawEllipse(QPointF(tip_x, fy), dot_r, dot_r)

            # Halo ring on beat
            if flash > 0.1:
                halo_r = dot_r + flash * 20
                halo_pen = QPen(QColor(cr, cg, cb, int(flash * 160)))
                halo_pen.setWidthF(2.0)
                painter.setPen(halo_pen)
                painter.setBrush(Qt.BrushStyle.NoBrush)
                painter.drawEllipse(QPointF(tip_x, fy), halo_r, halo_r)
                painter.setPen(Qt.PenStyle.NoPen)


class FixtureBeatChaseEffect(BaseVisualEffect):
    """A chase pattern runs across fixtures in order, with beat-synced colour shifts."""
    name = "Fixture Aware Beat Chase"
    description = "Chase highlight runs through fixtures in sequence, advancing on each beat."

    def __init__(self):
        super().__init__()
        self._prev_count = 0
        self._active_idx = 0
        self._trail: list[tuple[int, float]] = []  # (fixture index, birth time)

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QBrush, QColor
        from PyQt6.QtCore import Qt, QPointF
        bd = MicBeatDetector.get()
        count = getattr(bd, 'beat_count', 0)
        intensity = getattr(bd, 'beat_intensity', 0.0)
        bass = getattr(bd, 'bass_energy', 0.0)
        energy = getattr(bd, 'energy', 0.0)
        positions = getattr(params, 'fixture_positions', [])
        if not positions:
            positions = [{'x': 0.1 + 0.1 * i, 'y': 0.5, 'w': 0.08, 'h': 0.05}
                         for i in range(8)]
        colors = params.colors or ['#ff0000', '#00ff00', '#0000ff']
        spd = params.speed
        n = len(positions)
        if n == 0:
            return

        new_beat = count != self._prev_count
        if new_beat:
            self._active_idx = (self._active_idx + 1) % n
            self._trail.append((self._active_idx, t))
        self._prev_count = count

        painter.setPen(Qt.PenStyle.NoPen)

        # Draw dim fixture dots
        dim_r = max(width, height) * 0.015
        for i, fix in enumerate(positions):
            fx = fix.get('x', 0.5) * width
            fy = fix.get('y', 0.5) * height
            cr, cg, cb = _hex_to_rgb(colors[i % len(colors)])
            painter.setBrush(QBrush(QColor(cr, cg, cb, 40)))
            painter.drawEllipse(QPointF(fx, fy), dim_r, dim_r)

        # Draw trail + active
        alive_trail = []
        for idx, birth in self._trail:
            age = (t - birth) * spd
            if age > 1.5:
                continue
            alive_trail.append((idx, birth))
            fade = max(0.0, 1.0 - age / 1.5)
            fix = positions[idx % n]
            fx = fix.get('x', 0.5) * width
            fy = fix.get('y', 0.5) * height
            ci = idx % len(colors)
            cr, cg, cb = _hex_to_rgb(colors[ci])
            r = dim_r * (1.5 + fade * 3 + bass * 2)
            alpha = int(min(255, fade * 255))
            painter.setBrush(QBrush(QColor(cr, cg, cb, alpha)))
            painter.drawEllipse(QPointF(fx, fy), r, r)
            # White core
            if fade > 0.5:
                painter.setBrush(QBrush(QColor(255, 255, 255, int(fade * 200))))
                painter.drawEllipse(QPointF(fx, fy), r * 0.3, r * 0.3)

        self._trail = alive_trail


class FixtureBeatFlashEffect(BaseVisualEffect):
    """Shapes matching the lighting preview that flash with the beat."""
    name = "Fixture Aware Beat Flash"
    description = "Accurate fixture shapes (circles for spots, pixel grids for bars) that flash random colours with the beat."

    # ---- sizing constants matching gui.py preview ----
    # DraggableFixtureItem is 40 px on the stage.  Both stage and render
    # are now locked to 16:9, so the proportional diameter is 40 / render_w.
    # Use the render frame width (1280) as reference.
    SPOT_DIAMETER_FRAC = 40 / 1280

    def __init__(self):
        super().__init__()
        self._prev_count = 0
        self._beat_t: float = 0.0
        # Flat list of drawable cells built from fixture_positions
        self._cells: list[dict] = []
        self._cell_colors: list[int] = []   # palette index per cell
        self._cell_flash: list[float] = []  # birth time per cell
        self._cell_on: list[bool] = []      # random on/off per beat
        self._last_positions_hash: int = 0
        self._beat_pattern: int = 0          # cycles through variety modes

    # -- helpers --
    @staticmethod
    def _build_cells(positions, width, height, spot_d):
        """Expand fixture_positions into individual drawable cells."""
        cells = []
        for fi, fix in enumerate(positions):
            cx = fix.get('x', 0.5) * width
            cy = fix.get('y', 0.5) * height
            fw = fix.get('w', 0.1) * width
            fh = fix.get('h', 0.05) * height
            is_pixel = fix.get('is_pixel', False)
            rows = max(1, fix.get('pixel_rows', 1))
            cols = max(1, fix.get('pixel_cols', 1))
            rotation = fix.get('rotation', 0)

            if is_pixel or (rows * cols) > 1:
                # Apply rotation swap
                if rotation in (90, 270):
                    rows, cols = cols, rows
                    fw, fh = fh, fw
                gap = max(1, min(fw, fh) * 0.04)
                pw = max(2, (fw - gap * max(0, cols - 1)) / max(1, cols))
                ph = max(2, (fh - gap * max(0, rows - 1)) / max(1, rows))
                # Centre the grid within the fixture footprint
                total_w = cols * pw + max(0, cols - 1) * gap
                total_h = rows * ph + max(0, rows - 1) * gap
                sx = cx - total_w / 2
                sy = cy - total_h / 2
                for r in range(rows):
                    for c in range(cols):
                        px = sx + c * (pw + gap)
                        py = sy + r * (ph + gap)
                        cells.append({
                            'x': px + pw / 2, 'y': py + ph / 2,
                            'w': pw, 'h': ph,
                            'shape': 'rect', 'fi': fi,
                            'pi': r * cols + c,
                        })
            else:
                # Spot / mover / par — circle
                d = max(spot_d, min(fw, fh))
                cells.append({
                    'x': cx, 'y': cy,
                    'w': d, 'h': d,
                    'shape': 'circle', 'fi': fi, 'pi': 0,
                })
        return cells

    def render(self, painter, width, height, t, params):
        import math as _m
        import random as _rnd
        from PyQt6.QtGui import QBrush, QPen, QColor, QRadialGradient
        from PyQt6.QtCore import Qt, QPointF, QRectF

        bd = MicBeatDetector.get()
        count = getattr(bd, 'beat_count', 0)
        energy = getattr(bd, 'energy', 0.0)
        bass = getattr(bd, 'bass_energy', 0.0)
        mid = getattr(bd, 'mid_energy', 0.0)
        treble = getattr(bd, 'treble_energy', 0.0)
        intensity = getattr(bd, 'beat_intensity', 0.0)
        is_beat = getattr(bd, 'is_beat', False)
        positions = getattr(params, 'fixture_positions', [])

        if not positions:
            # Fallback demo layout matching a typical club rig
            positions = []
            # Top row: 4 spots (circles)
            for i in range(4):
                positions.append({'x': 0.2 + 0.2 * i, 'y': 0.22, 'w': 0.05, 'h': 0.05,
                                  'is_pixel': False, 'pixel_rows': 1, 'pixel_cols': 1})
            # 2 movers
            positions.append({'x': 0.27, 'y': 0.22, 'w': 0.05, 'h': 0.05,
                              'is_pixel': False, 'pixel_rows': 1, 'pixel_cols': 1})
            positions.append({'x': 0.74, 'y': 0.22, 'w': 0.05, 'h': 0.05,
                              'is_pixel': False, 'pixel_rows': 1, 'pixel_cols': 1})
            # LED bars (2x8)
            for i in range(2):
                positions.append({'x': 0.28 + 0.45 * i, 'y': 0.05, 'w': 0.24, 'h': 0.024,
                                  'is_pixel': True, 'pixel_rows': 2, 'pixel_cols': 8})
            for i in range(2):
                positions.append({'x': 0.28 + 0.45 * i, 'y': 0.39, 'w': 0.24, 'h': 0.024,
                                  'is_pixel': True, 'pixel_rows': 2, 'pixel_cols': 8})
            # U2 Strobes (12x4) left + right
            for i in range(3):
                positions.append({'x': 0.05, 'y': 0.09 + 0.17 * i, 'w': 0.04, 'h': 0.12,
                                  'is_pixel': True, 'pixel_rows': 12, 'pixel_cols': 4})
            for i in range(3):
                positions.append({'x': 0.96, 'y': 0.09 + 0.17 * i, 'w': 0.04, 'h': 0.12,
                                  'is_pixel': True, 'pixel_rows': 12, 'pixel_cols': 4})
            # Strobe flashers (8x1) beside the U2s
            for i in range(3):
                positions.append({'x': 0.08, 'y': 0.10 + 0.16 * i, 'w': 0.007, 'h': 0.116,
                                  'is_pixel': True, 'pixel_rows': 8, 'pixel_cols': 1})
            for i in range(3):
                positions.append({'x': 0.92, 'y': 0.10 + 0.16 * i, 'w': 0.007, 'h': 0.116,
                                  'is_pixel': True, 'pixel_rows': 8, 'pixel_cols': 1})

        colors = params.colors or ['#ff0000', '#00ff00', '#0000ff', '#ff00ff', '#ffff00', '#00ffff', '#ff8800', '#8800ff']
        spd = params.speed

        # Rebuild cells when fixture list changes
        pos_hash = hash(tuple(
            (fix.get('x'), fix.get('y'), fix.get('w'), fix.get('h'),
             fix.get('is_pixel'), fix.get('pixel_rows', 1), fix.get('pixel_cols', 1))
            for fix in positions
        ))
        spot_d = self.SPOT_DIAMETER_FRAC * max(width, height)
        if pos_hash != self._last_positions_hash or not self._cells:
            self._cells = self._build_cells(positions, width, height, spot_d)
            self._last_positions_hash = pos_hash
            self._cell_colors = [i % len(colors) for i in range(len(self._cells))]
            self._cell_flash = [0.0] * len(self._cells)
            self._cell_on = [True] * len(self._cells)

        nc = len(self._cells)
        new_beat = count != self._prev_count
        self._prev_count = count

        if new_beat and nc > 0:
            self._beat_t = t
            self._beat_pattern = (self._beat_pattern + 1) % 6
            pat = self._beat_pattern

            for ci_idx in range(nc):
                cell = self._cells[ci_idx]
                fi = cell['fi']

                # --- Variety patterns ---
                if pat == 0:
                    # All flash, random colour each cell
                    self._cell_colors[ci_idx] = _rnd.randint(0, len(colors) - 1)
                    self._cell_on[ci_idx] = True
                elif pat == 1:
                    # Alternating on/off (checkerboard)
                    self._cell_on[ci_idx] = (fi + cell.get('pi', 0)) % 2 == count % 2
                    self._cell_colors[ci_idx] = _rnd.randint(0, len(colors) - 1)
                elif pat == 2:
                    # Random 60% on
                    self._cell_on[ci_idx] = _rnd.random() < 0.6
                    self._cell_colors[ci_idx] = _rnd.randint(0, len(colors) - 1)
                elif pat == 3:
                    # Chase sweep — only cells near a moving front light up
                    phase = (count * 0.15 + fi * 0.1 + cell.get('pi', 0) * 0.05) % 1.0
                    self._cell_on[ci_idx] = phase < 0.4
                    self._cell_colors[ci_idx] = int(phase * len(colors)) % len(colors)
                elif pat == 4:
                    # All same random colour (unison flash)
                    if ci_idx == 0:
                        self._unison_ci = _rnd.randint(0, len(colors) - 1)
                    self._cell_colors[ci_idx] = getattr(self, '_unison_ci', 0)
                    self._cell_on[ci_idx] = True
                else:
                    # Strobing random bursts — random 40% on, each picks own colour
                    self._cell_on[ci_idx] = _rnd.random() < 0.4
                    self._cell_colors[ci_idx] = _rnd.randint(0, len(colors) - 1)

                # Staggered flash timing
                self._cell_flash[ci_idx] = t + _rnd.uniform(0.0, 0.05 / max(0.1, spd))

        # -- draw --
        painter.setRenderHint(painter.RenderHint.Antialiasing, True)

        for ci_idx in range(nc):
            cell = self._cells[ci_idx]
            if not self._cell_on[ci_idx]:
                # Draw dim outline so fixture position is still visible
                painter.setPen(QPen(QColor(60, 60, 70, 80), 1))
                painter.setBrush(QBrush(QColor(20, 20, 25, 60)))
                cx, cy, cw, ch = cell['x'], cell['y'], cell['w'], cell['h']
                if cell['shape'] == 'rect':
                    painter.drawRect(QRectF(cx - cw / 2, cy - ch / 2, cw, ch))
                else:
                    painter.drawEllipse(QPointF(cx, cy), cw / 2, cw / 2)
                continue

            age = (t - self._cell_flash[ci_idx]) * spd
            flash = max(0.0, 1.0 - age * 3.5)  # fast decay ~0.28s

            # Pulse: cells also gently throb with energy between beats
            pulse = 0.15 * _m.sin(t * spd * 4 + ci_idx * 0.7) * energy
            brightness = max(0.0, min(1.0, flash + pulse))

            cx, cy = cell['x'], cell['y']
            cw, ch = cell['w'], cell['h']

            # Beat-pop scale
            pop = 1.0 + flash * 0.35 + bass * 0.15
            dw, dh = cw * pop, ch * pop

            ci = self._cell_colors[ci_idx] % len(colors)
            cr, cg, cb = _hex_to_rgb(colors[ci])

            alpha = int(min(255, 35 + brightness * 220))
            painter.setPen(Qt.PenStyle.NoPen)

            if cell['shape'] == 'rect':
                # Pixel cell — filled rectangle with optional glow
                painter.setBrush(QBrush(QColor(cr, cg, cb, alpha)))
                painter.drawRect(QRectF(cx - dw / 2, cy - dh / 2, dw, dh))
                # Hot white centre on strong flash
                if flash > 0.5:
                    wa = int(min(255, (flash - 0.5) * 2 * 255))
                    painter.setBrush(QBrush(QColor(255, 255, 255, wa)))
                    iw, ih = dw * 0.5, dh * 0.5
                    painter.drawRect(QRectF(cx - iw / 2, cy - ih / 2, iw, ih))
            else:
                # Spot / mover — circle with radial glow
                r = max(dw, dh) / 2
                # Outer glow halo
                if flash > 0.1:
                    glow_r = r * (1.4 + flash * 0.8)
                    grad = QRadialGradient(QPointF(cx, cy), glow_r)
                    gc = QColor(cr, cg, cb, int(flash * 120))
                    grad.setColorAt(0.0, gc)
                    grad.setColorAt(0.6, QColor(cr, cg, cb, int(flash * 40)))
                    grad.setColorAt(1.0, QColor(cr, cg, cb, 0))
                    painter.setBrush(QBrush(grad))
                    painter.drawEllipse(QPointF(cx, cy), glow_r, glow_r)
                # Solid core circle
                painter.setBrush(QBrush(QColor(cr, cg, cb, alpha)))
                painter.drawEllipse(QPointF(cx, cy), r, r)
                # White hot centre
                if flash > 0.4:
                    wa = int(min(255, (flash - 0.4) * 2.5 * 255))
                    painter.setBrush(QBrush(QColor(255, 255, 255, wa)))
                    painter.drawEllipse(QPointF(cx, cy), r * 0.3, r * 0.3)


# ---------------------------------------------------------------------------
#  Fixture Calibration Test Pattern
# ---------------------------------------------------------------------------

class FixtureCalibrationEffect(BaseVisualEffect):
    """Draws bright crosshairs and outlines at each fixture position for
    overlay alignment calibration. No animation — just a static pattern
    that should line up exactly with the stage layout fixtures."""
    name = "Fixture Aware Calibration"
    description = "Static crosshairs & outlines at fixture positions for overlay alignment testing."

    SPOT_DIAMETER_FRAC = 40 / 1280  # must match DraggableFixtureItem proportional size

    def render(self, painter, width, height, t, params):
        from PyQt6.QtGui import QBrush, QPen, QColor, QFont
        from PyQt6.QtCore import Qt, QPointF, QRectF

        painter.setRenderHint(painter.RenderHint.Antialiasing, True)
        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))

        positions = getattr(params, 'fixture_positions', [])
        if not positions:
            # Fallback message
            painter.setPen(QPen(QColor(255, 80, 80)))
            painter.setFont(QFont("Segoe UI", 14))
            painter.drawText(QRectF(0, 0, width, height),
                             Qt.AlignmentFlag.AlignCenter,
                             "No fixture positions — open a project with patched fixtures")
            return

        spot_d = self.SPOT_DIAMETER_FRAC * max(width, height)

        # ---- Grid overlay for reference ----
        grid_pen = QPen(QColor(40, 40, 50), 1, Qt.PenStyle.DotLine)
        painter.setPen(grid_pen)
        for i in range(1, 4):
            gx = width * i / 4
            painter.drawLine(QPointF(gx, 0), QPointF(gx, height))
            gy = height * i / 4
            painter.drawLine(QPointF(0, gy), QPointF(width, gy))

        # ---- Border ----
        painter.setPen(QPen(QColor(255, 255, 0), 2))
        painter.setBrush(Qt.BrushStyle.NoBrush)
        painter.drawRect(QRectF(1, 1, width - 2, height - 2))

        # ---- Corner markers (for alignment check) ----
        cm = 30
        corner_pen = QPen(QColor(255, 255, 0), 2)
        painter.setPen(corner_pen)
        for (cx, cy) in [(0, 0), (width, 0), (0, height), (width, height)]:
            painter.drawLine(QPointF(cx, cy), QPointF(cx + (cm if cx == 0 else -cm), cy))
            painter.drawLine(QPointF(cx, cy), QPointF(cx, cy + (cm if cy == 0 else -cm)))

        # ---- Per-fixture markers ----
        label_font = QFont("Segoe UI", 8)
        painter.setFont(label_font)

        for fi, fix in enumerate(positions):
            fx = fix.get('x', 0.5) * width
            fy = fix.get('y', 0.5) * height
            fw = fix.get('w', 0.1) * width
            fh = fix.get('h', 0.05) * height
            is_pixel = fix.get('is_pixel', False)
            rows = max(1, fix.get('pixel_rows', 1))
            cols = max(1, fix.get('pixel_cols', 1))
            rotation = fix.get('rotation', 0)
            label = fix.get('label', f'F{fi}')

            # ---- Crosshair at centre ----
            arm = 20
            xh_pen = QPen(QColor(255, 50, 50), 1)
            painter.setPen(xh_pen)
            painter.drawLine(QPointF(fx - arm, fy), QPointF(fx + arm, fy))
            painter.drawLine(QPointF(fx, fy - arm), QPointF(fx, fy + arm))
            # Small centre dot
            painter.setBrush(QBrush(QColor(255, 50, 50)))
            painter.drawEllipse(QPointF(fx, fy), 3, 3)

            if is_pixel or (rows * cols) > 1:
                # Apply rotation swap (same as beat flash)
                if rotation in (90, 270):
                    rows, cols = cols, rows
                    fw, fh = fh, fw

                # ---- Bounding box outline (green) ----
                painter.setPen(QPen(QColor(0, 255, 0), 2))
                painter.setBrush(Qt.BrushStyle.NoBrush)
                painter.drawRect(QRectF(fx - fw / 2, fy - fh / 2, fw, fh))

                # ---- Individual pixel cells ----
                gap = max(1, min(fw, fh) * 0.04)
                pw = max(2, (fw - gap * max(0, cols - 1)) / max(1, cols))
                ph = max(2, (fh - gap * max(0, rows - 1)) / max(1, rows))
                total_w = cols * pw + max(0, cols - 1) * gap
                total_h = rows * ph + max(0, rows - 1) * gap
                sx = fx - total_w / 2
                sy = fy - total_h / 2

                cell_pen = QPen(QColor(0, 200, 255), 1)
                cell_brush = QBrush(QColor(0, 200, 255, 60))
                painter.setPen(cell_pen)
                painter.setBrush(cell_brush)
                for r in range(rows):
                    for c in range(cols):
                        px = sx + c * (pw + gap)
                        py = sy + r * (ph + gap)
                        painter.drawRect(QRectF(px, py, pw, ph))
            else:
                # ---- Circle outline for spot/mover (cyan) ----
                d = max(spot_d, min(fw, fh))
                painter.setPen(QPen(QColor(0, 255, 255), 2))
                painter.setBrush(QBrush(QColor(0, 255, 255, 40)))
                painter.drawEllipse(QPointF(fx, fy), d / 2, d / 2)

            # ---- Label ----
            painter.setPen(QPen(QColor(255, 255, 255, 200)))
            painter.drawText(QPointF(fx + 10, fy - 10), label[:20])

        # ---- Render size label ----
        painter.setPen(QPen(QColor(255, 255, 100)))
        painter.setFont(QFont("Segoe UI", 10))
        painter.drawText(QPointF(10, height - 10),
                         f"Render: {width}×{height}  Fixtures: {len(positions)}")


# ---------------------------------------------------------------------------
#  Fixture Strobe Scan — a moving bright bar sweeps across fixtures
# ---------------------------------------------------------------------------

class FixtureStrobeScanEffect(BaseVisualEffect):
    """A bright scan line sweeps across the stage, lighting up fixtures it passes over."""
    name = "Fixture Aware Strobe Scan"
    description = "A bright scan bar sweeps across fixtures, triggering them in sequence."

    SPOT_FRAC = 40 / 1280

    def __init__(self):
        super().__init__()
        self._prev_count = 0

    def render(self, painter, width, height, t, params):
        import math as _m
        from PyQt6.QtGui import QBrush, QPen, QColor, QLinearGradient, QRadialGradient
        from PyQt6.QtCore import Qt, QPointF, QRectF

        painter.setRenderHint(painter.RenderHint.Antialiasing, True)
        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))

        bd = MicBeatDetector.get()
        count = getattr(bd, 'beat_count', 0)
        bass = getattr(bd, 'bass_energy', 0.0)
        energy = getattr(bd, 'energy', 0.0)
        positions = getattr(params, 'fixture_positions', [])
        if not positions:
            return
        colors = params.colors or ['#00ffff', '#ff00ff', '#ffff00', '#ff4400']
        spd = params.speed

        # Scan bar position — continuous sweep, speed-adjustable
        scan_x = (t * spd * 0.3) % 1.0  # 0→1 normalised
        bar_w = 0.08  # width of glow zone (fraction of stage)

        # Draw scan bar glow
        bar_px = scan_x * width
        glow_w = bar_w * width
        grad = QLinearGradient(bar_px - glow_w, 0, bar_px + glow_w, 0)
        bc = QColor(colors[count % len(colors)])
        grad.setColorAt(0.0, QColor(bc.red(), bc.green(), bc.blue(), 0))
        grad.setColorAt(0.5, QColor(bc.red(), bc.green(), bc.blue(), 80))
        grad.setColorAt(1.0, QColor(bc.red(), bc.green(), bc.blue(), 0))
        painter.fillRect(QRectF(bar_px - glow_w, 0, glow_w * 2, height), QBrush(grad))

        # Light up fixtures near the scan bar
        spot_d = self.SPOT_FRAC * max(width, height)
        for fi, fix in enumerate(positions):
            fx = fix.get('x', 0.5) * width
            fy = fix.get('y', 0.5) * height
            fw = fix.get('w', 0.1) * width
            fh_val = fix.get('h', 0.05) * height
            is_pixel = fix.get('is_pixel', False) or (fix.get('pixel_rows', 1) * fix.get('pixel_cols', 1)) > 1

            dist = abs(fx - bar_px) / max(1, glow_w)
            brightness = max(0.0, 1.0 - dist)

            if brightness < 0.05:
                continue

            ci = fi % len(colors)
            cr, cg, cb = _hex_to_rgb(colors[ci])
            alpha = int(brightness * 255)

            if is_pixel:
                rows = max(1, fix.get('pixel_rows', 1))
                cols = max(1, fix.get('pixel_cols', 1))
                rot = fix.get('rotation', 0)
                if rot in (90, 270):
                    rows, cols = cols, rows
                    fw, fh_val = fh_val, fw
                gap = max(1, min(fw, fh_val) * 0.04)
                pw = max(2, (fw - gap * max(0, cols - 1)) / max(1, cols))
                ph = max(2, (fh_val - gap * max(0, rows - 1)) / max(1, rows))
                tw = cols * pw + max(0, cols - 1) * gap
                th = rows * ph + max(0, rows - 1) * gap
                sx = fx - tw / 2
                sy = fy - th / 2
                painter.setPen(Qt.PenStyle.NoPen)
                painter.setBrush(QBrush(QColor(cr, cg, cb, alpha)))
                for r in range(rows):
                    for c in range(cols):
                        painter.drawRect(QRectF(sx + c * (pw + gap), sy + r * (ph + gap), pw, ph))
            else:
                d = max(spot_d, min(fw, fh_val))
                # Radial glow
                rg = QRadialGradient(QPointF(fx, fy), d * 1.5)
                rg.setColorAt(0.0, QColor(cr, cg, cb, alpha))
                rg.setColorAt(0.5, QColor(cr, cg, cb, alpha // 2))
                rg.setColorAt(1.0, QColor(cr, cg, cb, 0))
                painter.setPen(Qt.PenStyle.NoPen)
                painter.setBrush(QBrush(rg))
                painter.drawEllipse(QPointF(fx, fy), d * 1.5, d * 1.5)
                # Solid core
                painter.setBrush(QBrush(QColor(cr, cg, cb, alpha)))
                painter.drawEllipse(QPointF(fx, fy), d / 2, d / 2)
                if brightness > 0.7:
                    painter.setBrush(QBrush(QColor(255, 255, 255, int(brightness * 200))))
                    painter.drawEllipse(QPointF(fx, fy), d * 0.15, d * 0.15)


# ---------------------------------------------------------------------------
#  Fixture Rainbow Cycle — smooth hue rotation across all fixtures
# ---------------------------------------------------------------------------

class FixtureRainbowCycleEffect(BaseVisualEffect):
    """Smooth rainbow colour cycling that spreads spatially across fixture positions."""
    name = "Fixture Aware Rainbow Cycle"
    description = "Rainbow colours spread smoothly across fixture positions based on their stage location."

    SPOT_FRAC = 40 / 1280

    def render(self, painter, width, height, t, params):
        import math as _m, colorsys
        from PyQt6.QtGui import QBrush, QPen, QColor, QRadialGradient
        from PyQt6.QtCore import Qt, QPointF, QRectF

        painter.setRenderHint(painter.RenderHint.Antialiasing, True)
        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))

        bd = MicBeatDetector.get()
        energy = getattr(bd, 'energy', 0.0)
        bass = getattr(bd, 'bass_energy', 0.0)
        positions = getattr(params, 'fixture_positions', [])
        if not positions:
            return
        spd = params.speed

        spot_d = self.SPOT_FRAC * max(width, height)

        for fi, fix in enumerate(positions):
            fx = fix.get('x', 0.5) * width
            fy = fix.get('y', 0.5) * height
            fw = fix.get('w', 0.1) * width
            fh_val = fix.get('h', 0.05) * height
            is_pixel = fix.get('is_pixel', False) or (fix.get('pixel_rows', 1) * fix.get('pixel_cols', 1)) > 1

            # Hue based on position + time
            norm_x = fix.get('x', 0.5)
            norm_y = fix.get('y', 0.5)
            hue = (norm_x * 0.5 + norm_y * 0.3 + t * spd * 0.15) % 1.0
            pulse = 0.7 + 0.3 * _m.sin(t * 3.0 + fi)
            r_f, g_f, b_f = colorsys.hsv_to_rgb(hue, 1.0, pulse)
            cr, cg, cb = int(r_f * 255), int(g_f * 255), int(b_f * 255)

            if is_pixel:
                rows = max(1, fix.get('pixel_rows', 1))
                cols = max(1, fix.get('pixel_cols', 1))
                rot = fix.get('rotation', 0)
                if rot in (90, 270):
                    rows, cols = cols, rows
                    fw, fh_val = fh_val, fw
                gap = max(1, min(fw, fh_val) * 0.04)
                pw = max(2, (fw - gap * max(0, cols - 1)) / max(1, cols))
                ph = max(2, (fh_val - gap * max(0, rows - 1)) / max(1, rows))
                tw = cols * pw + max(0, cols - 1) * gap
                th = rows * ph + max(0, rows - 1) * gap
                sx = fx - tw / 2
                sy = fy - th / 2
                painter.setPen(Qt.PenStyle.NoPen)
                for r in range(rows):
                    for c in range(cols):
                        cell_hue = (hue + r * 0.05 + c * 0.03) % 1.0
                        rr, gg, bb = colorsys.hsv_to_rgb(cell_hue, 1.0, pulse)
                        painter.setBrush(QBrush(QColor(int(rr * 255), int(gg * 255), int(bb * 255))))
                        painter.drawRect(QRectF(sx + c * (pw + gap), sy + r * (ph + gap), pw, ph))
            else:
                d = max(spot_d, min(fw, fh_val))
                rg = QRadialGradient(QPointF(fx, fy), d)
                rg.setColorAt(0.0, QColor(min(255, cr + 60), min(255, cg + 60), min(255, cb + 60)))
                rg.setColorAt(0.6, QColor(cr, cg, cb))
                rg.setColorAt(1.0, QColor(cr, cg, cb, 0))
                painter.setPen(Qt.PenStyle.NoPen)
                painter.setBrush(QBrush(rg))
                painter.drawEllipse(QPointF(fx, fy), d, d)


# ---------------------------------------------------------------------------
#  Fixture Sparkle — random twinkling stars at fixture positions
# ---------------------------------------------------------------------------

class FixtureSparkleEffect(BaseVisualEffect):
    """Random twinkling sparkles appear on/around fixture positions."""
    name = "Fixture Aware Sparkle"
    description = "Twinkling star sparkles randomly appear at fixture positions, beat-reactive density."

    SPOT_FRAC = 40 / 1280

    def __init__(self):
        super().__init__()
        self._sparks: list[dict] = []

    def render(self, painter, width, height, t, params):
        import math as _m, random as _rnd
        from PyQt6.QtGui import QBrush, QPen, QColor
        from PyQt6.QtCore import Qt, QPointF

        painter.setRenderHint(painter.RenderHint.Antialiasing, True)
        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))

        bd = MicBeatDetector.get()
        count = getattr(bd, 'beat_count', 0)
        is_beat = getattr(bd, 'is_beat', False)
        energy = getattr(bd, 'energy', 0.0)
        bass = getattr(bd, 'bass_energy', 0.0)
        positions = getattr(params, 'fixture_positions', [])
        if not positions:
            return
        colors = params.colors or ['#ffffff', '#ffff88', '#88ffff', '#ff88ff']
        spd = params.speed

        spot_d = self.SPOT_FRAC * max(width, height)

        # Spawn new sparkles — more on beats
        spawn_count = 3 + (8 if is_beat else 0) + int(energy * 5)
        for _ in range(spawn_count):
            fix = _rnd.choice(positions)
            fx = fix.get('x', 0.5) * width
            fy = fix.get('y', 0.5) * height
            fw = fix.get('w', 0.1) * width
            fh_val = fix.get('h', 0.05) * height
            # Scatter around the fixture area
            scatter = max(fw, fh_val, spot_d) * 0.6
            sx = fx + _rnd.gauss(0, scatter)
            sy = fy + _rnd.gauss(0, scatter)
            ci = _rnd.randint(0, len(colors) - 1)
            life = 0.3 + _rnd.random() * 0.7
            self._sparks.append({'x': sx, 'y': sy, 'birth': t, 'life': life, 'ci': ci,
                                 'size': 1.5 + _rnd.random() * 3.0})

        # Draw & age sparkles
        alive = []
        for sp in self._sparks:
            age = t - sp['birth']
            if age > sp['life']:
                continue
            alive.append(sp)
            fade = 1.0 - age / sp['life']
            # Twinkle
            twinkle = 0.5 + 0.5 * _m.sin(age * 20 + sp['x'] * 0.1)
            alpha = int(fade * twinkle * 255)
            cr, cg, cb = _hex_to_rgb(colors[sp['ci'] % len(colors)])
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(QBrush(QColor(cr, cg, cb, alpha)))
            r = sp['size'] * (0.5 + fade * 0.5)
            painter.drawEllipse(QPointF(sp['x'], sp['y']), r, r)
            # Cross sparkle for brighter ones
            if alpha > 150:
                painter.setPen(QPen(QColor(255, 255, 255, alpha), 1))
                arm = r * 2.5
                painter.drawLine(QPointF(sp['x'] - arm, sp['y']),
                                 QPointF(sp['x'] + arm, sp['y']))
                painter.drawLine(QPointF(sp['x'], sp['y'] - arm),
                                 QPointF(sp['x'], sp['y'] + arm))
        self._sparks = alive[-500:]  # cap


# ---------------------------------------------------------------------------
#  Fixture Color Wash — smooth ambient glow from each fixture
# ---------------------------------------------------------------------------

class FixtureColorWashEffect(BaseVisualEffect):
    """Soft ambient colour washes emanating from fixture positions, blending together."""
    name = "Fixture Aware Color Wash"
    description = "Soft overlapping colour glows from each fixture, creating an ambient wash."

    SPOT_FRAC = 40 / 1280

    def render(self, painter, width, height, t, params):
        import math as _m
        from PyQt6.QtGui import QBrush, QColor, QRadialGradient
        from PyQt6.QtCore import Qt, QPointF

        painter.setRenderHint(painter.RenderHint.Antialiasing, True)
        painter.fillRect(0, 0, width, height, QColor(5, 5, 10))

        bd = MicBeatDetector.get()
        energy = getattr(bd, 'energy', 0.0)
        bass = getattr(bd, 'bass_energy', 0.0)
        mid = getattr(bd, 'mid_energy', 0.0)
        positions = getattr(params, 'fixture_positions', [])
        if not positions:
            return
        colors = params.colors or ['#ff4400', '#0044ff', '#ff00aa', '#00ff88', '#ffaa00', '#aa00ff']
        spd = params.speed

        # Each fixture emits a large soft glow
        for fi, fix in enumerate(positions):
            fx = fix.get('x', 0.5) * width
            fy = fix.get('y', 0.5) * height

            ci = fi % len(colors)
            cr, cg, cb = _hex_to_rgb(colors[ci])

            # Breathing animation per fixture
            breath = 0.6 + 0.4 * _m.sin(t * spd * 0.5 + fi * 1.2)
            glow_r = max(40, width * 0.12 * (0.8 + energy * 0.5) * breath)

            rg = QRadialGradient(QPointF(fx, fy), glow_r)
            alpha = int(60 + 40 * breath + bass * 50)
            rg.setColorAt(0.0, QColor(cr, cg, cb, min(255, alpha)))
            rg.setColorAt(0.4, QColor(cr, cg, cb, min(255, alpha // 2)))
            rg.setColorAt(1.0, QColor(cr, cg, cb, 0))

            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(QBrush(rg))
            painter.drawEllipse(QPointF(fx, fy), glow_r, glow_r)


# ---------------------------------------------------------------------------
#  Fixture Meteor Rain — meteors fall from fixture positions
# ---------------------------------------------------------------------------

class FixtureMeteorRainEffect(BaseVisualEffect):
    """Meteors fall downward from fixture positions with glowing trails."""
    name = "Fixture Aware Meteor Rain"
    description = "Glowing meteors fall from fixture positions with fading trails, beat triggers bursts."

    SPOT_FRAC = 40 / 1280

    def __init__(self):
        super().__init__()
        self._meteors: list[dict] = []
        self._prev_count = 0

    def render(self, painter, width, height, t, params):
        import math as _m, random as _rnd
        from PyQt6.QtGui import QBrush, QPen, QColor, QLinearGradient
        from PyQt6.QtCore import Qt, QPointF, QRectF

        painter.setRenderHint(painter.RenderHint.Antialiasing, True)
        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))

        bd = MicBeatDetector.get()
        count = getattr(bd, 'beat_count', 0)
        is_beat = getattr(bd, 'is_beat', False)
        bass = getattr(bd, 'bass_energy', 0.0)
        energy = getattr(bd, 'energy', 0.0)
        positions = getattr(params, 'fixture_positions', [])
        if not positions:
            return
        colors = params.colors or ['#ff6600', '#ffcc00', '#ff0044', '#00ccff', '#ff00ff']
        spd = params.speed

        new_beat = count != self._prev_count
        self._prev_count = count

        # Spawn meteors — burst on beat, trickle otherwise
        spawn = (len(positions) if new_beat else max(1, int(energy * 3)))
        for _ in range(spawn):
            fix = _rnd.choice(positions)
            fx = fix.get('x', 0.5) * width
            fy = fix.get('y', 0.5) * height
            ci = _rnd.randint(0, len(colors) - 1)
            speed_y = 150 + _rnd.random() * 250 * spd
            drift_x = _rnd.gauss(0, 30)
            trail_len = 30 + _rnd.random() * 60
            self._meteors.append({
                'x': fx + _rnd.gauss(0, 10), 'y': fy,
                'vx': drift_x, 'vy': speed_y,
                'ci': ci, 'birth': t, 'trail': trail_len,
                'size': 2 + _rnd.random() * 3,
            })

        # Update & draw
        alive = []
        dt = 1.0 / 30.0  # approx frame time
        for m in self._meteors:
            age = t - m['birth']
            if age > 4.0 or m['y'] > height + 50:
                continue
            m['x'] += m['vx'] * dt
            m['y'] += m['vy'] * dt
            alive.append(m)

            fade = max(0.0, 1.0 - age / 4.0)
            cr, cg, cb = _hex_to_rgb(colors[m['ci'] % len(colors)])
            alpha = int(fade * 255)

            # Trail
            tx = m['x'] - m['vx'] * dt * (m['trail'] / m['vy'])
            ty = m['y'] - m['trail']
            grad = QLinearGradient(QPointF(tx, ty), QPointF(m['x'], m['y']))
            grad.setColorAt(0.0, QColor(cr, cg, cb, 0))
            grad.setColorAt(1.0, QColor(cr, cg, cb, alpha))
            painter.setPen(QPen(QBrush(grad), m['size'], Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap))
            painter.drawLine(QPointF(tx, ty), QPointF(m['x'], m['y']))

            # Head
            painter.setPen(Qt.PenStyle.NoPen)
            painter.setBrush(QBrush(QColor(255, 255, 255, alpha)))
            painter.drawEllipse(QPointF(m['x'], m['y']), m['size'], m['size'])

        self._meteors = alive[-300:]


# ---------------------------------------------------------------------------
#  Fixture DNA Helix — double helix connecting fixture columns
# ---------------------------------------------------------------------------

class FixtureDNAHelixEffect(BaseVisualEffect):
    """Double helix strands weave between fixture positions, pulsing with the beat."""
    name = "Fixture Aware DNA Helix"
    description = "Animated double helix strands connect fixture positions, pulsing with beat energy."

    SPOT_FRAC = 40 / 1280

    def render(self, painter, width, height, t, params):
        import math as _m
        from PyQt6.QtGui import QBrush, QPen, QColor, QRadialGradient
        from PyQt6.QtCore import Qt, QPointF

        painter.setRenderHint(painter.RenderHint.Antialiasing, True)
        painter.fillRect(0, 0, width, height, QColor(0, 0, 0))

        bd = MicBeatDetector.get()
        count = getattr(bd, 'beat_count', 0)
        energy = getattr(bd, 'energy', 0.0)
        bass = getattr(bd, 'bass_energy', 0.0)
        positions = getattr(params, 'fixture_positions', [])
        if not positions:
            return
        colors = params.colors or ['#00ffcc', '#ff0088', '#ffff00', '#0088ff']
        spd = params.speed

        spot_d = self.SPOT_FRAC * max(width, height)

        # Sort fixtures by x position for strand ordering
        sorted_pos = sorted(enumerate(positions), key=lambda ep: ep[1].get('x', 0.5))

        n = len(sorted_pos)
        if n < 2:
            return

        # Draw two helix strands weaving through fixtures
        for strand in range(2):
            phase_offset = strand * _m.pi
            ci = strand % len(colors)
            cr, cg, cb = _hex_to_rgb(colors[ci])
            points = []
            for i, (fi, fix) in enumerate(sorted_pos):
                fx = fix.get('x', 0.5) * width
                fy = fix.get('y', 0.5) * height
                # Sine wave offset perpendicular to the strand direction
                wave = _m.sin(t * spd * 2.0 + i * 0.8 + phase_offset) * height * 0.06
                points.append(QPointF(fx, fy + wave))

            # Draw strand segments
            pulse = 0.5 + 0.5 * _m.sin(t * 4 + strand * _m.pi)
            alpha = int(120 + 100 * pulse + bass * 60)
            pen_w = 2 + energy * 3
            painter.setPen(QPen(QColor(cr, cg, cb, min(255, alpha)), pen_w,
                                Qt.PenStyle.SolidLine, Qt.PenCapStyle.RoundCap,
                                Qt.PenJoinStyle.RoundJoin))
            for i in range(len(points) - 1):
                painter.drawLine(points[i], points[i + 1])

        # Draw nodes at fixture positions
        for fi, fix in enumerate(positions):
            fx = fix.get('x', 0.5) * width
            fy = fix.get('y', 0.5) * height
            fw = fix.get('w', 0.1) * width
            fh_val = fix.get('h', 0.05) * height
            is_pixel = fix.get('is_pixel', False) or (fix.get('pixel_rows', 1) * fix.get('pixel_cols', 1)) > 1

            node_pulse = 0.4 + 0.6 * abs(_m.sin(t * 3 + fi * 0.7))
            ci = fi % len(colors)
            cr, cg, cb = _hex_to_rgb(colors[ci])
            alpha = int(node_pulse * 255)

            if is_pixel:
                rows = max(1, fix.get('pixel_rows', 1))
                cols = max(1, fix.get('pixel_cols', 1))
                rot = fix.get('rotation', 0)
                if rot in (90, 270):
                    rows, cols = cols, rows
                    fw, fh_val = fh_val, fw
                gap = max(1, min(fw, fh_val) * 0.04)
                pw = max(2, (fw - gap * max(0, cols - 1)) / max(1, cols))
                ph = max(2, (fh_val - gap * max(0, rows - 1)) / max(1, rows))
                tw = cols * pw + max(0, cols - 1) * gap
                th = rows * ph + max(0, rows - 1) * gap
                sx = fx - tw / 2
                sy = fy - th / 2
                painter.setPen(Qt.PenStyle.NoPen)
                painter.setBrush(QBrush(QColor(cr, cg, cb, alpha)))
                for r in range(rows):
                    for c in range(cols):
                        painter.drawRect(
                            QPointF(sx + c * (pw + gap), sy + r * (ph + gap)).x(),
                            QPointF(sx + c * (pw + gap), sy + r * (ph + gap)).y(),
                            pw, ph)
            else:
                d = max(spot_d, min(fw, fh_val))
                rg = QRadialGradient(QPointF(fx, fy), d)
                rg.setColorAt(0.0, QColor(cr, cg, cb, alpha))
                rg.setColorAt(1.0, QColor(cr, cg, cb, 0))
                painter.setPen(Qt.PenStyle.NoPen)
                painter.setBrush(QBrush(rg))
                painter.drawEllipse(QPointF(fx, fy), d, d)


# Maps effect_type string → class (instantiated per-button)
VISUAL_EFFECT_REGISTRY: dict[str, type[BaseVisualEffect]] = {
    # Line effects
    "horizontal_lines": HorizontalLinesEffect,
    "vertical_lines": VerticalLinesEffect,
    "diagonal_lines": DiagonalLinesEffect,
    # Particles
    "fire": FireEffect,
    "sparks": SparksEffect,
    "snow": SnowEffect,
    # Plasma / organic
    "plasma": PlasmaEffect,
    "tunnel": TunnelEffect,
    # LED-style
    "color_chase": ColorChaseEffect,
    "rainbow": RainbowEffect,
    # Geo
    "expand_circle": ExpandCircleEffect,
    "expand_box": ExpandBoxEffect,
    "geo_plasma": PlasmaGeoEffect,
    # Pixel
    "pixel_rain": PixelRainEffect,
    "starfield": StarfieldEffect,
    # Strobe
    "strobe_flash": StrobeFlashEffect,
    # Audio
    "audio_waveform": AudioWaveformEffect,
    # Gradient
    "gradient_sweep": GradientSweepEffect,
    # Spinner
    "spinner": SpinnerEffect,
    # Randomized / Generative
    "lightning": LightningEffect,
    "lava_lamp": LavaLampEffect,
    "confetti": ConfettiEffect,
    "glitch": GlitchEffect,
    "fireflies": FirefliesEffect,
    "bubbles": BubblesEffect,
    # Geometric / Pattern
    "kaleidoscope": KaleidoscopeEffect,
    "matrix_rain": MatrixRainEffect,
    "checkerboard": CheckerboardEffect,
    "ripple": RippleEffect,
    # Atmospheric / Mood
    "aurora": AuroraEffect,
    "clouds": CloudsEffect,
    "ocean_waves": OceanWavesEffect,
    # 3D / Perspective
    "rotating_cube": RotatingCubeEffect,
    "helix": HelixEffect,
    "sphere": SphereEffect,
    "tunnel_rings": TunnelRingsEffect,
    "prism": PrismEffect,
    "wave_grid": WaveGridEffect,
    # Emoji / Shapes / Fun
    "emoji_rain": EmojiRainEffect,
    "floating_shapes": FloatingShapesEffect,
    "neon_sign": NeonSignEffect,
    # Generative / Organic
    "galaxy": GalaxyEffect,
    "metaballs": MetaballsEffect,
    "vortex": VortexEffect,
    "fractal_tree": FractalTreeEffect,
    "pixel_mosaic": PixelMosaicEffect,
    "northern_lights": NorthernLightsEffect,
    # Text-based (use Custom Text field in editor)
    "scrolling_text": ScrollingTextEffect,
    "countdown": CountdownTimerEffect,
    "text_wave": TextWaveEffect,
    "morse_code": MorseCodeEffect,
    "text_explode": TextExplodeEffect,
    # Animated / Scene
    "radar_sweep": RadarSweepEffect,
    "heartbeat": HeartbeatEffect,
    "dna_helix": DNAHelixEffect,
    "retro_grid": RetroGridEffect,
    "sound_bars": SoundBarsEffect,
    # New — Explosions / Sky
    "fireworks": FireworksEffect,
    "volcanic": VolcanicEffect,
    "sunburst": SunburstEffect,
    # New — Weather / Nature
    "rain": RainEffect,
    "waterfall": WaterfallEffect,
    "constellation": ConstellationEffect,
    # New — Energy / Electric
    "electric_arc": ElectricArcEffect,
    "laser_show": LaserShowEffect,
    "neon_tubes": NeonTubesEffect,
    # New — Hypnotic / Pattern
    "spiral": SpiralEffect,
    "infinity_mirror": InfinityMirrorEffect,
    "geometric_tunnel": GeometricTunnelEffect,
    "tie_dye": TieDyeEffect,
    "waveform_rings": WaveformRingsEffect,
    "color_wipe": WipeEffect,
    # New — Physics / Simulation
    "pendulum_wave": PendulumWaveEffect,
    "particle_vortex": ParticleVortexEffect,
    "cellular_automata": CellularAutomataEffect,
    "oscilloscope": OscilloscopeEffect,
    "fluid_ink": FluidSimEffect,
    # New — Digital / Code
    "binary_rain": BinaryRainEffect,
    "shatter": ShatterEffect,
    # New — Text (uses Custom Text field)
    "digital_clock": DigitalClockEffect,
    "analog_clock": AnalogClockEffect,
    # New — Microphone / Beat-reactive (uses system mic)
    "beat_pulse": BeatPulseEffect,
    "beat_spectrum": BeatSpectrumEffect,
    "beat_rings": BeatRingsEffect,
    "beat_waveform": BeatWaveformEffect,
    "beat_shockwave": BeatShockwaveEffect,
    "beat_kaleidoscope": BeatKaleidoscopeEffect,
    "beat_terrain": BeatTerrainEffect,
    "beat_starburst": BeatStarburstEffect,
    "beat_tiles": BeatTilesEffect,
    "beat_helix": BeatHelixEffect,
    "beat_lightning": BeatLightningEffect,
    "beat_fountain": BeatFountainEffect,
    "beat_mandala": BeatMandalaEffect,
    "beat_glitch": BeatGlitchEffect,
    "beat_orbit": BeatOrbitEffect,
    "beat_aurora": BeatAuroraEffect,
    # New — Beat-reactive (full-screen, high-movement)
    "beat_supernova": BeatSupernovaEffect,
    "beat_tsunami": BeatTsunamiEffect,
    "beat_vortex": BeatVortexEffect,
    "beat_strobe_matrix": BeatStrobeMatrixEffect,
    "beat_plasma_morph": BeatPlasmaMorphEffect,
    "beat_meteor_shower": BeatMeteorShowerEffect,
    "beat_earthquake": BeatEarthquakeEffect,
    "beat_radar": BeatRadarEffect,
    "beat_galaxy_spin": BeatGalaxySpinEffect,
    "beat_pixel_flood": BeatPixelFloodEffect,
    "beat_firework_storm": BeatFireworkStormEffect,
    # Fixture-aware beat-reactive
    "fixture_aware_beat_pulse": FixtureBeatPulseEffect,
    "fixture_aware_beat_ripple": FixtureBeatRippleEffect,
    "fixture_aware_beat_beam": FixtureBeatBeamEffect,
    "fixture_aware_beat_box": FixtureBeatBoxEffect,
    "fixture_aware_beat_connect": FixtureBeatConnectEffect,
    "fixture_aware_beat_wave": FixtureBeatWaveEffect,
    "fixture_aware_beat_fire": FixtureBeatFireEffect,
    "fixture_aware_beat_spotlight": FixtureBeatSpotlightEffect,
    "fixture_aware_beat_chase": FixtureBeatChaseEffect,
    "fixture_aware_beat_flash": FixtureBeatFlashEffect,
    "fixture_aware_calibration": FixtureCalibrationEffect,
    "fixture_aware_strobe_scan": FixtureStrobeScanEffect,
    "fixture_aware_rainbow_cycle": FixtureRainbowCycleEffect,
    "fixture_aware_sparkle": FixtureSparkleEffect,
    "fixture_aware_color_wash": FixtureColorWashEffect,
    "fixture_aware_meteor_rain": FixtureMeteorRainEffect,
    "fixture_aware_dna_helix": FixtureDNAHelixEffect,
}


def get_effect_names() -> list[tuple[str, str, str]]:
    """Return list of (effect_type, display_name, description), sorted alphabetically by display name."""
    result = []
    for etype, cls in VISUAL_EFFECT_REGISTRY.items():
        result.append((etype, cls.name, cls.description))
    result.sort(key=lambda x: x[1].lower())
    return result


def create_effect(effect_type: str) -> BaseVisualEffect | None:
    """Create a new instance of the named effect."""
    cls = VISUAL_EFFECT_REGISTRY.get(effect_type)
    if cls is None:
        # Legacy key migration: old fixture_* -> fixture_aware_*
        if effect_type and effect_type.startswith("fixture_") and not effect_type.startswith("fixture_aware_"):
            migrated = effect_type.replace("fixture_", "fixture_aware_", 1)
            cls = VISUAL_EFFECT_REGISTRY.get(migrated)
    if cls:
        return cls()
    return None
