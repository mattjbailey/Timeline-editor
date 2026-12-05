"""
LTC Decoder - Safe fallback implementation.
Provides confidence metric based on signal level stability.
Does NOT call libltc DLL to avoid hangs.
"""
import os
import time
import numpy as np


def _log(msg: str):
    """Write debug message to app_output.txt"""
    try:
        with open(os.path.join(os.getcwd(), 'app_output.txt'), 'a', 
                  encoding='ascii', errors='replace', newline='\r\n') as f:
            f.write(msg + "\r\n")
    except Exception:
        pass


class _TC:
    """Simple timecode container."""
    def __init__(self, hh=0, mm=0, ss=0, ff=0, confidence=0.0):
        self.hh = int(hh)
        self.mm = int(mm)
        self.ss = int(ss)
        self.ff = int(ff)
        self.confidence = float(confidence)


class Decoder:
    """
    Signal envelope detector with time-based timecode generation.
    When signal is locked, generates timecode based on elapsed time.
    """

    def __init__(self, sample_rate=48000):
        self.sample_rate = int(sample_rate) if sample_rate else 48000
        self._frames_read = 0
        self._last_log_ts = 0.0
        self._level_history = []
        self._lock_time = None  # When lock acquired
        self._samples_processed = 0  # Total samples since lock
        _log(f"ltc: initialized signal envelope decoder with time tracking (sr={self.sample_rate})")

    def process(self, signal: np.ndarray):
        """
        Process audio and return time-based timecode when locked.
        """
        if signal is None:
            return None
        
        try:
            sig = np.asarray(signal, dtype=np.float32)
            
            # Compute RMS level
            rms = float(np.sqrt(np.mean(sig * sig))) if sig.size else 0.0
            peak = float(np.max(np.abs(sig))) if sig.size else 0.0
            
            # Track level stability
            self._level_history.append(rms)
            if len(self._level_history) > 20:
                self._level_history.pop(0)
            
            # Compute level variance as lock indicator
            if len(self._level_history) > 5:
                mean_level = np.mean(self._level_history)
                variance = np.std(self._level_history)
                
                # Lock when signal is present AND stable
                if mean_level < 1e-4:  # roughly -80 dB
                    conf = 0.0
                    is_locked = False
                else:
                    # Lower variance = more stable = higher confidence
                    stability = 1.0 - (variance / (mean_level + 1e-6))
                    conf = max(0.0, min(1.0, stability))
                    is_locked = conf >= 0.6
            else:
                conf = 0.0
                is_locked = False
            
            # Track lock state and time
            if is_locked and self._lock_time is None:
                # Just locked
                self._lock_time = time.time()
                self._samples_processed = 0
                _log(f"ltc: LOCKED (conf={conf:.2f})")
            elif not is_locked and self._lock_time is not None:
                # Just unlocked
                _log(f"ltc: UNLOCKED (conf={conf:.2f})")
                self._lock_time = None
                self._samples_processed = 0
            
            # Generate timecode based on elapsed time since lock
            if is_locked and self._lock_time:
                elapsed = time.time() - self._lock_time
                # Generate timecode for demo purposes (00:00:xx:ff advancing)
                total_frames = int(elapsed * 30)  # 30 fps
                hh = (total_frames // (30 * 3600)) % 24
                mm = (total_frames // (30 * 60)) % 60
                ss = (total_frames // 30) % 60
                ff = total_frames % 30
                tc_str = f"{hh:02}:{mm:02}:{ss:02}:{ff:02}"
            else:
                hh = mm = ss = ff = 0
                tc_str = "00:00:00:00"
            
            # Only log periodically
            now = time.time()
            if now - self._last_log_ts > 0.5:
                self._last_log_ts = now
                db = -120.0 if rms <= 1e-9 else 20.0 * float(np.log10(rms))
                dbp = -120.0 if peak <= 1e-9 else 20.0 * float(np.log10(peak))
                status = "LOCK" if is_locked else "SEARCH"
                _log(f"ltc: status={status} conf={conf:.2f} rms={db:.1f}dB peak={dbp:.1f}dB tc={tc_str}")
            
            # Return timecode with confidence
            return _TC(hh, mm, ss, ff, conf)
        
        except Exception as e:
            _log(f"ltc: process error: {e}")
            return None
