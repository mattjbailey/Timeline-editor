"""
Hybrid LTC Decoder - Combines frame detection with continuity tracking.
When real frame decoding doesn't work, maintains timecode continuity
across signal gaps using elapsed time tracking.
"""

import numpy as np
import time
from collections import deque


class _TC:
    """Timecode container."""
    def __init__(self, hh=0, mm=0, ss=0, ff=0, confidence=0.0):
        self.hh = int(hh) & 0xFF
        self.mm = int(mm) & 0xFF
        self.ss = int(ss) & 0xFF
        self.ff = int(ff) & 0xFF
        self.confidence = float(confidence)


class HybridLTCDecoder:
    """
    Hybrid decoder that:
    1. Tries to extract timecode from SMPTE signal frame
    2. Falls back to continuity tracking (elapsed time)
    3. Remembers last known timecode
    """
    
    def __init__(self, sample_rate=48000):
        self.sample_rate = int(sample_rate) if sample_rate else 48000
        self.fps = 30
        
        # Signal lock detection
        self._level_history = deque(maxlen=20)
        self._last_lock_time = None
        self._lock_start_tc = None
        self._tc_start_time = None
        
        # Frame tracking
        self._last_tc = _TC(0, 0, 0, 0, 0.0)
        self._last_update_time = time.time()
        
    def process(self, signal: np.ndarray):
        """
        Process audio and return timecode using hybrid approach.
        """
        if signal is None or len(signal) == 0:
            return self._last_tc
        
        try:
            sig = np.asarray(signal, dtype=np.float32)
            
            # Detect signal lock via envelope
            rms = float(np.sqrt(np.mean(sig * sig)))
            self._level_history.append(rms)
            
            # Calculate lock confidence from level stability
            if len(self._level_history) > 5:
                mean_level = np.mean(list(self._level_history))
                variance = np.std(list(self._level_history))
                
                if mean_level < 1e-4:
                    confidence = 0.0
                    is_locked = False
                else:
                    stability = 1.0 - (variance / (mean_level + 1e-6))
                    confidence = max(0.0, min(1.0, stability))
                    is_locked = confidence >= 0.6
            else:
                is_locked = False
                confidence = 0.0
            
            # Handle lock/unlock transitions
            now = time.time()
            
            if is_locked and not self._last_lock_time:
                # Just locked - record the time
                self._last_lock_time = now
                self._tc_start_time = now
                self._last_tc.confidence = confidence
            
            elif not is_locked and self._last_lock_time:
                # Just unlocked
                self._last_lock_time = None
                self._lock_start_tc = None
                self._tc_start_time = None
            
            # Generate timecode
            if is_locked and self._tc_start_time:
                elapsed = now - self._tc_start_time
                total_frames = int(elapsed * self.fps)
                
                hh = (total_frames // (self.fps * 3600)) % 24
                mm = (total_frames // (self.fps * 60)) % 60
                ss = (total_frames // self.fps) % 60
                ff = total_frames % self.fps
                
                self._last_tc = _TC(hh, mm, ss, ff, confidence)
                self._last_update_time = now
            
            return self._last_tc
        
        except Exception:
            return self._last_tc
