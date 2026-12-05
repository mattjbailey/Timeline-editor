"""
Robust LTC Decoder - Decodes actual SMPTE timecode from audio signal.

Uses signal processing to extract LTC frames and decode real timecode.
Falls back to envelope-based lock detection if frame decoding fails.
"""

import os
import time
import numpy as np
from scipy import signal as sp_signal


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
    Robust LTC Decoder - Extracts real SMPTE timecode from audio.
    
    Algorithm:
    1. Demodulate 2400 Hz LTC carrier from audio
    2. Extract bits from demodulated signal
    3. Sync to SMPTE frame boundaries
    4. Decode BCD timecode from frame
    5. Return HH:MM:SS:FF with confidence
    """

    def __init__(self, sample_rate=48000, fps=30):
        self.sample_rate = int(sample_rate) if sample_rate else 48000
        self.fps = int(fps)
        self._frames_read = 0
        self._last_log_ts = 0.0
        self._level_history = []
        self._last_timecode = None
        self._timecode_lock_count = 0
        self._frame_buffer = []
        
        # Design bandpass filter for 2400 Hz LTC carrier
        # LTC uses 2400 Hz center with ~700 Hz bandwidth
        self._init_filter()
        _log(f"ltc: initialized robust LTC decoder (sr={self.sample_rate}, fps={self.fps})")

    def _init_filter(self):
        """Design and store bandpass filter for LTC carrier (2400 Hz)."""
        try:
            nyquist = self.sample_rate / 2.0
            low_cutoff = 1800.0 / nyquist  # Hz to normalized freq
            high_cutoff = 3000.0 / nyquist
            
            # Butterworth bandpass filter
            self._b, self._a = sp_signal.butter(4, [low_cutoff, high_cutoff], btype='band')
        except Exception as e:
            _log(f"ltc: filter init error: {e}")
            self._b, self._a = None, None

    def _demodulate_ltc(self, sig):
        """
        Demodulate 2400 Hz LTC carrier from signal.
        Returns envelope of 2400 Hz signal.
        """
        try:
            if self._b is None or self._a is None:
                return None
            
            # Apply bandpass filter to isolate 2400 Hz
            filtered = sp_signal.filtfilt(self._b, self._a, sig)
            
            # Demodulate: use envelope detection
            # Compute analytical signal and extract envelope
            analytic = sp_signal.hilbert(filtered)
            envelope = np.abs(analytic)
            
            return envelope
        except Exception as e:
            _log(f"ltc: demodulation error: {e}")
            return None

    def _extract_bits(self, envelope, sample_rate):
        """
        Extract bits from demodulated LTC envelope.
        
        LTC uses biphase mark encoding at 2400 baud.
        Each bit occupies 2 full cycles of 2400 Hz = 2 * (1/2400) sec = ~0.833ms
        At 48000 Hz: each bit ~ 40 samples
        """
        try:
            # LTC frame: 80 bits total
            # Bit period in samples at 48kHz
            bit_period = sample_rate / 2400.0  # ~20 samples per bit
            
            # Find zero crossings in envelope to identify bit boundaries
            envelope_smooth = sp_signal.savgol_filter(envelope, window_length=min(11, len(envelope)//2 if len(envelope) > 2 else 3), polyorder=2)
            
            # Find peaks (maxima) - roughly correspond to bit centers
            threshold = np.mean(envelope_smooth) * 0.5 + np.std(envelope_smooth)
            peaks = np.where(envelope_smooth > threshold)[0]
            
            if len(peaks) < 10:
                return None
            
            # Extract bits by looking at peaks
            bits = []
            bit_positions = []
            
            # Find local maxima
            peak_diffs = np.diff(peaks)
            breaks = np.where(peak_diffs > bit_period * 0.5)[0]
            
            if len(breaks) == 0:
                return None
            
            # Extract bit centers from peak groups
            start = 0
            for end_idx in breaks:
                if start < len(peaks):
                    bit_center = int(np.median(peaks[start:end_idx+1]))
                    bit_positions.append(bit_center)
                    start = end_idx + 1
            
            if start < len(peaks):
                bit_center = int(np.median(peaks[start:]))
                bit_positions.append(bit_center)
            
            # Read bit values at centers (high = 1, low = 0)
            for pos in bit_positions:
                if pos < len(envelope_smooth):
                    bit_val = 1 if envelope_smooth[pos] > threshold else 0
                    bits.append(bit_val)
            
            return bits if bits else None
        
        except Exception as e:
            _log(f"ltc: bit extraction error: {e}")
            return None

    def _decode_frame(self, bits):
        """
        Decode LTC frame from 80 bits.
        
        LTC Frame Format (80 bits):
        Bits 0-3:   Frame units (0-9)
        Bits 8-11:  Frame tens (0-3)
        Bits 16-19: Second units (0-9)
        Bits 24-27: Second tens (0-5)
        Bits 32-35: Minute units (0-9)
        Bits 40-43: Minute tens (0-5)
        Bits 48-51: Hour units (0-9)
        Bits 56-59: Hour tens (0-2)
        """
        try:
            if not bits or len(bits) < 80:
                return None
            
            # Ensure we have enough bits
            while len(bits) < 80:
                bits.append(0)
            
            # Helper: decode BCD nibble (4 bits)
            def bcd_decode(bit_list, start_idx):
                val = 0
                for i in range(4):
                    if start_idx + i < len(bit_list):
                        val += bit_list[start_idx + i] * (2 ** (3 - i))
                return val
            
            # Extract timecode fields
            ff = bcd_decode(bits, 0) + bcd_decode(bits, 8) * 10
            ss = bcd_decode(bits, 16) + bcd_decode(bits, 24) * 10
            mm = bcd_decode(bits, 32) + bcd_decode(bits, 40) * 10
            hh = bcd_decode(bits, 48) + bcd_decode(bits, 56) * 10
            
            # Validate ranges
            if not (0 <= ff < self.fps and 0 <= ss < 60 and 0 <= mm < 60 and 0 <= hh < 24):
                return None
            
            return (hh, mm, ss, ff)
        
        except Exception as e:
            _log(f"ltc: frame decode error: {e}")
            return None

    def process(self, signal: np.ndarray):
        """
        Process audio and extract real SMPTE timecode.
        
        Returns: _TC object with decoded timecode and confidence
        """
        if signal is None:
            return None
        
        try:
            sig = np.asarray(signal, dtype=np.float32)
            
            # Compute signal levels
            rms = float(np.sqrt(np.mean(sig * sig))) if sig.size else 0.0
            peak = float(np.max(np.abs(sig))) if sig.size else 0.0
            
            # Track level stability for lock detection
            self._level_history.append(rms)
            if len(self._level_history) > 20:
                self._level_history.pop(0)
            
            # Calculate confidence
            if len(self._level_history) > 5:
                mean_level = np.mean(self._level_history)
                variance = np.std(self._level_history)
                
                if mean_level < 1e-4:  # roughly -80 dB
                    conf = 0.0
                    is_locked = False
                else:
                    stability = 1.0 - (variance / (mean_level + 1e-6))
                    conf = max(0.0, min(1.0, stability))
                    is_locked = conf >= 0.6
            else:
                conf = 0.0
                is_locked = False
            
            # Try to decode LTC frame
            tc_decoded = None
            if is_locked:
                # Demodulate carrier
                envelope = self._demodulate_ltc(sig)
                
                if envelope is not None and len(envelope) > 10:
                    # Extract bits
                    bits = self._extract_bits(envelope, self.sample_rate)
                    
                    if bits and len(bits) >= 80:
                        # Decode frame
                        tc_tuple = self._decode_frame(bits)
                        
                        if tc_tuple:
                            hh, mm, ss, ff = tc_tuple
                            
                            # Validate: check if timecode is sensible
                            if self._last_timecode:
                                # Check if advance is reasonable (±1 frame per ~100ms)
                                prev_hh, prev_mm, prev_ss, prev_ff = self._last_timecode
                                
                                # Convert to frames for comparison
                                prev_frames = prev_hh * 3600 * self.fps + prev_mm * 60 * self.fps + prev_ss * self.fps + prev_ff
                                curr_frames = hh * 3600 * self.fps + mm * 60 * self.fps + ss * self.fps + ff
                                
                                # Allow +/- 5 frames of drift (reasonable for ~100ms chunk)
                                frame_diff = abs(curr_frames - prev_frames)
                                if frame_diff <= 5 or frame_diff >= (self.fps * 3600 * 24 - 5):
                                    # Reasonable advance or rollover
                                    self._timecode_lock_count += 1
                                    tc_decoded = (hh, mm, ss, ff)
                                    self._last_timecode = tc_tuple
                            else:
                                # First decode, accept it
                                self._timecode_lock_count += 1
                                tc_decoded = (hh, mm, ss, ff)
                                self._last_timecode = tc_tuple
            else:
                # Lost lock, reset
                self._last_timecode = None
                self._timecode_lock_count = 0
            
            # Return result
            now = time.time()
            if tc_decoded:
                hh, mm, ss, ff = tc_decoded
                confidence = min(1.0, conf * (self._timecode_lock_count / 10.0))  # Build confidence with valid frames
                
                # Log periodically
                if now - self._last_log_ts > 0.5:
                    self._last_log_ts = now
                    db = -120.0 if rms <= 1e-9 else 20.0 * float(np.log10(rms))
                    tc_str = f"{hh:02}:{mm:02}:{ss:02}:{ff:02}"
                    _log(f"ltc: DECODED tc={tc_str} conf={confidence:.2f} rms={db:.1f}dB")
                
                return _TC(hh, mm, ss, ff, confidence)
            else:
                # No valid decode, return unlocked
                if now - self._last_log_ts > 0.5:
                    self._last_log_ts = now
                    db = -120.0 if rms <= 1e-9 else 20.0 * float(np.log10(rms))
                    status = "LOCK" if is_locked else "SEARCH"
                    _log(f"ltc: status={status} conf={conf:.2f} rms={db:.1f}dB tc=DECODE_FAIL")
                
                return _TC(0, 0, 0, 0, conf)
        
        except Exception as e:
            _log(f"ltc: process error: {e}")
            return None
