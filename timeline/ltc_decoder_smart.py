"""
Smart LTC Frame Decoder - Tries real frame decoding with graceful fallback.

Strategy:
1. Try to find LTC frames using basic bit extraction from 2400 Hz carrier
2. Decode BCD timecode when frame found
3. Fall back to time-elapsed tracking if frame decoding fails
4. Maintain timecode continuity across signal gaps

Key insight: Previous decoder was too strict on sync word.
This version uses much more lenient validation and heuristics.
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


class SmartLTCDecoder:
    """
    Attempts to decode real LTC timecode from SMPTE signal.
    Falls back to time-based timecode with signal lock detection.
    """
    
    def __init__(
        self,
        sample_rate=48000,
        carrier_freq=2400,
        bit_rate=2400,
        fps=30,
        strict=False,
        min_frame_conf_accept=0.35,
        min_env_lock_conf=0.5,
        alignment_scan_pct=0.1,
        threshold_mode="median",
    ):
        self.sample_rate = int(sample_rate) if sample_rate else 48000
        self.fps = float(fps) if fps else 30.0
        self.carrier_freq = float(carrier_freq) if carrier_freq else 2400.0
        self.bit_rate = int(bit_rate) if bit_rate else 2400
        self.frames_per_second = max(1, int(round(self.fps)))
        self.strict = bool(strict)
        self.min_frame_conf_accept = float(min_frame_conf_accept)
        self.min_env_lock_conf = float(min_env_lock_conf)
        self.alignment_scan_pct = float(alignment_scan_pct)
        self.threshold_mode = str(threshold_mode or "median")
        
        # Derived values (recalculate with custom parameters)
        self.samples_per_bit = self.sample_rate / self.bit_rate  # ~20 at 48kHz
        self.samples_per_frame = self.samples_per_bit * 80.0
        
        # Buffers
        self.sample_buffer = deque(maxlen=int(self.samples_per_frame * 3))
        
        # State
        self._last_tc = _TC(0, 0, 0, 0, 0.0)
        self._lock_time = None
        self._tc_start_time = None
        self._last_envelope_strength = 0.0
        self._envelope_history = deque(maxlen=10)
        self._consecutive_frame_locks = 0
        
    def process(self, signal: np.ndarray):
        """Process audio and extract timecode."""
        if signal is None or len(signal) == 0:
            return self._last_tc
        
        try:
            sig = np.asarray(signal, dtype=np.float32)
            
            # Add to buffer
            for s in sig:
                self.sample_buffer.append(float(s))
            
            # Need minimum buffer
            if len(self.sample_buffer) < self.samples_per_frame * 0.8:
                return self._last_tc
            
            frame_data = np.array(list(self.sample_buffer), dtype=np.float32)
            
            # Skip frame decoding if disabled
            try_frame_decode = True  # Can be set by caller
            
            # Try frame decoding first (if enabled)
            tc = None
            conf = 0.0
            if try_frame_decode:
                tc, conf = self._try_frame_decode(frame_data)
            
            if tc and conf > self.min_frame_conf_accept:
                # Successful frame decode – align internal clock to decoded timecode
                self._consecutive_frame_locks += 1
                tc.confidence = conf
                self._last_tc = tc
                tc_seconds = self._tc_to_seconds(tc)
                self._lock_time = time.time()
                self._tc_start_time = self._lock_time - tc_seconds
                return self._last_tc
            
            # Frame decode failed - fall back to envelope lock + time tracking (unless strict)
            self._consecutive_frame_locks = 0
            envelope_strength = self._get_envelope_strength(frame_data)
            self._envelope_history.append(envelope_strength)

            if self.strict:
                # In strict mode, attempt short recovery with alignment scanning
                rec_tc, rec_conf = self._strict_recovery(frame_data)
                if rec_tc and rec_conf > self.min_frame_conf_accept:
                    self._last_tc = rec_tc
                    self._last_tc.confidence = rec_conf
                    return self._last_tc
                try:
                    self._last_tc.confidence = 0.0
                except Exception:
                    pass
                return None
            
            # Detect signal lock via envelope variance
            if len(self._envelope_history) >= 5:
                mean_env = np.mean(list(self._envelope_history))
                std_env = np.std(list(self._envelope_history))
                
                if mean_env > 0.001:  # Signal present
                    stability = 1.0 - (std_env / (mean_env + 1e-6))
                    env_conf = max(0.0, min(1.0, stability * 0.95))  # Cap at 0.95
                else:
                    env_conf = 0.0
            else:
                env_conf = 0.0
            
            # Track lock transitions
            now = time.time()
            is_locked = env_conf >= self.min_env_lock_conf
            
            if is_locked and not self._lock_time:
                self._lock_time = now
                self._tc_start_time = now
                self._last_tc.confidence = env_conf
            
            elif not is_locked and self._lock_time:
                self._lock_time = None
                self._tc_start_time = None
                self._last_tc.confidence = 0.0
            
            # Generate time-based timecode when locked
            if is_locked and self._tc_start_time is not None:
                elapsed = max(0.0, now - self._tc_start_time)
                total_frames = max(0, int(round(elapsed * self.fps)))

                fps_i = self.frames_per_second
                hh = (total_frames // (fps_i * 3600)) % 24
                mm = (total_frames // (fps_i * 60)) % 60
                ss = (total_frames // fps_i) % 60
                ff = total_frames % fps_i

                self._last_tc = _TC(hh, mm, ss, ff, env_conf)
            
            return self._last_tc
        
        except Exception:
            return self._last_tc
    
    def _tc_to_seconds(self, tc: _TC) -> float:
        try:
            fps = self.fps if self.fps else 30.0
            return (tc.hh * 3600.0) + (tc.mm * 60.0) + tc.ss + (tc.ff / fps)
        except Exception:
            return 0.0

    def _get_envelope_strength(self, signal):
        """Measure signal envelope strength (RMS with rectification)."""
        try:
            # Simple envelope: RMS of rectified signal
            abs_sig = np.abs(signal)
            if len(abs_sig) < 10:
                return 0.0
            envelope = np.sqrt(np.mean(abs_sig * abs_sig))
            return float(envelope)
        except Exception:
            return 0.0
    
    def _try_frame_decode(self, frame_data):
        """
        Attempt to decode actual LTC frame from signal.
        Returns (timecode, confidence) or (None, 0.0).
        """
        try:
            if len(frame_data) < self.samples_per_frame * 0.7:
                return None, 0.0
            
            # Normalize signal
            max_val = np.max(np.abs(frame_data))
            if max_val < 1e-6:
                return None, 0.0
            
            sig_norm = frame_data / max_val
            
            # Try multiple alignment strategies
            best_tc = None
            best_conf = 0.0
            
            # Strategy 1: Extract bits using threshold crossing
            bits_threshold = self._extract_bits_threshold(sig_norm)
            if bits_threshold and len(bits_threshold) >= 70:
                tc, conf = self._try_decode_with_bits(bits_threshold)
                if tc and conf > best_conf:
                    best_tc = tc
                    best_conf = conf
            
            # Strategy 2: Extract bits using zero-crossing
            bits_zero = self._extract_bits_zero_crossing(sig_norm)
            if bits_zero and len(bits_zero) >= 70:
                tc, conf = self._try_decode_with_bits(bits_zero)
                if tc and conf > best_conf:
                    best_tc = tc
                    best_conf = conf
            
            # Strategy 3: Try edge detection
            bits_edge = self._extract_bits_edge(sig_norm)
            if bits_edge and len(bits_edge) >= 70:
                tc, conf = self._try_decode_with_bits(bits_edge)
                if tc and conf > best_conf:
                    best_tc = tc
                    best_conf = conf
            
            # Alignment scan: try slight samples-per-bit skew to recover sync
            if not best_tc and self.alignment_scan_pct > 0.0:
                spb = self.samples_per_bit
                for pct in (-self.alignment_scan_pct, self.alignment_scan_pct):
                    adj_spb = max(1.0, spb * (1.0 + pct))
                    tc2, conf2 = self._try_decode_with_alignment(sig_norm, adj_spb)
                    if tc2 and conf2 > best_conf:
                        best_tc, best_conf = tc2, conf2

            return best_tc, best_conf
        
        except Exception:
            return None, 0.0
    
    def _try_decode_with_bits(self, bits):
        """Try to find and decode timecode from bit sequence."""
        try:
            # Search for sync word pattern at multiple positions
            # Sync word is 0x3FFD = bits: 0011111111111101
            max_search = max(0, len(bits) - 16)
            for offset in range(63, max_search):
                candidate = 0
                # Build 16-bit sync candidate (MSB first)
                for i in range(16):
                    candidate = (candidate << 1) | (1 if bits[offset + i] > 0.5 else 0)

                is_sync = (candidate == 0x3FFD) or (candidate == 0xC002)

                if is_sync:
                    frame_start = offset - 64
                    frame_end = offset + 16
                    if frame_start >= 0 and frame_end <= len(bits):
                        frame_bits = bits[frame_start:frame_end]
                        if len(frame_bits) >= 80:
                            tc, conf = self._decode_full_frame(frame_bits[-80:])
                            if tc and conf > 0.3:
                                return tc, conf
            
            return None, 0.0
        except Exception:
            return None, 0.0
    
    def _extract_bits_threshold(self, signal):
        """Extract bits using simple threshold crossing."""
        try:
            # Use configured threshold mode
            if self.threshold_mode == "median":
                threshold = float(np.median(signal))
            else:
                threshold = float(np.mean(signal))
            
            bits = []
            bit_idx = 0
            samples_per_bit_int = int(self.samples_per_bit)
            
            while (bit_idx + 1) * samples_per_bit_int < len(signal):
                bit_start = bit_idx * samples_per_bit_int
                bit_end = (bit_idx + 1) * samples_per_bit_int
                
                bit_segment = signal[bit_start:bit_end]
                
                # Count crossings of threshold
                crossings = np.sum(np.diff(np.sign(bit_segment - threshold)) != 0)
                
                # More crossings = 1, fewer = 0
                if crossings >= 2:
                    bits.append(1.0)
                else:
                    bits.append(0.0)
                
                bit_idx += 1
            
            return bits if len(bits) >= 70 else []
        except Exception:
            return []

    def _try_decode_with_alignment(self, sig_norm, samples_per_bit_override):
        """Retry bit extraction and sync search with overridden bit period."""
        try:
            original_spb = self.samples_per_bit
            self.samples_per_bit = float(samples_per_bit_override)
            try:
                best_tc = None
                best_conf = 0.0
                bits_threshold = self._extract_bits_threshold(sig_norm)
                if bits_threshold and len(bits_threshold) >= 70:
                    tc, conf = self._try_decode_with_bits(bits_threshold)
                    if tc and conf > best_conf:
                        best_tc, best_conf = tc, conf
                bits_zero = self._extract_bits_zero_crossing(sig_norm)
                if bits_zero and len(bits_zero) >= 70:
                    tc, conf = self._try_decode_with_bits(bits_zero)
                    if tc and conf > best_conf:
                        best_tc, best_conf = tc, conf
                bits_edge = self._extract_bits_edge(sig_norm)
                if bits_edge and len(bits_edge) >= 70:
                    tc, conf = self._try_decode_with_bits(bits_edge)
                    if tc and conf > best_conf:
                        best_tc, best_conf = tc, conf
                return best_tc, best_conf
            finally:
                self.samples_per_bit = original_spb
        except Exception:
            return None, 0.0

    def _strict_recovery(self, frame_data):
        """Attempt short recovery passes in strict mode before failing."""
        try:
            tc, conf = self._try_frame_decode(frame_data)
            if tc and conf > self.min_frame_conf_accept:
                return tc, conf
            # One extra alignment scan pass with larger skew
            spb = self.samples_per_bit
            for pct in (-self.alignment_scan_pct * 1.5, self.alignment_scan_pct * 1.5):
                adj_spb = max(1.0, spb * (1.0 + pct))
                tc2, conf2 = self._try_decode_with_alignment(frame_data / (np.max(np.abs(frame_data)) + 1e-9), adj_spb)
                if tc2 and conf2 > self.min_frame_conf_accept:
                    return tc2, conf2
            return None, 0.0
        except Exception:
            return None, 0.0
    
    def _extract_bits_zero_crossing(self, signal):
        """Extract bits using zero-crossing detection (carrier-based)."""
        try:
            zero_crossings = np.where(np.diff(np.sign(signal)))[0]
            
            if len(zero_crossings) < 20:
                return []
            
            bits = []
            bit_idx = 0
            samples_per_bit_int = int(self.samples_per_bit)
            
            while (bit_idx + 1) * samples_per_bit_int < len(signal):
                bit_start = bit_idx * samples_per_bit_int
                bit_end = (bit_idx + 1) * samples_per_bit_int
                
                crossings_in_bit = np.sum((zero_crossings >= bit_start) & (zero_crossings < bit_end))
                
                # BME: bit 1 = ~3 crossings, bit 0 = ~1 crossing
                if crossings_in_bit >= 2:
                    bits.append(1.0)
                else:
                    bits.append(0.0)
                
                bit_idx += 1
            
            return bits if len(bits) >= 70 else []
        except Exception:
            return []
    
    def _extract_bits_edge(self, signal):
        """Extract bits using edge/transition detection."""
        try:
            # Get absolute value and smooth slightly
            abs_sig = np.abs(signal)
            
            # Find peaks in each bit period
            bits = []
            bit_idx = 0
            samples_per_bit_int = int(self.samples_per_bit)
            
            while (bit_idx + 1) * samples_per_bit_int < len(abs_sig):
                bit_start = bit_idx * samples_per_bit_int
                bit_end = (bit_idx + 1) * samples_per_bit_int
                
                bit_segment = abs_sig[bit_start:bit_end]
                
                # Count local peaks (transitions)
                if len(bit_segment) > 2:
                    peaks = np.sum((bit_segment[1:-1] > bit_segment[:-2]) & (bit_segment[1:-1] > bit_segment[2:]))
                else:
                    peaks = 0
                
                # More peaks = 1, fewer = 0
                if peaks >= 2:
                    bits.append(1.0)
                else:
                    bits.append(0.0)
                
                bit_idx += 1
            
            return bits if len(bits) >= 70 else []
        except Exception:
            return []
    
    def _decode_full_frame(self, frame_bits):
        """Decode a complete 80-bit LTC frame."""
        try:
            frame = [1 if b > 0.5 else 0 for b in frame_bits]

            def _value(indices):
                val = 0
                for shift, idx in enumerate(indices):
                    if 0 <= idx < len(frame):
                        val |= (frame[idx] & 1) << shift
                return val

            frame_units = _value([0, 1, 2, 3])
            frame_tens = _value([8, 9])
            second_units = _value([16, 17, 18, 19])
            second_tens = _value([24, 25, 26])
            minute_units = _value([32, 33, 34, 35])
            minute_tens = _value([40, 41, 42])
            hour_units = _value([48, 49, 50, 51])
            hour_tens = _value([56, 57])

            ff = frame_units + 10 * frame_tens
            ss = second_units + 10 * second_tens
            mm = minute_units + 10 * minute_tens
            hh = hour_units + 10 * hour_tens

            if ff >= self.frames_per_second or ss >= 60 or mm >= 60 or hh >= 24:
                return None, 0.0

            drop_frame = bool(frame[10] if len(frame) > 10 else 0)
            color_frame = bool(frame[11] if len(frame) > 11 else 0)

            confidence = 0.9
            tc = _TC(hh, mm, ss, ff, confidence)
            tc.drop_frame = drop_frame
            tc.color_frame = color_frame
            return tc, confidence
        except Exception:
            return None, 0.0
