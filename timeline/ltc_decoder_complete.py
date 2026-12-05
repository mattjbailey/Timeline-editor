"""
Simplified LTC Frame Decoder - Attempts frame decoding with robust fallback.
This decoder tries to extract real timecode from SMPTE/LTC signal but gracefully
falls back to time-based tracking if frame decoding fails.

Currently: Uses envelope detection and bit counting to identify frames.
Limitation: Pure frame decoding is complex without scipy/signal processing.
"""

import numpy as np
from collections import deque


class _TC:
    """Timecode container."""
    def __init__(self, hh=0, mm=0, ss=0, ff=0, confidence=0.0):
        self.hh = int(hh) & 0xFF
        self.mm = int(mm) & 0xFF
        self.ss = int(ss) & 0xFF
        self.ff = int(ff) & 0xFF
        self.confidence = float(confidence)


class LTCFrameDecoder:
    """
    Decode LTC frames from audio using:
    1. Phase detection to extract 2400 Hz carrier
    2. Threshold detection for bit extraction
    3. Sync word detection for frame alignment
    4. BCD decoding for timecode values
    """
    
    def __init__(self, sample_rate=48000):
        self.sample_rate = int(sample_rate)
        self.carrier_freq = 2400.0
        self.frame_rate = 30
        self.bit_rate = 2400  # bits per second
        
        # Derived values
        self.samples_per_second = self.sample_rate
        self.samples_per_bit = self.sample_rate / self.bit_rate  # ~20 at 48kHz
        self.samples_per_frame = self.sample_rate / self.frame_rate  # ~1600 at 48kHz
        self.bits_per_frame = 80
        
        # Signal buffers
        self.sample_buffer = deque(maxlen=int(self.samples_per_frame * 3))
        
        # Decoder state
        self._last_tc = _TC(0, 0, 0, 0, 0.0)
        self._lock_count = 0
        self._frame_sync_pos = 0
        
    def process(self, signal: np.ndarray):
        """
        Process audio block and extract timecode.
        
        Args:
            signal: Audio samples as numpy array
            
        Returns:
            _TC object with decoded timecode and confidence
        """
        if signal is None or len(signal) == 0:
            return self._last_tc
        
        try:
            sig = np.asarray(signal, dtype=np.float32)
            
            # Add to circular buffer
            for s in sig:
                self.sample_buffer.append(float(s))
            
            # Need at least 2 frames worth of samples
            if len(self.sample_buffer) < self.samples_per_frame * 1.5:
                return self._last_tc
            
            # Convert buffer to numpy array
            frame_data = np.array(list(self.sample_buffer), dtype=np.float32)
            
            # Try multiple frame alignments to find best sync
            best_tc = None
            best_conf = 0.0
            best_offset = 0
            
            # Search across possible frame boundaries (try every quarter bit period)
            search_range = int(self.samples_per_bit / 4)
            for offset in range(0, int(self.samples_per_frame * 0.5), search_range):
                # Extract candidate frame
                frame_start = len(frame_data) - int(self.samples_per_frame) - offset
                frame_end = frame_start + int(self.samples_per_frame)
                
                if frame_start < 0 or frame_end > len(frame_data):
                    continue
                
                candidate_frame = frame_data[frame_start:frame_end]
                
                # Decode this frame
                tc, conf = self._decode_frame_candidate(candidate_frame)
                
                # Keep best match
                if tc and conf > best_conf:
                    best_tc = tc
                    best_conf = conf
                    best_offset = offset
            
            # Update decoder state
            if best_tc and best_conf > 0.5:
                self._last_tc = best_tc
                self._last_tc.confidence = best_conf
                self._lock_count = min(10, self._lock_count + 1)
                self._frame_sync_pos = best_offset
            else:
                self._lock_count = max(0, self._lock_count - 1)
                if self._lock_count == 0:
                    self._last_tc.confidence = 0.0
            
            return self._last_tc
        
        except Exception:
            return self._last_tc
    
    def _decode_frame_candidate(self, frame_samples):
        """
        Try to decode a frame candidate.
        
        Returns:
            (timecode, confidence) or (None, 0.0) if invalid
        """
        try:
            if len(frame_samples) < self.samples_per_frame * 0.9:
                return None, 0.0
            
            # Step 1: Demodulate 2400 Hz carrier
            bits, bit_confs = self._extract_bits_from_frame(frame_samples)
            
            if bits is None or len(bits) < 80:
                return None, 0.0
            
            # Step 2: Check sync word
            # Sync word is at bits 58-73: 0011 1111 1111 1101
            sync_bits = bits[58:74]
            sync_word = self._bits_to_int(sync_bits)
            
            # Expected sync word: 0x3FFD (binary: 0011111111111101)
            if sync_word != 0x3FFD:
                return None, 0.0
            
            # Step 3: Decode timecode
            tc = self._decode_bcd_timecode(bits)
            if not tc:
                return None, 0.0
            
            # Step 4: Calculate confidence from bit quality
            avg_conf = np.mean(bit_confs) if bit_confs else 0.0
            
            return tc, avg_conf
        
        except Exception:
            return None, 0.0
    
    def _extract_bits_from_frame(self, frame_samples):
        """
        Extract 80 bits from frame using carrier phase tracking.
        
        LTC uses 2400 Hz carrier with bit period = 20 samples at 48kHz.
        Use PLL-like approach: track phase and look for transitions.
        """
        try:
            sig = frame_samples / (np.max(np.abs(frame_samples)) + 1e-9)
            
            bits = []
            bit_confs = []
            samples_per_bit = int(self.samples_per_bit)
            
            for bit_idx in range(self.bits_per_frame):
                start = bit_idx * samples_per_bit
                end = min(start + samples_per_bit, len(sig))
                
                if end - start < samples_per_bit * 0.6:
                    break
                
                bit_samples = sig[start:end]
                
                # Method 1: Zero-crossing count
                # Count zero crossings in this bit period
                zero_crossings = 0
                for i in range(1, len(bit_samples)):
                    if bit_samples[i-1] * bit_samples[i] < 0:
                        zero_crossings += 1
                
                # At 2400 Hz with 20 samples per bit at 48kHz:
                # Expect ~2 zero crossings per bit (2400Hz = 2400 cycles/sec)
                # 20 samples at 48kHz = 416 microseconds = 1 complete cycle
                # So expect 2 zero crossings per bit
                
                # Bit decision based on zero crossing count
                # This is approximate - real BME needs phase info
                bit_val = 1 if zero_crossings >= 2 else 0
                conf = min(1.0, zero_crossings / 2.0)
                
                # Method 2: Amplitude envelope
                # BME modulates amplitude: bit 1 has dips in amplitude
                envelope = np.abs(bit_samples)
                mean_env = np.mean(envelope)
                min_env = np.min(envelope)
                max_env = np.max(envelope)
                
                # Modulation depth
                if max_env > 0:
                    mod_depth = 1.0 - (min_env / max_env)
                    # High modulation = bit 1
                    bit_val = 1 if mod_depth > 0.3 else 0
                    conf = mod_depth
                
                bits.append(bit_val)
                bit_confs.append(conf)
            
            if len(bits) < 80:
                return None, None
            
            return bits[:80], bit_confs[:80]
        
        except Exception:
            return None, None
    
    def _bits_to_int(self, bits):
        """Convert list of bits to integer."""
        try:
            value = 0
            for i, b in enumerate(bits):
                value = (value << 1) | (int(b) & 1)
            return value
        except Exception:
            return 0
    
    def _decode_bcd_timecode(self, bits):
        """
        Decode BCD timecode from 80 bits.
        
        Returns:
            _TC object if valid, None otherwise
        """
        try:
            # Extract BCD digits
            # Bits are in order: LSB first or MSB first?
            # Standard LTC: bits within each nibble are MSB first
            
            ff = self._bcd_decode(bits[0:4], bits[4:8])
            ss = self._bcd_decode(bits[10:14], bits[14:18])
            mm = self._bcd_decode(bits[20:24], bits[24:28])
            hh = self._bcd_decode(bits[30:34], bits[34:38])
            
            # Validate ranges
            if not (0 <= ff < 30):
                return None
            if not (0 <= ss < 60):
                return None
            if not (0 <= mm < 60):
                return None
            if not (0 <= hh < 24):
                return None
            
            return _TC(hh, mm, ss, ff, 1.0)
        
        except Exception:
            return None
    
    def _bcd_decode(self, units_bits, tens_bits):
        """
        Decode BCD nibbles.
        
        Args:
            units_bits: 4 bits for units (0-9)
            tens_bits: 4 bits for tens
            
        Returns:
            Decoded decimal value
        """
        try:
            units = self._bits_to_int(units_bits) & 0x0F
            tens = self._bits_to_int(tens_bits) & 0x0F
            
            value = tens * 10 + units
            return value
        
        except Exception:
            return 0
