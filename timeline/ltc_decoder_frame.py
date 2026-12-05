"""
LTC Frame Decoder - Decodes actual LTC timecode from audio signal.
Extracts the 80-bit LTC frame and decodes BCD timecode values.
Pure Python implementation - no external dependencies.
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


class LTCDecoder:
    """
    Decode actual LTC frames from audio signal.
    
    LTC Frame Structure:
    - Carrier: 2400 Hz subcarrier
    - Encoding: Biphase mark encoding (BME)
    - Frame: 80 bits = 10 bytes
    - Bit rate: 2400 bits/second = 30 frames/second (at 30fps)
    - Sync word: 0011 1111 1111 1101 (0x3FFD)
    
    Frame Bits 0-79:
    0-3:     Frame units (0-9) - BCD
    4-7:     Frame tens (0-3) - BCD  
    8:       Drop frame flag
    9:       Color frame flag
    10-13:   Second units (0-9) - BCD
    14-17:   Second tens (0-6) - BCD
    18:      Polarity bit
    19:      Binary group 1
    20-23:   Minute units (0-9) - BCD
    24-27:   Minute tens (0-6) - BCD
    28:      Polarity bit
    29:      Binary group 2
    30-33:   Hour units (0-9) - BCD
    34-37:   Hour tens (0-2) - BCD
    38:      Polarity bit
    39:      Binary group 3
    40-57:   Binary group 4-8 (reserved)
    58-61:   Sync word bit 0-3 (0011)
    62-65:   Sync word bit 4-7 (1111)
    66-69:   Sync word bit 8-11 (1111)
    70-73:   Sync word bit 12-15 (1101)
    74-79:   Reserved
    """
    
    def __init__(self, sample_rate=48000, carrier_freq=2400):
        self.sample_rate = int(sample_rate) if sample_rate else 48000
        self.carrier_freq = float(carrier_freq)
        self.bit_rate = 2400  # bits per second
        self.fps = 30  # frames per second
        self.samples_per_bit = self.sample_rate / self.bit_rate  # ~20 samples/bit at 48kHz
        self.samples_per_frame = self.sample_rate / self.fps  # ~1600 samples/frame at 48kHz
        
        # Signal processing buffers
        self._signal_buffer = deque(maxlen=int(self.samples_per_frame * 2))  # 2 frames worth
        self._bit_confidence = deque(maxlen=80)  # Track bit extraction confidence
        self._last_tc = None
        self._lock_count = 0
        self._no_lock_count = 0
        
    def process(self, signal: np.ndarray):
        """
        Process audio chunk and extract LTC timecode.
        
        Returns:
            _TC object with decoded timecode and confidence, or None if frame invalid
        """
        if signal is None or len(signal) == 0:
            return self._last_tc or _TC(0, 0, 0, 0, 0.0)
        
        try:
            sig = np.asarray(signal, dtype=np.float32)
            
            # Add to buffer
            for sample in sig:
                self._signal_buffer.append(float(sample))
            
            # Only try to decode when we have enough samples for a frame
            if len(self._signal_buffer) < self.samples_per_frame * 1.5:
                return self._last_tc or _TC(0, 0, 0, 0, 0.0)
            
            # Try to decode frame from multiple positions to find best sync
            frame_samples_list = list(self._signal_buffer)
            frame_samples = np.array(frame_samples_list[-int(self.samples_per_frame * 1.2):], dtype=np.float32)
            
            best_tc = None
            best_score = 0.0
            
            # Try different frame alignments to find sync
            for offset in range(0, int(self.samples_per_frame * 0.2), int(self.samples_per_bit)):
                test_frame = frame_samples[offset:offset + int(self.samples_per_frame)]
                if len(test_frame) < self.samples_per_frame * 0.95:
                    continue
                
                bits, bit_confs = self._extract_bits(test_frame)
                if bits is None or len(bits) < 80:
                    continue
                
                # Check sync word
                sync_bits = [bits[58], bits[62], bits[66], bits[70]]
                sync_val = (sync_bits[0] << 3) | (sync_bits[1] << 2) | (sync_bits[2] << 1) | sync_bits[3]
                
                # Valid sync word is 0b1101 (0xD)
                if sync_val == 0b1101:
                    tc = self._decode_frame(bits)
                    if tc:
                        # Score based on sync word certainty and bit confidence
                        score = np.mean(bit_confs) if bit_confs else 0.0
                        if score > best_score:
                            best_score = score
                            best_tc = tc
            
            if best_tc:
                self._last_tc = best_tc
                self._lock_count += 1
                self._no_lock_count = 0
                conf = min(1.0, self._lock_count / 3.0)  # Reach full confidence after 3 good frames
                self._last_tc.confidence = conf
                return self._last_tc
            
            # No valid frame found
            self._no_lock_count += 1
            self._lock_count = max(0, self._lock_count - 1)
            
            if self._last_tc:
                self._last_tc.confidence = max(0.0, self._lock_count / 5.0)
                return self._last_tc
            
            return _TC(0, 0, 0, 0, 0.0)
        
        except Exception:
            return self._last_tc or _TC(0, 0, 0, 0, 0.0)
    
    def _extract_bits(self, frame_samples):
        """
        Extract 80 bits from LTC frame by detecting zero-crossings.
        
        LTC uses Biphase Mark Encoding (BME) on 2400 Hz carrier:
        - Bit 0: one zero-crossing in the bit period
        - Bit 1: two zero-crossings in the bit period
        """
        try:
            sig = np.asarray(frame_samples, dtype=np.float32)
            if len(sig) < 100:
                return None, None
            
            # Find zero crossings
            zero_crossings = []
            for i in range(1, len(sig)):
                if sig[i-1] * sig[i] < 0:  # Sign change = zero crossing
                    # Linear interpolation to find exact crossing
                    t = i - sig[i] / (sig[i] - sig[i-1])
                    zero_crossings.append(t)
            
            if len(zero_crossings) < 160:  # Should have ~160 crossings for 80 bits
                return None, None
            
            # Extract bits from zero crossings
            samples_per_bit = self.samples_per_bit
            bits = []
            bit_confs = []
            
            for bit_idx in range(80):
                start_sample = bit_idx * samples_per_bit
                end_sample = start_sample + samples_per_bit
                
                # Count zero crossings in this bit period
                crossings_in_bit = sum(1 for zc in zero_crossings 
                                      if start_sample <= zc < end_sample)
                
                # BME: 1 crossing = bit 0, 2+ crossings = bit 1
                bit_val = 1 if crossings_in_bit >= 2 else 0
                
                # Confidence based on crossing count (closer to expected = higher conf)
                expected = 2 if bit_val else 1
                conf = 1.0 - abs(crossings_in_bit - expected) * 0.1
                conf = max(0.0, min(1.0, conf))
                
                bits.append(bit_val)
                bit_confs.append(conf)
            
            avg_conf = np.mean(bit_confs) if bit_confs else 0.0
            return bits, bit_confs
        
        except Exception:
            return None, None
    
    def _decode_frame(self, bits):
        """
        Decode BCD timecode from 80-bit LTC frame.
        """
        try:
            # Extract BCD digits
            ff_units = bits[0] | (bits[1] << 1) | (bits[2] << 2) | (bits[3] << 3)
            ff_tens = bits[4] | (bits[5] << 1) | (bits[6] << 2) | (bits[7] << 3)
            
            ss_units = bits[10] | (bits[11] << 1) | (bits[12] << 2) | (bits[13] << 3)
            ss_tens = bits[14] | (bits[15] << 1) | (bits[16] << 2) | (bits[17] << 3)
            
            mm_units = bits[20] | (bits[21] << 1) | (bits[22] << 2) | (bits[23] << 3)
            mm_tens = bits[24] | (bits[25] << 1) | (bits[26] << 2) | (bits[27] << 3)
            
            hh_units = bits[30] | (bits[31] << 1) | (bits[32] << 2) | (bits[33] << 3)
            hh_tens = bits[34] | (bits[35] << 1) | (bits[36] << 2) | (bits[37] << 3)
            
            # Convert BCD to decimal
            ff = ff_tens * 10 + ff_units
            ss = ss_tens * 10 + ss_units
            mm = mm_tens * 10 + mm_units
            hh = hh_tens * 10 + hh_units
            
            # Validate ranges
            if not (0 <= ff < 30 and 0 <= ss < 60 and 0 <= mm < 60 and 0 <= hh < 24):
                return None
            
            return _TC(hh, mm, ss, ff, 1.0)
        
        except Exception:
            return None
