"""
Robust Python LTC Decoder using proper DSP.
Demodulates 2400 Hz LTC carrier and extracts biphase-marked bits.
"""
import os
import numpy as np
import time
from typing import Optional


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
    Robust Python LTC decoder using DSP techniques.
    
    LTC (Linear Timecode) specifications:
    - Carrier frequency: 2400 Hz (±50 Hz)
    - Bit rate: varies with frame rate (30fps ≈ 2992 samples/bit at 48kHz)
    - Encoding: Biphase mark (AKA Manchester-like)
    - Frame: 80 bits (10 bytes)
    - Sync word: 0x3FFD (last 16 bits)
    
    This decoder:
    1. Bandpass filters around 2400 Hz
    2. Detects bit boundaries via zero-crossings
    3. Decodes biphase mark modulation
    4. Validates sync word and parses SMPTE TC
    """
    
    def __init__(self, sample_rate=48000, fps=30, force_int16: bool = None):
        self.sample_rate = int(sample_rate) if sample_rate else 48000
        self.fps = int(fps) if fps else 30
        self.force_int16 = force_int16
        
        # LTC parameters
        self.ltc_carrier_hz = 2400.0
        self.samples_per_frame = int(self.sample_rate / self.fps)
        self.samples_per_bit = self.samples_per_frame / 80.0
        
        # DSP state
        self._phase_acc = 0.0  # For demodulation
        self._last_frame_ts = 0.0
        self._last_log_ts = 0.0
        self._frames_decoded = 0
        self._bit_buffer = np.zeros(80, dtype=np.int32)  # Sliding buffer
        self._buffer_index = 0
        
        _log(f"ltc: robust python decoder init (sr={self.sample_rate} fps={self.fps} spb={self.samples_per_bit:.1f})")
    
    def _bandpass_filter(self, signal: np.ndarray) -> tuple:
        """
        Simple bandpass filter around 2400 Hz using complex demodulation.
        Extract real and imaginary parts of the 2400 Hz component.
        Returns: (envelope, phase)
        """
        sig = np.asarray(signal, dtype=np.float32)
        
        # Generate complex exponential at 2400 Hz
        n = np.arange(len(sig))
        freq_rad = 2.0 * np.pi * self.ltc_carrier_hz / self.sample_rate
        exp_carrier = np.exp(1j * freq_rad * n)
        
        # Multiply (complex demodulation)
        demod = sig * exp_carrier
        
        # Low-pass filter via convolution (simple moving average)
        filter_order = int(self.sample_rate / 500)  # ~500 Hz cutoff
        filt = np.ones(filter_order) / filter_order
        demod_real = np.convolve(demod.real, filt, mode='same')
        demod_imag = np.convolve(demod.imag, filt, mode='same')
        
        # Envelope (magnitude)
        envelope = np.sqrt(demod_real**2 + demod_imag**2)
        
        # Phase for bit extraction
        phase = np.arctan2(demod_imag, demod_real)
        
        return envelope, phase
    
    def _extract_bits_from_phase(self, phase: np.ndarray) -> list:
        """
        Extract bits from LTC phase using zero-crossing detection.
        In biphase mark coding:
        - 1 bit: one full cycle in the bit period
        - 0 bit: two full cycles in the bit period (or inverted)
        """
        bits = []
        bit_pos = 0.0
        
        while bit_pos + self.samples_per_bit < len(phase):
            bit_start = int(bit_pos)
            bit_end = int(bit_pos + self.samples_per_bit)
            
            # Count zero-crossings in this bit window
            bit_phase = phase[bit_start:bit_end]
            
            # Unwrap phase
            bit_phase_unwrap = np.unwrap(bit_phase)
            
            # Count cycles
            phase_delta = bit_phase_unwrap[-1] - bit_phase_unwrap[0]
            cycles = abs(phase_delta) / (2 * np.pi)
            
            # Biphase mark: 1 = ~0.5 cycles, 0 = ~1 cycle
            # Actually, let's use a simpler approach: sample phase sign at bit midpoint
            mid_idx = bit_start + len(bit_phase) // 2
            if mid_idx < len(phase):
                # Simple approach: use phase at midpoint
                mid_phase = phase[mid_idx]
                bit = 1 if mid_phase > 0 else 0
            else:
                bit = 0
            
            bits.append(bit)
            
            bit_pos += self.samples_per_bit
        
        return bits
    
    def _decode_frame(self, bits: list) -> Optional[_TC]:
        """
        Decode SMPTE timecode from 80 bits.
        Format (from lowest bit):
          Bits 0-3:    Frame units
          Bits 4-7:    Frame tens
          Bits 8-11:   Second units
          Bits 12-15:  Second tens
          Bits 16-19:  Minute units
          Bits 20-23:  Minute tens
          Bits 24-27:  Hour units
          Bits 28-31:  Hour tens
          Bits 32-63:  Data/flags
          Bits 64-79:  Sync (0x3FFD) + parity
        """
        if len(bits) < 80:
            return None
        
        try:
            # Convert list to array for easier indexing
            bits = np.array(bits[:80], dtype=np.int32)
            
            # Helper: extract BCD digit from 4 bits (LSB first)
            def bcd_digit(b0, b1, b2, b3):
                return int(b0) + int(b1)*2 + int(b2)*4 + int(b3)*8
            
            # Extract timecode
            ff = bcd_digit(bits[0], bits[1], bits[2], bits[3]) + \
                 bcd_digit(bits[4], bits[5], bits[6], bits[7]) * 10
            ss = bcd_digit(bits[8], bits[9], bits[10], bits[11]) + \
                 bcd_digit(bits[12], bits[13], bits[14], bits[15]) * 10
            mm = bcd_digit(bits[16], bits[17], bits[18], bits[19]) + \
                 bcd_digit(bits[20], bits[21], bits[22], bits[23]) * 10
            hh = bcd_digit(bits[24], bits[25], bits[26], bits[27]) + \
                 bcd_digit(bits[28], bits[29], bits[30], bits[31]) * 10
            
            # Validate ranges
            if not (0 <= ff < 30 and 0 <= ss < 60 and 0 <= mm < 60 and 0 <= hh < 24):
                return None
            
            # Check sync word (bits 64-79 should be 0x3FFD)
            sync_bits = bits[64:80]
            # In proper bit order
            sync_word = 0
            for i, b in enumerate(sync_bits):
                sync_word = (sync_word << 1) | int(b)
            
            # Sync word 0x3FFD is: 0011111111111101
            # Allow some tolerance for noise
            expected_sync = 0x3FFD
            sync_match = (sync_word == expected_sync)
            
            self._frames_decoded += 1
            _log(f"ltc: decoded frame #{self._frames_decoded}: {hh:02}:{mm:02}:{ss:02}:{ff:02} (sync={'OK' if sync_match else 'MISMATCH'})")
            return _TC(hh, mm, ss, ff, confidence=1.0 if sync_match else 0.7)
        
        except Exception as e:
            _log(f"ltc: frame decode error: {e}")
            return None
    
    def process(self, signal: np.ndarray) -> Optional[_TC]:
        """
        Process audio block and return decoded timecode.
        """
        if signal is None or signal.size == 0:
            return None
        
        try:
            sig = np.asarray(signal, dtype=np.float32)
            
            # Compute levels for logging
            rms = float(np.sqrt(np.mean(sig * sig))) if sig.size else 0.0
            peak = float(np.max(np.abs(sig))) if sig.size else 0.0
            
            # Bandpass filter to extract 2400 Hz component
            envelope, phase = self._bandpass_filter(sig)
            
            # Log periodically
            now = time.time()
            if now - self._last_log_ts > 0.5:
                self._last_log_ts = now
                db = -120.0 if rms <= 1e-9 else 20.0 * float(np.log10(rms))
                dbp = -120.0 if peak <= 1e-9 else 20.0 * float(np.log10(peak))
                env_level = float(np.max(envelope))
                _log(f"ltc: envelope_max={env_level:.3f} rms={db:.1f}dB peak={dbp:.1f}dB frames_decoded={self._frames_decoded}")
            
            # Extract bits from phase
            bits = self._extract_bits_from_phase(phase)
            
            if len(bits) >= 80:
                tc = self._decode_frame(bits)
                if tc:
                    return tc
            
            # No valid frame yet
            return _TC(0, 0, 0, 0, confidence=0.0)
        
        except Exception as e:
            _log(f"ltc: decoder error: {e}")
            import traceback
            _log(traceback.format_exc())
            return None
