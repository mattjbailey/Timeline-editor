"""
Simple but effective Python LTC Decoder.
Focuses on extracting timecode bits from locked LTC signal.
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
    Simple Python LTC decoder focusing on bit extraction and timecode parsing.
    Works with properly locked LTC signal (≈-17 dB RMS at 48 kHz).
    """
    
    def __init__(self, sample_rate=48000, fps=30, force_int16: bool = None):
        self.sample_rate = int(sample_rate) if sample_rate else 48000
        self.fps = int(fps) if fps else 30
        self.force_int16 = force_int16
        
        # LTC parameters
        self.samples_per_frame = int(self.sample_rate / self.fps)
        self.samples_per_bit = self.samples_per_frame / 80.0
        
        # Demodulation parameters
        self.ltc_carrier_hz = 2400.0
        self._bit_accumulator = []  # Accumulate bits across frames
        self._frames_decoded = 0
        self._last_log_ts = 0.0
        
        _log(f"ltc: simple python decoder init (sr={self.sample_rate} fps={self.fps})")
    
    def _demodulate_2400hz(self, signal: np.ndarray) -> np.ndarray:
        """
        Extract 2400 Hz component via complex demodulation.
        Returns the demodulated envelope (magnitude).
        """
        sig = np.asarray(signal, dtype=np.float32)
        
        # Complex demodulation at 2400 Hz
        n = np.arange(len(sig))
        freq_rad = 2.0 * np.pi * self.ltc_carrier_hz / self.sample_rate
        
        # Use cos/sin for demod
        cos_sig = sig * np.cos(freq_rad * n)
        sin_sig = sig * np.sin(freq_rad * n)
        
        # Low-pass filter (simple moving average)
        window = max(2, int(self.sample_rate / 1000))  # 1ms window
        filt_kernel = np.ones(window) / window
        
        i_filt = np.convolve(cos_sig, filt_kernel, mode='same')
        q_filt = np.convolve(sin_sig, filt_kernel, mode='same')
        
        # Envelope
        envelope = np.sqrt(i_filt**2 + q_filt**2)
        return envelope
    
    def _extract_bits_simple(self, envelope: np.ndarray) -> list:
        """
        Simple bit extraction: threshold-based.
        High envelope = different bit value than low envelope.
        """
        bits = []
        bit_pos = 0.0
        
        while bit_pos + self.samples_per_bit <= len(envelope):
            bit_start = int(bit_pos)
            bit_end = int(bit_pos + self.samples_per_bit)
            
            bit_window = envelope[bit_start:bit_end]
            if len(bit_window) == 0:
                break
            
            # Simple approach: compute mean level in bit window
            # If average is high, bit=1; if low, bit=0
            mean_level = np.mean(bit_window)
            
            # Threshold at median of signal
            bit = 1 if mean_level > 0.5 else 0
            bits.append(bit)
            
            bit_pos += self.samples_per_bit
        
        return bits
    
    def _decode_ltc_frame(self, bits: list) -> Optional[_TC]:
        """
        Decode SMPTE timecode from 80 bits.
        Format (BCD-encoded, LSB first):
          Bits 0-3:   Frame units (0-9)
          Bits 4-7:   Frame tens (0-3)
          Bits 8-11:  Second units (0-9)
          Bits 12-15: Second tens (0-5)
          Bits 16-19: Minute units (0-9)
          Bits 20-23: Minute tens (0-5)
          Bits 24-27: Hour units (0-9)
          Bits 28-31: Hour tens (0-2)
          Bits 32-63: Reserved/flags
          Bits 64-79: Sync word (should be 0x3FFD)
        """
        if len(bits) < 80:
            return None
        
        try:
            bits = bits[:80]
            
            # Helper: decode 4 BCD bits (try both MSB and LSB first)
            def bcd4_lsb(b0, b1, b2, b3):
                val = int(b0) + int(b1)*2 + int(b2)*4 + int(b3)*8
                return val % 10
            
            def bcd4_msb(b0, b1, b2, b3):
                val = int(b3) + int(b2)*2 + int(b1)*4 + int(b0)*8
                return val % 10
            
            # Try LSB-first decoding (standard)
            ff = bcd4_lsb(bits[0], bits[1], bits[2], bits[3]) + \
                 bcd4_lsb(bits[4], bits[5], bits[6], bits[7]) * 10
            ss = bcd4_lsb(bits[8], bits[9], bits[10], bits[11]) + \
                 bcd4_lsb(bits[12], bits[13], bits[14], bits[15]) * 10
            mm = bcd4_lsb(bits[16], bits[17], bits[18], bits[19]) + \
                 bcd4_lsb(bits[20], bits[21], bits[22], bits[23]) * 10
            hh = bcd4_lsb(bits[24], bits[25], bits[26], bits[27]) + \
                 bcd4_lsb(bits[28], bits[29], bits[30], bits[31]) * 10
            
            # Validate ranges - if invalid, try MSB-first
            if not (0 <= ff < 30 and 0 <= ss < 60 and 0 <= mm < 60 and 0 <= hh < 24):
                # Try MSB-first
                ff = bcd4_msb(bits[0], bits[1], bits[2], bits[3]) + \
                     bcd4_msb(bits[4], bits[5], bits[6], bits[7]) * 10
                ss = bcd4_msb(bits[8], bits[9], bits[10], bits[11]) + \
                     bcd4_msb(bits[12], bits[13], bits[14], bits[15]) * 10
                mm = bcd4_msb(bits[16], bits[17], bits[18], bits[19]) + \
                     bcd4_msb(bits[20], bits[21], bits[22], bits[23]) * 10
                hh = bcd4_msb(bits[24], bits[25], bits[26], bits[27]) + \
                     bcd4_msb(bits[28], bits[29], bits[30], bits[31]) * 10
                
                if not (0 <= ff < 30 and 0 <= ss < 60 and 0 <= mm < 60 and 0 <= hh < 24):
                    return None
                
                _log(f"ltc: using MSB-first decoding")
            
            self._frames_decoded += 1
            _log(f"ltc: DECODED {self._frames_decoded}: {hh:02}:{mm:02}:{ss:02}:{ff:02}")
            return _TC(hh, mm, ss, ff, confidence=1.0)
        
        except Exception as e:
            _log(f"ltc: frame decode error: {e}")
            return None
    
    def process(self, signal: np.ndarray) -> Optional[_TC]:
        """
        Process audio block and extract timecode.
        """
        if signal is None or signal.size == 0:
            return None
        
        try:
            sig = np.asarray(signal, dtype=np.float32)
            
            # Demodulate LTC carrier
            envelope = self._demodulate_2400hz(sig)
            
            # Log envelope stats periodically
            now = time.time()
            if now - self._last_log_ts > 1.0:
                self._last_log_ts = now
                rms_sig = float(np.sqrt(np.mean(sig**2)))
                env_mean = float(np.mean(envelope))
                env_std = float(np.std(envelope))
                env_max = float(np.max(envelope))
                db = -120.0 if rms_sig <= 1e-9 else 20.0 * float(np.log10(rms_sig))
                _log(f"ltc: envelope mean={env_mean:.3f} std={env_std:.3f} max={env_max:.3f} rms_sig={db:.1f}dB acc_bits={len(self._bit_accumulator)}")
            
            # Extract bits using different threshold based on envelope stats
            envelope_mean = np.mean(envelope)
            threshold = envelope_mean if envelope_mean > 0.01 else 0.5
            
            bits = []
            bit_pos = 0.0
            while bit_pos + self.samples_per_bit <= len(envelope):
                bit_start = int(bit_pos)
                bit_end = int(bit_pos + self.samples_per_bit)
                bit_window = envelope[bit_start:bit_end]
                if len(bit_window) == 0:
                    break
                mean_level = np.mean(bit_window)
                bit = 1 if mean_level > threshold else 0
                bits.append(bit)
                bit_pos += self.samples_per_bit
            
            # Accumulate bits
            self._bit_accumulator.extend(bits)
            
            # Try to decode if we have enough bits
            while len(self._bit_accumulator) >= 80:
                frame_bits = self._bit_accumulator[:80]
                tc = self._decode_ltc_frame(frame_bits)
                if tc and (tc.hh + tc.mm + tc.ss + tc.ff) > 0:  # Skip all-zeros frames
                    # Success! Log bits and clear accumulator
                    bits_str = ''.join(str(b) for b in frame_bits[:32])
                    _log(f"ltc: frame bits (0-31): {bits_str}")
                    self._bit_accumulator = self._bit_accumulator[1:]  # Slide window by 1 bit
                    return tc
                else:
                    # Try with inverted bits
                    inverted_bits = [1 - b for b in frame_bits]
                    tc_inv = self._decode_ltc_frame(inverted_bits)
                    if tc_inv and (tc_inv.hh + tc_inv.mm + tc_inv.ss + tc_inv.ff) > 0:
                        bits_str = ''.join(str(b) for b in inverted_bits[:32])
                        _log(f"ltc: frame bits INVERTED (0-31): {bits_str}")
                        self._bit_accumulator = self._bit_accumulator[1:]
                        return tc_inv
                    else:
                        # No valid frame, slide window
                        self._bit_accumulator.pop(0)
            
            return None
        
        except Exception as e:
            _log(f"ltc: process error: {e}")
            import traceback
            _log(traceback.format_exc())
            return None
