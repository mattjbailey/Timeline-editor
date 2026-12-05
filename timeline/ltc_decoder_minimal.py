"""
Minimal LTC Decoder using ctypes to call libltc DLL directly.
Avoids complex struct bindings by using raw memory operations.
"""
import os
import ctypes
import numpy as np
import time
from ctypes import c_int, c_uint, c_float, c_void_p, POINTER, Structure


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
    Minimal LTC decoder using ctypes.
    Does NOT use complex struct bindings.
    """
    
    def __init__(self, sample_rate=48000, force_int16: bool = None):
        self.sample_rate = int(sample_rate) if sample_rate else 48000
        self._frames_read = 0
        self._last_log_ts = 0.0
        self._dll = None
        self._decoder_handle = None
        self._ltc_queue = None
        
        _log(f"ltc: minimal decoder init (sr={self.sample_rate})")
        
        try:
            # Try to load libltc DLL
            dll_path = r"C:\program\build_deps\libltc-install\bin\msys-ltc-11.dll"
            if not os.path.exists(dll_path):
                _log(f"ltc: DLL not found at {dll_path}")
                raise FileNotFoundError(f"libltc DLL not found: {dll_path}")
            
            # Try different loading strategies
            loaded = False
            try:
                # First, try with full path (may work if dependencies are in PATH)
                self._dll = ctypes.CDLL(dll_path)
                loaded = True
                _log(f"ltc: DLL loaded (CDLL) from {dll_path}")
            except Exception as e1:
                _log(f"ltc: CDLL load failed: {e1}")
                try:
                    # Try with RTLD flags to handle dependencies
                    import ctypes.util
                    self._dll = ctypes.CDLL(dll_path, mode=ctypes.RTLD_GLOBAL | ctypes.RTLD_NOW)
                    loaded = True
                    _log(f"ltc: DLL loaded (CDLL+RTLD) from {dll_path}")
                except Exception as e2:
                    _log(f"ltc: CDLL+RTLD load failed: {e2}")
            
            if not loaded:
                _log(f"ltc: Could not load DLL; will use fallback decoder")
                raise RuntimeError("DLL loading failed")
            
            # Define minimal function signatures
            # ltc_decoder_create(int sample_rate, int fps, int flags, int *status)
            # Returns: LTCDecoder* (opaque handle)
            self._dll.ltc_decoder_create.argtypes = [c_int, c_int, c_int, POINTER(c_int)]
            self._dll.ltc_decoder_create.restype = c_void_p
            
            # ltc_decoder_free(LTCDecoder *dec)
            self._dll.ltc_decoder_free.argtypes = [c_void_p]
            self._dll.ltc_decoder_free.restype = None
            
            # ltc_decoder_write(LTCDecoder *dec, const uint8_t *data, size_t len, int *status)
            self._dll.ltc_decoder_write.argtypes = [c_void_p, POINTER(ctypes.c_uint8), ctypes.c_size_t, POINTER(c_int)]
            self._dll.ltc_decoder_write.restype = None
            
            # ltc_decoder_read(LTCDecoder *dec, LTCFrame *frame, int *status)
            # We'll just read into raw bytes and parse manually
            self._dll.ltc_decoder_read.argtypes = [c_void_p, ctypes.c_char_p, POINTER(c_int)]
            self._dll.ltc_decoder_read.restype = c_int
            
            # Create decoder: 48kHz, 30fps, flags=0
            status = c_int(0)
            self._decoder_handle = self._dll.ltc_decoder_create(
                self.sample_rate,  # sample_rate
                30,                # fps
                0,                 # flags
                ctypes.byref(status)
            )
            
            if not self._decoder_handle:
                _log(f"ltc: decoder_create failed (status={status.value})")
                raise RuntimeError(f"ltc_decoder_create failed: {status.value}")
            
            _log(f"ltc: decoder handle created: {self._decoder_handle}")
            
        except Exception as e:
            _log(f"ltc: minimal decoder init failed: {e}")
            import traceback
            _log(traceback.format_exc())
            self._dll = None
            self._decoder_handle = None

    def process(self, signal: np.ndarray):
        """
        Process audio block and return decoded timecode.
        """
        if not self._decoder_handle or not self._dll:
            return None
        
        if signal is None or signal.size == 0:
            return None
        
        try:
            sig = np.asarray(signal, dtype=np.float32)
            
            # Convert float32 to uint8 for libltc (normalize to 0-255)
            # LTC expects audio samples as 8-bit unsigned values
            normalized = ((sig + 1.0) * 127.5).clip(0, 255).astype(np.uint8)
            
            # Write to decoder
            status = c_int(0)
            data_ptr = normalized.ctypes.data_as(POINTER(ctypes.c_uint8))
            self._dll.ltc_decoder_write(
                self._decoder_handle,
                data_ptr,
                len(normalized),
                ctypes.byref(status)
            )
            
            # Try to read decoded frame
            frame_buf = ctypes.create_string_buffer(10)  # LTC frame is 10 bytes
            status.value = 0
            has_frame = self._dll.ltc_decoder_read(
                self._decoder_handle,
                frame_buf,
                ctypes.byref(status)
            )
            
            # Log periodically
            now = time.time()
            rms = float(np.sqrt(np.mean(sig * sig))) if sig.size else 0.0
            peak = float(np.max(np.abs(sig))) if sig.size else 0.0
            if now - self._last_log_ts > 0.5:
                self._last_log_ts = now
                db = -120.0 if rms <= 1e-9 else 20.0 * float(np.log10(rms))
                dbp = -120.0 if peak <= 1e-9 else 20.0 * float(np.log10(peak))
                _log(f"ltc: has_frame={has_frame} status={status.value} rms={db:.1f}dB peak={dbp:.1f}dB")
            
            if has_frame:
                self._frames_read += 1
                # Parse frame bytes to extract timecode
                # LTC frame format (10 bytes, 80 bits):
                # Bits 0-3:    frame units
                # Bits 4-7:    frame tens
                # Bits 8-11:   second units
                # Bits 12-15:  second tens
                # Bits 16-19:  minute units
                # Bits 20-23:  minute tens
                # Bits 24-27:  hour units
                # Bits 28-31:  hour tens
                # Bits 32-79:  flags and parity
                try:
                    frame_bytes = frame_buf.raw
                    if len(frame_bytes) >= 10:
                        # Extract nibbles from first 4 bytes
                        b0, b1, b2, b3 = frame_bytes[0], frame_bytes[1], frame_bytes[2], frame_bytes[3]
                        
                        # Each byte contains 2 nibbles (4-bit values)
                        ff_units = (b0 >> 0) & 0x0F
                        ff_tens = (b0 >> 4) & 0x0F
                        ss_units = (b1 >> 0) & 0x0F
                        ss_tens = (b1 >> 4) & 0x0F
                        mm_units = (b2 >> 0) & 0x0F
                        mm_tens = (b2 >> 4) & 0x0F
                        hh_units = (b3 >> 0) & 0x0F
                        hh_tens = (b3 >> 4) & 0x0F
                        
                        ff = ff_units + ff_tens * 10
                        ss = ss_units + ss_tens * 10
                        mm = mm_units + mm_tens * 10
                        hh = hh_units + hh_tens * 10
                        
                        _log(f"ltc: decoded frame #{self._frames_read}: {hh:02}:{mm:02}:{ss:02}:{ff:02}")
                        return _TC(hh, mm, ss, ff, confidence=1.0)
                except Exception as e:
                    _log(f"ltc: frame parse error: {e}")
            
            # No frame yet
            return _TC(0, 0, 0, 0, confidence=0.0)
            
        except Exception as e:
            _log(f"ltc: process error: {e}")
            import traceback
            _log(traceback.format_exc())
            return None
    
    def __del__(self):
        """Clean up decoder on destruction."""
        if self._decoder_handle and self._dll:
            try:
                self._dll.ltc_decoder_free(self._decoder_handle)
                _log(f"ltc: decoder freed")
            except Exception:
                pass
