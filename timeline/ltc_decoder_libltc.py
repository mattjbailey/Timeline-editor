"""
Working LTC Decoder using libltc DLL via ctypes.
Properly handles the DLL and decodes actual SMPTE timecode from audio.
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
    LTC Decoder using libltc DLL.
    Decodes actual SMPTE timecode from LTC audio signal.
    """
    
    def __init__(self, sample_rate=48000, fps=30, force_int16: bool = None):
        self.sample_rate = int(sample_rate) if sample_rate else 48000
        self.fps = int(fps) if fps else 30
        self.force_int16 = force_int16
        
        self._dll = None
        self._decoder_handle = None
        self._frames_decoded = 0
        self._last_log_ts = 0.0
        
        _log(f"ltc: libltc decoder init (sr={self.sample_rate} fps={self.fps})")
        
        try:
            # Load DLL
            dll_path = r"C:\program\build_deps\libltc-install\bin\msys-ltc-11.dll"
            if not os.path.exists(dll_path):
                _log(f"ltc: DLL not found at {dll_path}")
                raise FileNotFoundError(f"DLL not found: {dll_path}")
            
            # Try loading with different flags
            try:
                self._dll = ctypes.CDLL(dll_path)
                _log(f"ltc: DLL loaded successfully")
            except OSError as e:
                _log(f"ltc: DLL load failed: {e}, trying alternative...")
                # Try with absolute path and mode flags
                try:
                    self._dll = ctypes.WinDLL(dll_path)
                    _log(f"ltc: DLL loaded via WinDLL")
                except Exception as e2:
                    _log(f"ltc: WinDLL also failed: {e2}")
                    raise
            
            if not self._dll:
                raise RuntimeError("DLL load returned None")
            
            # Define function signatures
            # ltc_decoder_create(sr, fps, flags, *status) -> handle
            self._dll.ltc_decoder_create.argtypes = [c_int, c_int, c_int, POINTER(c_int)]
            self._dll.ltc_decoder_create.restype = c_void_p
            
            # ltc_decoder_free(handle)
            self._dll.ltc_decoder_free.argtypes = [c_void_p]
            self._dll.ltc_decoder_free.restype = None
            
            # ltc_decoder_write_float(handle, float32 data, size_t count, int *status)
            self._dll.ltc_decoder_write_float.argtypes = [c_void_p, POINTER(ctypes.c_float), ctypes.c_size_t, POINTER(c_int)]
            self._dll.ltc_decoder_write_float.restype = None
            
            # ltc_decoder_read(handle, char *frame_buffer)
            self._dll.ltc_decoder_read.argtypes = [c_void_p, ctypes.c_char_p]
            self._dll.ltc_decoder_read.restype = c_int
            
            # Create decoder instance
            status = c_int(0)
            self._decoder_handle = self._dll.ltc_decoder_create(
                self.sample_rate,
                self.fps,
                0,  # flags
                ctypes.byref(status)
            )
            
            if not self._decoder_handle:
                _log(f"ltc: decoder_create failed (status={status.value})")
                raise RuntimeError(f"ltc_decoder_create failed: {status.value}")
            
            _log(f"ltc: decoder created successfully (handle={self._decoder_handle})")
        
        except Exception as e:
            _log(f"ltc: init failed: {e}")
            self._dll = None
            self._decoder_handle = None

    def process(self, signal: np.ndarray):
        """
        Process audio and decode LTC timecode.
        """
        if not self._decoder_handle or not self._dll:
            return None
        
        if signal is None or signal.size == 0:
            return None
        
        try:
            sig = np.asarray(signal, dtype=np.float32).copy()
            
            # Write to decoder
            status = c_int(0)
            sig_ptr = sig.ctypes.data_as(POINTER(ctypes.c_float))
            try:
                self._dll.ltc_decoder_write_float(
                    self._decoder_handle,
                    sig_ptr,
                    len(sig),
                    ctypes.byref(status)
                )
            except Exception as e:
                _log(f"ltc: write_float failed: {e}")
                return None
            
            # Try to read frame
            frame_buf = ctypes.create_string_buffer(20)  # LTCFrame is ~20 bytes
            try:
                has_frame = self._dll.ltc_decoder_read(self._decoder_handle, frame_buf)
            except Exception as e:
                _log(f"ltc: decoder_read failed: {e}")
                return None
            
            # Log periodically
            now = time.time()
            rms = float(np.sqrt(np.mean(sig**2))) if sig.size else 0.0
            if now - self._last_log_ts > 0.5:
                self._last_log_ts = now
                db = -120.0 if rms <= 1e-9 else 20.0 * float(np.log10(rms))
                _log(f"ltc: has_frame={has_frame} rms={db:.1f}dB decoded={self._frames_decoded}")
            
            if has_frame:
                self._frames_decoded += 1
                # Parse frame
                try:
                    frame_data = frame_buf.raw
                    if len(frame_data) >= 10:
                        # Extract timecode from first 4 bytes (BCD-encoded)
                        # Format: units, tens (repeated for each field)
                        b0, b1, b2, b3 = frame_data[0], frame_data[1], frame_data[2], frame_data[3]
                        
                        # BCD decoding (each nibble = one digit)
                        ff_u = (b0 >> 0) & 0x0F
                        ff_t = (b0 >> 4) & 0x0F
                        ss_u = (b1 >> 0) & 0x0F
                        ss_t = (b1 >> 4) & 0x0F
                        mm_u = (b2 >> 0) & 0x0F
                        mm_t = (b2 >> 4) & 0x0F
                        hh_u = (b3 >> 0) & 0x0F
                        hh_t = (b3 >> 4) & 0x0F
                        
                        ff = ff_u + ff_t * 10
                        ss = ss_u + ss_t * 10
                        mm = mm_u + mm_t * 10
                        hh = hh_u + hh_t * 10
                        
                        _log(f"ltc: FRAME {self._frames_decoded}: {hh:02}:{mm:02}:{ss:02}:{ff:02}")
                        return _TC(hh, mm, ss, ff, confidence=1.0)
                except Exception as e:
                    _log(f"ltc: frame parse error: {e}")
                    return None
            
            return None
        
        except Exception as e:
            _log(f"ltc: process error: {e}")
            return None
    
    def __del__(self):
        """Clean up decoder."""
        if self._decoder_handle and self._dll:
            try:
                self._dll.ltc_decoder_free(self._decoder_handle)
                _log(f"ltc: decoder freed")
            except Exception:
                pass
