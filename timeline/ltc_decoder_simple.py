"""
Simplified LTC decoder using libltc via ctypes.
Avoids complex struct issues by using byte-level frame extraction.
"""
import os
import ctypes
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
    Minimal, robust LTC decoder.
    Uses libltc DLL for actual decoding; handles frame extraction locally.
    """

    def __init__(self, sample_rate=48000, force_int16: bool = None):
        self.sample_rate = int(sample_rate) if sample_rate else 48000
        self._dll = None
        self._decoder = None
        self._frames_read = 0
        self._last_tc = None
        self._last_log_ts = 0.0
        self._accum = np.zeros(0, dtype=np.float32)
        
        # Force int16 path if requested
        try:
            if force_int16 is None:
                env_flag = os.environ.get('LTC_FORCE_INT16', '').strip().lower()
                self._force_int16 = env_flag in ('1', 'true', 'yes', 'on')
            else:
                self._force_int16 = bool(force_int16)
        except Exception:
            self._force_int16 = False

        # Try to load libltc DLL from MSYS2
        dll_paths = [
            r"C:\program\build_deps\libltc-install\bin\msys-ltc-11.dll",
            r"C:\msys64\usr\local\bin\msys-ltc-11.dll",
            "msys-ltc-11.dll",
        ]
        
        for dll_path in dll_paths:
            if os.path.exists(dll_path):
                try:
                    _log(f"ltc: trying to load {dll_path}")
                    # Add DLL directory to search path
                    try:
                        dll_dir = os.path.dirname(os.path.abspath(dll_path))
                        if hasattr(os, 'add_dll_directory'):
                            os.add_dll_directory(dll_dir)
                        # Also add MSYS2 runtime directory
                        if hasattr(os, 'add_dll_directory'):
                            os.add_dll_directory(r"C:\msys64\usr\bin")
                    except Exception as e:
                        _log(f"ltc: add_dll_directory failed: {e}")
                    
                    self._dll = ctypes.CDLL(dll_path, use_errno=True)
                    _log(f"ltc: DLL loaded successfully from {dll_path}")
                    break
                except Exception as e:
                    _log(f"ltc: failed to load {dll_path}: {e}")
                    self._dll = None
        
        if self._dll is None:
            _log("ltc: no DLL loaded, will use fallback")
            return
        
        # Setup function signatures (minimal to avoid struct issues)
        try:
            # ltc_decoder_create(int apv, int queue_size) -> void*
            self._dll.ltc_decoder_create.argtypes = [ctypes.c_int, ctypes.c_int]
            self._dll.ltc_decoder_create.restype = ctypes.c_void_p
            
            # apv = samples per video frame = sample_rate / fps
            # For now assume 30fps: apv = sample_rate / 30
            apv = self.sample_rate // 30
            _log(f"ltc: creating decoder with apv={apv}, sr={self.sample_rate}")
            
            self._decoder = self._dll.ltc_decoder_create(apv, 32)
            
            if self._decoder:
                _log(f"ltc: decoder created at {hex(self._decoder)}")
            else:
                _log("ltc: decoder creation returned NULL")
                return
            
            # Setup write function
            # ltc_decoder_write_float(void* d, const float* buf, int size, void* posinfo) -> void
            self._dll.ltc_decoder_write_float.argtypes = [
                ctypes.c_void_p,
                ctypes.POINTER(ctypes.c_float),
                ctypes.c_int,
                ctypes.c_void_p
            ]
            self._dll.ltc_decoder_write_float.restype = None
            
            # Setup read function - return int (0=no frame, 1=frame available)
            # ltc_decoder_read(void* d, void* frame) -> int
            self._dll.ltc_decoder_read.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
            self._dll.ltc_decoder_read.restype = ctypes.c_int
            
            _log("ltc: decoder functions configured")
            
        except Exception as e:
            _log(f"ltc: function setup failed: {e}")
            self._decoder = None

    def process(self, signal: np.ndarray):
        """Process audio chunk and return timecode if available."""
        if signal is None:
            return None
        
        try:
            sig = np.asarray(signal, dtype=np.float32)
        except Exception:
            return None
        
        if self._decoder is None:
            # Fallback: simple confidence heuristic
            try:
                rms = float(np.sqrt(np.mean(sig * sig))) if sig.size else 0.0
                conf = float(min(1.0, max(0.0, rms * 2.5)))
                return _TC(0, 0, 0, 0, conf)
            except Exception:
                return None
        
        try:
            # Accumulate samples
            self._accum = np.concatenate([self._accum, sig])
            
            # Feed to decoder in blocks
            block_size = 1024
            while self._accum.size >= block_size:
                chunk = self._accum[:block_size]
                self._accum = self._accum[block_size:]
                
                try:
                    # Feed to decoder
                    buf = chunk.ctypes.data_as(ctypes.POINTER(ctypes.c_float))
                    self._dll.ltc_decoder_write_float(
                        self._decoder,
                        buf,
                        len(chunk),
                        None  # posinfo can be NULL for now
                    )
                    
                    # Try to read frame (allocate 368 bytes for frame struct)
                    frame_data = ctypes.create_string_buffer(368)
                    got = self._dll.ltc_decoder_read(self._decoder, frame_data)
                    
                    if got == 1:
                        self._frames_read += 1
                        
                        # Extract timecode from frame data (bytes 0-7 contain BCD fields)
                        # Byte layout: [frame_units|user1] [frame_tens|dfbit|col|user2] ...
                        data = frame_data.raw
                        
                        # Extract BCD digits
                        frame_units = data[0] & 0x0F
                        frame_tens = (data[1] & 0x03)
                        
                        secs_units = data[2] & 0x0F
                        secs_tens = (data[3] & 0x07)
                        
                        mins_units = data[4] & 0x0F
                        mins_tens = (data[5] & 0x07)
                        
                        hours_units = data[6] & 0x0F
                        hours_tens = (data[7] & 0x03)
                        
                        # Convert BCD to decimal
                        ff = frame_units + frame_tens * 10
                        ss = secs_units + secs_tens * 10
                        mm = mins_units + mins_tens * 10
                        hh = hours_units + hours_tens * 10
                        
                        conf = 0.95
                        
                        _log(f"ltc: READ 1 -> {hh:02}:{mm:02}:{ss:02}:{ff:02} frames={self._frames_read}")
                        
                        return _TC(hh, mm, ss, ff, conf)
                
                except Exception as e:
                    _log(f"ltc: process error: {e}")
                    pass
            
            # No frame available, return confidence based on signal energy
            try:
                rms = float(np.sqrt(np.mean(sig * sig))) if sig.size else 0.0
                conf = float(min(1.0, max(0.0, rms * 2.5)))
                now = time.time()
                if now - self._last_log_ts > 0.5:
                    self._last_log_ts = now
                    db = -120.0 if rms <= 1e-9 else 20.0 * float(np.log10(rms))
                    _log(f"ltc: frames={self._frames_read} last=-- rms={db:.1f}dB")
                return _TC(0, 0, 0, 0, conf)
            except Exception:
                return None
        
        except Exception as e:
            _log(f"ltc: exception in process: {e}")
            return None
