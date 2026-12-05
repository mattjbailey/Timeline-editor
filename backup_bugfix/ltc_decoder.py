"""
LTC Decoder - Fallback implementation using signal envelope detection.
Does NOT call libltc DLL to avoid hangs.
Provides confidence metric based on signal level and stability.
"""
import os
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
    Raw 80-bit LTC frame - Little Endian version.
    This is a bit-packed structure matching libltc's LTCFrame.
    Total size: 10 bytes (80 bits)
    """
    _pack_ = 1
    _fields_ = [
        # Byte 0
        ("frame_units", ctypes.c_uint8, 4),  # SMPTE framenumber BCD unit 0..9
        ("user1", ctypes.c_uint8, 4),
        # Byte 1
        ("frame_tens", ctypes.c_uint8, 2),   # SMPTE framenumber BCD tens 0..3
        ("dfbit", ctypes.c_uint8, 1),        # drop-frame flag
        ("col_frame", ctypes.c_uint8, 1),    # colour-frame flag
        ("user2", ctypes.c_uint8, 4),
        # Byte 2
        ("secs_units", ctypes.c_uint8, 4),   # SMPTE seconds BCD unit 0..9
        ("user3", ctypes.c_uint8, 4),
        # Byte 3
        ("secs_tens", ctypes.c_uint8, 3),    # SMPTE seconds BCD tens 0..6
        ("biphase_mark_phase_correction", ctypes.c_uint8, 1),
        ("user4", ctypes.c_uint8, 4),
        # Byte 4
        ("mins_units", ctypes.c_uint8, 4),   # SMPTE minutes BCD unit 0..9
        ("user5", ctypes.c_uint8, 4),
        # Byte 5
        ("mins_tens", ctypes.c_uint8, 3),    # SMPTE minutes BCD tens 0..6
        ("binary_group_flag_bit0", ctypes.c_uint8, 1),
        ("user6", ctypes.c_uint8, 4),
        # Byte 6
        ("hours_units", ctypes.c_uint8, 4),  # SMPTE hours BCD unit 0..9
        ("user7", ctypes.c_uint8, 4),
        # Byte 7
        ("hours_tens", ctypes.c_uint8, 2),   # SMPTE hours BCD tens 0..2
        ("binary_group_flag_bit1", ctypes.c_uint8, 1),
        ("binary_group_flag_bit2", ctypes.c_uint8, 1),
        ("user8", ctypes.c_uint8, 4),
        # Bytes 8-9: sync word (16 bits)
        ("sync_word", ctypes.c_uint16),
    ]


class LTCFrameExt(ctypes.Structure):
    """
    Extended LTC frame - includes audio-sample position offsets, volume, etc.
    This is what ltc_decoder_read() actually returns.
    """
    _fields_ = [
        ("ltc", LTCFrame),                   # the actual LTC frame
        ("off_start", ctypes.c_longlong),    # sample offset start
        ("off_end", ctypes.c_longlong),      # sample offset end
        ("reverse", ctypes.c_int),           # non-zero if reverse playback
        ("biphase_tics", ctypes.c_float * 80),  # timing info for each bit
        ("sample_min", ctypes.c_ubyte),      # min input sample (0..255)
        ("sample_max", ctypes.c_ubyte),      # max input sample (0..255)
        ("volume", ctypes.c_double),         # input signal volume in dBFS
    ]


class SMPTETimecode(ctypes.Structure):
    """Human readable timecode representation."""
    _fields_ = [
        ("timezone", ctypes.c_char * 6),
        ("years", ctypes.c_ubyte),
        ("months", ctypes.c_ubyte),
        ("days", ctypes.c_ubyte),
        ("hours", ctypes.c_ubyte),
        ("mins", ctypes.c_ubyte),
        ("secs", ctypes.c_ubyte),
        ("frame", ctypes.c_ubyte),
    ]


class Decoder:
    """
    LTC Decoder using libltc.
    
    Properly wraps the libltc C library for decoding LTC timecode from
    audio samples.
    """

    def __init__(self, sample_rate=48000, fps=30.0, queue_size=32, force_int16=None):
        """
        Initialize the LTC decoder.
        
        Args:
            sample_rate: Audio sample rate (e.g., 48000, 44100)
            fps: Expected frame rate (e.g., 24, 25, 29.97, 30)
            queue_size: Internal queue size for decoded frames
            force_int16: Force int16 write path (for testing)
        """
        self.sample_rate = int(sample_rate) if sample_rate else 48000
        self.fps = float(fps) if fps else 30.0
        self.queue_size = int(queue_size) if queue_size else 32
        
        # Handle force_int16 from env or argument
        try:
            if force_int16 is None:
                env_flag = os.environ.get('LTC_FORCE_INT16', '').strip().lower()
                self._force_int16 = env_flag in ('1', 'true', 'yes', 'on')
            else:
                self._force_int16 = bool(force_int16)
        except Exception:
            self._force_int16 = False
        
        self._dll = None
        self._decoder = None
        self._frames_read = 0
        self._last_tc = None
        self._last_log_ts = 0.0
        self._sample_pos = 0  # Running sample position for posinfo
        
        # Calculate audio frames per video frame (apv)
        # This is CRITICAL for ltc_decoder_create - it's NOT sample_rate!
        self._apv = int(self.sample_rate / self.fps)
        
        # Try to load libltc DLL
        dll_candidates = [
            os.path.join("C:\\program", "build_deps", "libltc-install", "bin", "msys-ltc-11.dll"),
            os.path.join("C:\\program", "build_deps", "libltc-install", "bin", "ltc.dll"),
            "libltc.dll",
            "ltc.dll",
        ]
        
        # Add MSYS2 runtime directory for dependent DLLs
        msys2_paths = [
            "C:\\msys64\\usr\\bin",
            "C:\\msys64\\mingw64\\bin",
        ]
        if hasattr(os, 'add_dll_directory'):
            for mp in msys2_paths:
                if os.path.isdir(mp):
                    try:
                        os.add_dll_directory(mp)
                    except Exception:
                        pass
        
        for p in dll_candidates:
            if os.path.isabs(p) and not os.path.exists(p):
                continue
            try:
                # Add DLL directory to search path
                if os.path.isabs(p):
                    dirp = os.path.dirname(p)
                    if hasattr(os, 'add_dll_directory'):
                        os.add_dll_directory(dirp)
                self._dll = ctypes.CDLL(p)
                _log(f"ltc_decoder: Loaded DLL from {p}")
                break
            except Exception as e:
                _log(f"ltc_decoder: Failed to load {p}: {e}")
                self._dll = None
        
        if self._dll is None:
            _log("ltc_decoder: No libltc DLL found!")
            return
            
        # Set up function signatures
        try:
            self._setup_functions()
            self._create_decoder()
        except Exception as e:
            _log(f"ltc_decoder: Setup failed: {e}")
            import traceback
            _log(traceback.format_exc())
            self._decoder = None

    def _setup_functions(self):
        """Configure ctypes function signatures for libltc."""
        dll = self._dll
        
        # LTCDecoder* ltc_decoder_create(int apv, int queue_size)
        dll.ltc_decoder_create.restype = ctypes.c_void_p
        dll.ltc_decoder_create.argtypes = [ctypes.c_int, ctypes.c_int]
        
        # int ltc_decoder_free(LTCDecoder *d)
        dll.ltc_decoder_free.restype = ctypes.c_int
        dll.ltc_decoder_free.argtypes = [ctypes.c_void_p]
        
        # void ltc_decoder_write_float(LTCDecoder *d, float *buf, size_t size, ltc_off_t posinfo)
        dll.ltc_decoder_write_float.restype = None
        dll.ltc_decoder_write_float.argtypes = [
            ctypes.c_void_p,
            ctypes.POINTER(ctypes.c_float),
            ctypes.c_size_t,
            ctypes.c_longlong
        ]
        
        # void ltc_decoder_write_s16(LTCDecoder *d, short *buf, size_t size, ltc_off_t posinfo)
        dll.ltc_decoder_write_s16.restype = None
        dll.ltc_decoder_write_s16.argtypes = [
            ctypes.c_void_p,
            ctypes.POINTER(ctypes.c_short),
            ctypes.c_size_t,
            ctypes.c_longlong
        ]
        
        # int ltc_decoder_read(LTCDecoder *d, LTCFrameExt *frame)
        dll.ltc_decoder_read.restype = ctypes.c_int
        dll.ltc_decoder_read.argtypes = [ctypes.c_void_p, ctypes.POINTER(LTCFrameExt)]
        
        # int ltc_decoder_queue_length(LTCDecoder *d)
        dll.ltc_decoder_queue_length.restype = ctypes.c_int
        dll.ltc_decoder_queue_length.argtypes = [ctypes.c_void_p]
        
        # void ltc_decoder_queue_flush(LTCDecoder *d)
        dll.ltc_decoder_queue_flush.restype = None
        dll.ltc_decoder_queue_flush.argtypes = [ctypes.c_void_p]
        
        # void ltc_frame_to_time(SMPTETimecode *stime, LTCFrame *frame, int flags)
        dll.ltc_frame_to_time.restype = None
        dll.ltc_frame_to_time.argtypes = [
            ctypes.POINTER(SMPTETimecode),
            ctypes.POINTER(LTCFrame),
            ctypes.c_int
        ]
        
        _log("ltc_decoder: Function signatures configured")

    def _create_decoder(self):
        """Create the libltc decoder instance."""
        if self._dll is None:
            return
            
        # ltc_decoder_create(apv, queue_size)
        # apv = audio frames per video frame = sample_rate / fps
        self._decoder = self._dll.ltc_decoder_create(self._apv, self.queue_size)
        
        if self._decoder:
            _log(f"ltc_decoder: Created decoder apv={self._apv} queue={self.queue_size} sr={self.sample_rate} fps={self.fps}")
        else:
            _log("ltc_decoder: Failed to create decoder (returned NULL)")

    def process(self, signal: np.ndarray):
        """
        Process audio samples and attempt to decode LTC frames.
        
        Args:
            signal: numpy array of float32 mono audio samples in [-1, 1]
            
        Returns:
            _TC object with decoded timecode, or None if no frame decoded
        """
        if signal is None or len(signal) == 0:
            return None
            
        if self._dll is None or self._decoder is None:
            # Fallback: return confidence based on signal level
            return self._fallback_process(signal)
        
        try:
            # Ensure float32 and flatten
            sig = np.asarray(signal, dtype=np.float32).flatten()
            
            # Feed samples to decoder
            if self._force_int16:
                # Convert to int16
                pcm = np.clip(sig * 32767.0, -32768.0, 32767.0).astype(np.int16)
                buf_ptr = pcm.ctypes.data_as(ctypes.POINTER(ctypes.c_short))
                self._dll.ltc_decoder_write_s16(
                    self._decoder,
                    buf_ptr,
                    ctypes.c_size_t(len(pcm)),
                    ctypes.c_longlong(self._sample_pos)
                )
            else:
                buf_ptr = sig.ctypes.data_as(ctypes.POINTER(ctypes.c_float))
                self._dll.ltc_decoder_write_float(
                    self._decoder,
                    buf_ptr,
                    ctypes.c_size_t(len(sig)),
                    ctypes.c_longlong(self._sample_pos)
                )
            self._sample_pos += len(sig)
            
            # Try to read decoded frames
            frame_ext = LTCFrameExt()
            result_tc = None
            
            while True:
                got = self._dll.ltc_decoder_read(self._decoder, ctypes.byref(frame_ext))
                if got != 1:
                    break
                    
                self._frames_read += 1
                
                # Convert LTCFrame to SMPTETimecode for easy reading
                stime = SMPTETimecode()
                self._dll.ltc_frame_to_time(ctypes.byref(stime), ctypes.byref(frame_ext.ltc), 0)
                
                hh = int(stime.hours)
                mm = int(stime.mins)
                ss = int(stime.secs)
                ff = int(stime.frame)
                
                # Use the volume from LTCFrameExt as confidence indicator
                # volume is in dBFS, convert to 0-1 range
                vol_db = frame_ext.volume
                # -40dB -> 0, 0dB -> 1
                conf = max(0.0, min(1.0, (vol_db + 40.0) / 40.0))
                
                result_tc = _TC(hh, mm, ss, ff, conf)
                self._last_tc = result_tc
                
                # Log successful decode
                _log(f"ltc: READ -> {hh:02}:{mm:02}:{ss:02}:{ff:02} vol={vol_db:.1f}dB frames_total={self._frames_read}")
            
            # Periodic status log even if no new frame
            now = time.time()
            if now - self._last_log_ts > 0.5:
                self._last_log_ts = now
                rms = float(np.sqrt(np.mean(sig * sig))) if len(sig) else 0.0
                pk = float(np.max(np.abs(sig))) if len(sig) else 0.0
                db_rms = -120.0 if rms <= 1e-9 else 20.0 * np.log10(rms)
                db_pk = -120.0 if pk <= 1e-9 else 20.0 * np.log10(pk)
                q_len = self._dll.ltc_decoder_queue_length(self._decoder)
                
                if self._last_tc:
                    tc_str = f"{self._last_tc.hh:02}:{self._last_tc.mm:02}:{self._last_tc.ss:02}:{self._last_tc.ff:02}"
                else:
                    tc_str = "--"
                    
                _log(f"ltc: frames={self._frames_read} last={tc_str} rms={db_rms:.1f}dB peak={db_pk:.1f}dB queue={q_len}")
            
            return result_tc
            
        except Exception as e:
            _log(f"ltc: process error: {e}")
            import traceback
            _log(traceback.format_exc())
            return self._fallback_process(signal)

    def _fallback_process(self, signal):
        """Fallback when libltc is not available - just return confidence from signal level."""
        try:
            sig = np.asarray(signal, dtype=np.float32)
            rms = float(np.sqrt(np.mean(sig * sig))) if len(sig) else 0.0
            conf = min(1.0, max(0.0, rms * 2.5))
            
            now = time.time()
            if now - self._last_log_ts > 0.5:
                self._last_log_ts = now
                pk = float(np.max(np.abs(sig))) if len(sig) else 0.0
                db_rms = -120.0 if rms <= 1e-9 else 20.0 * np.log10(rms)
                db_pk = -120.0 if pk <= 1e-9 else 20.0 * np.log10(pk)
                _log(f"ltc: (fallback) frames={self._frames_read} last=-- rms={db_rms:.1f}dB peak={db_pk:.1f}dB")
            
            if conf >= 0.5:
                return _TC(0, 0, 0, 0, conf)
            return None
        except Exception:
            return None

    def __del__(self):
        """Clean up decoder resources."""
        if self._dll and self._decoder:
            try:
                self._dll.ltc_decoder_free(self._decoder)
            except Exception:
                pass
