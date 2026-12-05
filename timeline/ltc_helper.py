import sys
import os
import base64
import numpy as np
import time

# Minimal helper: reads base64-encoded float32 mono chunks from stdin,
# decodes via local ctypes libltc wrapper, writes decoded TC lines to stdout.

def write_out(line: str):
    try:
        sys.stdout.write(line + "\n")
        sys.stdout.flush()
    except Exception:
        pass

def main():
    # Optional: honor env for int16 write path
    force_int16 = False
    try:
        env_flag = os.environ.get('LTC_FORCE_INT16', '').strip().lower()
        force_int16 = env_flag in ('1','true','yes','on')
    except Exception:
        pass
    # Import local ctypes decoder
    try:
        from . import ltc_decoder as ct
    except Exception:
        # Fallback relative import when executed as script
        try:
            import ltc_decoder as ct
        except Exception as e:
            write_out(f"ERR import {e}")
            return
    # Sample rate can be hinted via env; default 48000
    try:
        sr = int(os.environ.get('LTC_HELPER_SR', '48000'))
    except Exception:
        sr = 48000
    try:
        dec = ct.Decoder(sample_rate=sr, force_int16=force_int16)
    except Exception as e:
        write_out(f"ERR decoder {e}")
        return
    # Process lines: each line is base64 of raw float32 bytes
    for line in sys.stdin:
        try:
            s = line.strip()
            if not s:
                continue
            if s.startswith('SR '):
                # Update sample rate: "SR 48000"
                try:
                    parts = s.split()
                    sr_new = int(parts[1])
                    dec = ct.Decoder(sample_rate=sr_new, force_int16=force_int16)
                    write_out(f"OK SR {sr_new}")
                except Exception:
                    write_out("ERR SR")
                continue
            raw = base64.b64decode(s)
            buf = np.frombuffer(raw, dtype=np.float32)
            tc = dec.process(buf)
            if tc:
                hh = int(getattr(tc, 'hh', 0))
                mm = int(getattr(tc, 'mm', 0))
                ss = int(getattr(tc, 'ss', 0))
                ff = int(getattr(tc, 'ff', 0))
                conf = float(getattr(tc, 'confidence', 0.0))
                write_out(f"TC {hh:02}:{mm:02}:{ss:02}:{ff:02} {conf:.2f}")
        except Exception:
            write_out("ERR line")

if __name__ == '__main__':
    main()
