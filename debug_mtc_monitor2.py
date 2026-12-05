"""MTC monitor v2 - logs to file so nothing gets lost in terminal buffer.

Logs ALL events to mtc_log.txt. Run, stop/start timecode, then Ctrl+C.
"""
import ctypes
import ctypes.wintypes
import time
import sys

LOG_FILE = "mtc_log.txt"
log_f = open(LOG_FILE, "w", buffering=1)  # line-buffered

def log(msg):
    t = time.monotonic()
    line = f"[{t:12.3f}] {msg}"
    print(line)
    log_f.write(line + "\n")

winmm = ctypes.windll.winmm

num_devs = winmm.midiInGetNumDevs()
log(f"Found {num_devs} MIDI input device(s)")

class MIDIINCAPS(ctypes.Structure):
    _fields_ = [
        ("wMid", ctypes.wintypes.WORD),
        ("wPid", ctypes.wintypes.WORD),
        ("vDriverVersion", ctypes.wintypes.UINT),
        ("szPname", ctypes.c_wchar * 32),
        ("dwSupport", ctypes.wintypes.DWORD),
    ]

devices = []
for i in range(num_devs):
    caps = MIDIINCAPS()
    winmm.midiInGetDevCapsW(i, ctypes.byref(caps), ctypes.sizeof(caps))
    log(f"  [{i}] {caps.szPname}")
    devices.append(caps.szPname)

# Auto-select DOREMiDi if found, otherwise ask
dev_id = None
for i, name in enumerate(devices):
    if 'doremi' in name.lower() or 'mtc' in name.lower():
        dev_id = i
        break
if dev_id is None:
    dev_id = int(input("Enter device number: "))

log(f"Using device [{dev_id}] {devices[dev_id]}")

# State
last_qf_time = [0.0]
last_piece = [-1]
qf_buf = [0] * 8
assembly_count = [0]

DWORD_PTR = ctypes.c_size_t
CB_TYPE = ctypes.WINFUNCTYPE(
    None, ctypes.wintypes.HANDLE, ctypes.wintypes.UINT,
    DWORD_PTR, DWORD_PTR, DWORD_PTR)

def cb(hMidiIn, wMsg, dwInstance, dwParam1, dwParam2):
    now = time.monotonic()
    MIM_DATA = 0x3C3
    MIM_LONGDATA = 0x3C4
    MIM_OPEN = 0x3C1
    MIM_CLOSE = 0x3C2
    MIM_ERROR = 0x3C5

    if wMsg == MIM_OPEN:
        log("EVENT: MIM_OPEN")
    elif wMsg == MIM_CLOSE:
        log("EVENT: MIM_CLOSE  *** DEVICE CLOSED ***")
    elif wMsg == MIM_ERROR:
        log(f"EVENT: MIM_ERROR param=0x{dwParam1:X}")
    elif wMsg == MIM_LONGDATA:
        log(f"EVENT: MIM_LONGDATA (SysEx) param=0x{dwParam1:X}")
    elif wMsg == MIM_DATA:
        msg = dwParam1
        status = msg & 0xFF
        d1 = (msg >> 8) & 0xFF
        d2 = (msg >> 16) & 0xFF

        if status == 0xF1:
            piece = (d1 >> 4) & 0x07
            nib = d1 & 0x0F
            gap = now - last_qf_time[0]
            
            if gap > 0.5 and last_qf_time[0] > 0:
                log(f"*** GAP: {gap:.3f}s *** last_piece={last_piece[0]} new_piece={piece}")
            
            qf_buf[piece] = nib
            last_piece[0] = piece
            last_qf_time[0] = now
            
            if piece == 7:
                ff = (qf_buf[1] << 4) | qf_buf[0]
                ss = (qf_buf[3] << 4) | qf_buf[2]
                mm = (qf_buf[5] << 4) | qf_buf[4]
                hh = ((qf_buf[7] & 0x01) << 4) | qf_buf[6]
                assembly_count[0] += 1
                # Only log every 15th assembly (~1/sec) to reduce noise
                if assembly_count[0] % 15 == 1:
                    log(f"TC: {hh:02d}:{mm:02d}:{ss:02d}:{ff:02d}  (assembly #{assembly_count[0]})")
        elif status == 0xFA:
            log(">>> MIDI START")
        elif status == 0xFB:
            log(">>> MIDI CONTINUE")  
        elif status == 0xFC:
            log(">>> MIDI STOP")
        elif status in (0xF8, 0xFE):
            pass  # clock tick / active sensing
        else:
            log(f"MIDI: status=0x{status:02X} d1={d1} d2={d2}")
    else:
        log(f"UNKNOWN wMsg=0x{wMsg:X} param=0x{dwParam1:X}")

callback_ref = CB_TYPE(cb)

hIn = ctypes.c_void_p()
res = winmm.midiInOpen(ctypes.byref(hIn), dev_id, callback_ref, 0, 0x00030000)
if res != 0:
    log(f"FAILED to open device, error={res}")
    sys.exit(1)

# SysEx buffer
class MIDIHDR(ctypes.Structure):
    _fields_ = [
        ("lpData", ctypes.c_char_p),
        ("dwBufferLength", ctypes.wintypes.DWORD),
        ("dwBytesRecorded", ctypes.wintypes.DWORD),
        ("dwUser", ctypes.POINTER(ctypes.wintypes.DWORD)),
        ("dwFlags", ctypes.wintypes.DWORD),
        ("lpNext", ctypes.c_void_p),
        ("reserved", ctypes.wintypes.DWORD),
        ("dwOffset", ctypes.wintypes.DWORD),
        ("dwReserved", ctypes.POINTER(ctypes.wintypes.DWORD)),
    ]

sx_buf = ctypes.create_string_buffer(256)
sx_hdr = MIDIHDR()
sx_hdr.lpData = ctypes.cast(sx_buf, ctypes.c_char_p)
sx_hdr.dwBufferLength = 256
sx_hdr.dwBytesRecorded = 0
sx_hdr.dwFlags = 0
r = winmm.midiInPrepareHeader(hIn, ctypes.byref(sx_hdr), ctypes.sizeof(sx_hdr))
if r == 0:
    winmm.midiInAddBuffer(hIn, ctypes.byref(sx_hdr), ctypes.sizeof(sx_hdr))

winmm.midiInStart(hIn)
log("Listening... stop/start timecode then Ctrl+C")
log(f"All output also goes to {LOG_FILE}")

try:
    while True:
        time.sleep(0.5)
except KeyboardInterrupt:
    log("Stopping...")

winmm.midiInStop(hIn)
winmm.midiInClose(hIn)
log_f.close()
print(f"\nLog saved to {LOG_FILE}")
