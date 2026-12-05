"""MTC monitor v3 - tests midiInStop/midiInStart recovery after gap.

When no MTC data arrives for 2 seconds, it cycles midiInStop+midiInStart
to recover the handle. This tests whether the DOREMiDi needs a handle reset.
"""
import ctypes
import ctypes.wintypes
import time
import sys
import threading

LOG_FILE = "mtc_log3.txt"
log_f = open(LOG_FILE, "w", buffering=1)

def log(msg):
    t = time.monotonic()
    line = f"[{t:12.3f}] {msg}"
    print(line, flush=True)
    log_f.write(line + "\n")

winmm = ctypes.windll.winmm

class MIDIINCAPS(ctypes.Structure):
    _fields_ = [
        ("wMid", ctypes.wintypes.WORD),
        ("wPid", ctypes.wintypes.WORD),
        ("vDriverVersion", ctypes.wintypes.UINT),
        ("szPname", ctypes.c_wchar * 32),
        ("dwSupport", ctypes.wintypes.DWORD),
    ]

num_devs = winmm.midiInGetNumDevs()
devices = []
for i in range(num_devs):
    caps = MIDIINCAPS()
    winmm.midiInGetDevCapsW(i, ctypes.byref(caps), ctypes.sizeof(caps))
    log(f"  [{i}] {caps.szPname}")
    devices.append(caps.szPname)

dev_id = None
for i, name in enumerate(devices):
    if 'doremi' in name.lower() or 'mtc' in name.lower():
        dev_id = i
        break
if dev_id is None:
    dev_id = int(input("Device #: "))

log(f"Using [{dev_id}] {devices[dev_id]}")

# Shared state
last_qf_time = [0.0]
qf_buf = [0] * 8
assembly_count = [0]
h_midi_in = [None]  # mutable ref to handle
running = [True]

DWORD_PTR = ctypes.c_size_t
CB_TYPE = ctypes.WINFUNCTYPE(
    None, ctypes.wintypes.HANDLE, ctypes.wintypes.UINT,
    DWORD_PTR, DWORD_PTR, DWORD_PTR)

def cb(hMidiIn, wMsg, dwInstance, dwParam1, dwParam2):
    now = time.monotonic()
    MIM_DATA = 0x3C3
    MIM_OPEN = 0x3C1
    MIM_CLOSE = 0x3C2

    if wMsg == MIM_DATA:
        msg = dwParam1
        status = msg & 0xFF
        d1 = (msg >> 8) & 0xFF

        if status == 0xF1:
            piece = (d1 >> 4) & 0x07
            nib = d1 & 0x0F
            gap = now - last_qf_time[0] if last_qf_time[0] > 0 else 0

            if gap > 1.0 and last_qf_time[0] > 0:
                log(f"*** GAP: {gap:.3f}s *** (QFs resumed)")

            qf_buf[piece] = nib
            last_qf_time[0] = now

            if piece == 7:
                ff = (qf_buf[1] << 4) | qf_buf[0]
                ss = (qf_buf[3] << 4) | qf_buf[2]
                mm = (qf_buf[5] << 4) | qf_buf[4]
                hh = ((qf_buf[7] & 0x01) << 4) | qf_buf[6]
                assembly_count[0] += 1
                if assembly_count[0] % 15 == 1:
                    log(f"TC: {hh:02d}:{mm:02d}:{ss:02d}:{ff:02d}  (#{assembly_count[0]})")
        elif status in (0xFA, 0xFB, 0xFC):
            names = {0xFA: "START", 0xFB: "CONTINUE", 0xFC: "STOP"}
            log(f">>> MIDI {names[status]}")
    elif wMsg == MIM_OPEN:
        log("MIM_OPEN")
    elif wMsg == MIM_CLOSE:
        log("MIM_CLOSE")

callback_ref = CB_TYPE(cb)

def open_midi():
    hIn = ctypes.c_void_p()
    res = winmm.midiInOpen(ctypes.byref(hIn), dev_id, callback_ref, 0, 0x00030000)
    if res != 0:
        log(f"FAILED to open: error={res}")
        return None
    winmm.midiInStart(hIn)
    h_midi_in[0] = hIn
    log(f"Opened & started (handle={hIn.value})")
    return hIn

def close_midi():
    hIn = h_midi_in[0]
    if hIn:
        winmm.midiInStop(hIn)
        winmm.midiInClose(hIn)
        h_midi_in[0] = None
        log("Closed handle")

def reset_midi():
    """Just cycle midiInReset + midiInStart without closing."""
    hIn = h_midi_in[0]
    if hIn:
        log(">>> Cycling midiInReset + midiInStart...")
        winmm.midiInReset(hIn)
        res = winmm.midiInStart(hIn)
        log(f">>> midiInStart returned {res}")

# Watchdog thread: if no QF for 2s, try reset; if still nothing, reopen
def watchdog():
    reopen_count = 0
    while running[0]:
        time.sleep(1.0)
        if last_qf_time[0] == 0:
            continue
        gap = time.monotonic() - last_qf_time[0]
        if gap > 2.0 and gap < 3.5:
            log(f"WATCHDOG: No QF for {gap:.1f}s - trying midiInReset...")
            reset_midi()
        elif gap > 5.0 and gap < 6.5:
            reopen_count += 1
            log(f"WATCHDOG: No QF for {gap:.1f}s - full reopen #{reopen_count}...")
            close_midi()
            time.sleep(0.5)
            open_midi()

open_midi()
wd = threading.Thread(target=watchdog, daemon=True)
wd.start()

log("Listening... stop/start timecode, then check mtc_log3.txt")
log("Watchdog will try midiInReset after 2s silence, full reopen after 5s")

try:
    while True:
        time.sleep(0.5)
except KeyboardInterrupt:
    log("Stopping...")

running[0] = False
close_midi()
log_f.close()
print(f"\nLog: {LOG_FILE}")
