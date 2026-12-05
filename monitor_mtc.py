"""Monitor MTC messages from a connected MIDI device.

Run this standalone (outside the main app) to see exactly what 
the MIDI device sends when timecode starts, stops, and restarts.
"""
import ctypes
import ctypes.wintypes
import time
import sys
import threading

# ── Enumerate MIDI input devices ──────────────────────────────────────
winmm = ctypes.windll.winmm

class MIDIINCAPS(ctypes.Structure):
    _fields_ = [
        ("wMid", ctypes.wintypes.WORD),
        ("wPid", ctypes.wintypes.WORD),
        ("vDriverVersion", ctypes.wintypes.DWORD),
        ("szPname", ctypes.c_wchar * 32),
        ("dwSupport", ctypes.wintypes.DWORD),
    ]

num_devs = winmm.midiInGetNumDevs()
if num_devs == 0:
    print("No MIDI input devices found.")
    sys.exit(1)

print("Available MIDI input devices:")
for i in range(num_devs):
    caps = MIDIINCAPS()
    winmm.midiInGetDevCapsW(i, ctypes.byref(caps), ctypes.sizeof(caps))
    print(f"  [{i}] {caps.szPname}")

# Pick device
if len(sys.argv) > 1:
    dev_id = int(sys.argv[1])
else:
    dev_id = int(input("\nEnter device number: "))

# ── State ─────────────────────────────────────────────────────────────
qf_pieces = [0] * 8
last_piece = -1
last_qf_time = 0
msg_count = 0
last_display = ""

def assemble_tc():
    ff = (qf_pieces[1] << 4) | qf_pieces[0]
    ss = (qf_pieces[3] << 4) | qf_pieces[2]
    mm = (qf_pieces[5] << 4) | qf_pieces[4]
    hh = ((qf_pieces[7] & 0x01) << 4) | qf_pieces[6]
    return f"{hh:02d}:{mm:02d}:{ss:02d}:{ff:02d}"

# ── Callback ──────────────────────────────────────────────────────────
DWORD_PTR = ctypes.c_size_t
CALLBACK_TYPE = ctypes.WINFUNCTYPE(
    None, ctypes.wintypes.HANDLE, ctypes.wintypes.UINT,
    DWORD_PTR, DWORD_PTR, DWORD_PTR)

MIM_DATA = 0x3C3
MIM_LONGDATA = 0x3C4
MIM_OPEN = 0x3C1
MIM_CLOSE = 0x3C2

def midi_callback(hMidiIn, wMsg, dwInstance, dwParam1, dwParam2):
    global last_piece, last_qf_time, msg_count, last_display

    now = time.monotonic()

    if wMsg == MIM_DATA:
        status = dwParam1 & 0xFF
        data1 = (dwParam1 >> 8) & 0xFF
        data2 = (dwParam1 >> 16) & 0xFF

        if status == 0xF1:
            # Quarter-frame
            piece = (data1 >> 4) & 0x07
            nibble = data1 & 0x0F
            gap = now - last_qf_time if last_qf_time > 0 else 0

            # Detect gap or backwards jump
            if gap > 0.5 and last_qf_time > 0:
                print(f"\n  *** GAP DETECTED: {gap:.3f}s since last QF ***")
                for j in range(8):
                    qf_pieces[j] = 0

            if piece == 0 and last_piece != 7 and last_piece != -1:
                print(f"\n  *** SEQUENCE RESET: piece 0 after piece {last_piece} (expected after 7) ***")

            qf_pieces[piece] = nibble
            last_piece = piece
            last_qf_time = now
            msg_count += 1

            if piece == 7:
                tc = assemble_tc()
                if tc != last_display:
                    # Print every unique timecode
                    print(f"  QF complete -> TC: {tc}  (msgs: {msg_count})")
                    last_display = tc
                    msg_count = 0

        elif status == 0xFA:
            print(f"\n>>> MIDI START (0xFA) at {now:.3f}")
        elif status == 0xFB:
            print(f"\n>>> MIDI CONTINUE (0xFB) at {now:.3f}")
        elif status == 0xFC:
            print(f"\n>>> MIDI STOP (0xFC) at {now:.3f}")
        elif status == 0xF8:
            pass  # MIDI Clock tick — ignore
        else:
            print(f"  [DATA] status=0x{status:02X} d1={data1} d2={data2}")

    elif wMsg == MIM_LONGDATA:
        print(f"\n>>> MIM_LONGDATA received (SysEx), dwParam1=0x{dwParam1:X}")
        # Try to read sysex buffer
        try:
            if sysex_hdr.dwBytesRecorded > 0:
                raw = bytes(sysex_buf[:sysex_hdr.dwBytesRecorded])
                print(f"    SysEx ({len(raw)} bytes): {raw.hex(' ')}")
                # Check MTC full-frame
                if len(raw) >= 10 and raw[0] == 0xF0 and raw[1] == 0x7F and raw[3] == 0x01 and raw[4] == 0x01:
                    hh = raw[5] & 0x1F
                    mm = raw[6]
                    ss = raw[7]
                    ff = raw[8]
                    print(f"    MTC FULL FRAME: {hh:02d}:{mm:02d}:{ss:02d}:{ff:02d}")
                # Re-queue buffer
                sysex_hdr.dwBytesRecorded = 0
                winmm.midiInAddBuffer(hMidiIn, ctypes.byref(sysex_hdr), ctypes.sizeof(sysex_hdr))
        except Exception as e:
            print(f"    SysEx read error: {e}")

    elif wMsg == MIM_OPEN:
        print("  [MIDI OPEN]")
    elif wMsg == MIM_CLOSE:
        print("  [MIDI CLOSE]")
    else:
        print(f"  [wMsg=0x{wMsg:X}] dwParam1=0x{dwParam1:X}")


callback_ref = CALLBACK_TYPE(midi_callback)

# ── Open device ───────────────────────────────────────────────────────
hIn = ctypes.c_void_p()
res = winmm.midiInOpen(ctypes.byref(hIn), dev_id, callback_ref, 0, 0x00030000)
if res != 0:
    print(f"Failed to open MIDI device {dev_id}, error={res}")
    sys.exit(1)

# Prepare SysEx buffer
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

sysex_buf = ctypes.create_string_buffer(256)
sysex_hdr = MIDIHDR()
sysex_hdr.lpData = ctypes.cast(sysex_buf, ctypes.c_char_p)
sysex_hdr.dwBufferLength = 256
sysex_hdr.dwBytesRecorded = 0
sysex_hdr.dwFlags = 0

res = winmm.midiInPrepareHeader(hIn, ctypes.byref(sysex_hdr), ctypes.sizeof(sysex_hdr))
if res == 0:
    winmm.midiInAddBuffer(hIn, ctypes.byref(sysex_hdr), ctypes.sizeof(sysex_hdr))
    print("SysEx buffer ready")

# Start
winmm.midiInStart(hIn)
print(f"\nMonitoring MIDI device [{dev_id}] for MTC...")
print("Start/stop timecode on your device. Press Ctrl+C to quit.\n")

try:
    while True:
        time.sleep(0.1)
except KeyboardInterrupt:
    print("\nStopping...")

winmm.midiInStop(hIn)
winmm.midiInClose(hIn)
print("Done.")
