"""Monitor raw MIDI MTC messages from a connected device.

Run this, then stop/start timecode on your console so we can see the raw data.
Press Ctrl+C to stop.
"""
import ctypes
import ctypes.wintypes
import time
import sys

winmm = ctypes.windll.winmm

# List MIDI input devices
num_devs = winmm.midiInGetNumDevs()
print(f"Found {num_devs} MIDI input device(s):")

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
    print(f"  [{i}] {caps.szPname}")
    devices.append(caps.szPname)

if not devices:
    print("No MIDI devices found!")
    sys.exit(1)

# Pick device
if len(sys.argv) > 1:
    dev_id = int(sys.argv[1])
else:
    dev_id = int(input("\nEnter device number to monitor: "))

print(f"\nMonitoring device [{dev_id}] {devices[dev_id]}")
print("Stop and start timecode on your console. Press Ctrl+C to quit.\n")

# Counters
qf_count = [0]
last_print = [time.monotonic()]
last_piece = [-1]
last_qf_time = [0.0]
quarter_frames = [0] * 8
full_frame_count = [0]

DWORD_PTR = ctypes.c_size_t
CALLBACK_TYPE = ctypes.WINFUNCTYPE(
    None, ctypes.wintypes.HANDLE, ctypes.wintypes.UINT,
    DWORD_PTR, DWORD_PTR, DWORD_PTR)

def midi_callback(hMidiIn, wMsg, dwInstance, dwParam1, dwParam2):
    MIM_DATA = 0x3C3
    MIM_LONGDATA = 0x3C4
    MIM_OPEN = 0x3C1
    MIM_CLOSE = 0x3C2
    
    now = time.monotonic()
    
    if wMsg == MIM_DATA:
        msg = dwParam1
        status = msg & 0xFF
        data1 = (msg >> 8) & 0xFF
        data2 = (msg >> 16) & 0xFF
        
        if status == 0xF1:
            # MTC Quarter Frame
            piece = (data1 >> 4) & 0x07
            nibble_val = data1 & 0x0F
            gap = now - last_qf_time[0]
            
            quarter_frames[piece] = nibble_val
            
            # Detect gap (timecode stopped then restarted)
            if gap > 0.5:
                print(f"\n  *** GAP DETECTED: {gap:.3f}s since last QF ***")
                print(f"  *** Piece sequence: last={last_piece[0]} -> now={piece} ***\n")
            
            # Detect out-of-order pieces
            expected = (last_piece[0] + 1) % 8 if last_piece[0] >= 0 else piece
            if piece != expected and last_piece[0] >= 0 and gap < 0.5:
                print(f"  [JUMP] Expected piece {expected}, got {piece} (last={last_piece[0]})")
            
            last_piece[0] = piece
            last_qf_time[0] = now
            qf_count[0] += 1
            
            # Assemble and print timecode every time piece 7 arrives
            if piece == 7:
                qf = quarter_frames
                ff = (qf[1] << 4) | qf[0]
                ss = (qf[3] << 4) | qf[2]
                mm = (qf[5] << 4) | qf[4]
                hh = ((qf[7] & 0x01) << 4) | qf[6]
                print(f"  QF complete -> TC: {hh:02d}:{mm:02d}:{ss:02d}:{ff:02d}  (qf_count={qf_count[0]})")
            
            # Print summary every 2 seconds
            if now - last_print[0] > 2.0:
                print(f"  ... {qf_count[0]} QFs received, last piece={piece}, nibble={nibble_val}")
                last_print[0] = now
                qf_count[0] = 0
        
        elif status == 0xFA:
            print(f"  >>> MIDI START (0xFA) at {now:.3f}")
        elif status == 0xFB:
            print(f"  >>> MIDI CONTINUE (0xFB) at {now:.3f}")
        elif status == 0xFC:
            print(f"  >>> MIDI STOP (0xFC) at {now:.3f}")
        elif status == 0xF8:
            pass  # MIDI Clock tick - ignore (24 per beat)
        elif status == 0xFE:
            pass  # Active Sensing - ignore
        else:
            print(f"  MIDI: status=0x{status:02X} d1={data1} d2={data2}")
    
    elif wMsg == MIM_LONGDATA:
        print(f"  >>> SYSEX (MIM_LONGDATA) received at {now:.3f}")
        # Try to read the sysex buffer
        try:
            if sysex_hdr[0] is not None:
                n = sysex_hdr[0].dwBytesRecorded
                if n > 0:
                    raw = bytes(sysex_buf[0][:n])
                    hex_str = ' '.join(f'{b:02X}' for b in raw[:20])
                    print(f"      SysEx data ({n} bytes): {hex_str}")
                    # Check for MTC full frame
                    if n >= 10 and raw[0] == 0xF0 and raw[1] == 0x7F and raw[3] == 0x01 and raw[4] == 0x01:
                        hh = raw[5] & 0x1F
                        mm = raw[6]
                        ss = raw[7]
                        ff = raw[8]
                        print(f"      >>> MTC FULL FRAME: {hh:02d}:{mm:02d}:{ss:02d}:{ff:02d}")
                # Re-queue buffer
                sysex_hdr[0].dwBytesRecorded = 0
                winmm.midiInAddBuffer(hMidiIn, ctypes.byref(sysex_hdr[0]), ctypes.sizeof(sysex_hdr[0]))
        except Exception as e:
            print(f"      SysEx read error: {e}")
    
    elif wMsg not in (MIM_OPEN, MIM_CLOSE):
        print(f"  [wMsg=0x{wMsg:X}] dwParam1=0x{dwParam1:X}")

callback = CALLBACK_TYPE(midi_callback)

# Open device
hIn = ctypes.c_void_p()
res = winmm.midiInOpen(ctypes.byref(hIn), dev_id, callback, 0, 0x00030000)
if res != 0:
    print(f"Failed to open MIDI device, error={res}")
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

sysex_buf = [ctypes.create_string_buffer(256)]
sysex_hdr = [MIDIHDR()]
sysex_hdr[0].lpData = ctypes.cast(sysex_buf[0], ctypes.c_char_p)
sysex_hdr[0].dwBufferLength = 256
sysex_hdr[0].dwBytesRecorded = 0
sysex_hdr[0].dwFlags = 0

res = winmm.midiInPrepareHeader(hIn, ctypes.byref(sysex_hdr[0]), ctypes.sizeof(sysex_hdr[0]))
if res == 0:
    winmm.midiInAddBuffer(hIn, ctypes.byref(sysex_hdr[0]), ctypes.sizeof(sysex_hdr[0]))
    print("SysEx buffer ready")

# Start
winmm.midiInStart(hIn)
print("Listening... (Ctrl+C to stop)\n")

try:
    while True:
        time.sleep(0.1)
except KeyboardInterrupt:
    print("\nStopping...")

winmm.midiInStop(hIn)
winmm.midiInClose(hIn)
print("Done.")
