"""
Quick MIDI detection test
"""
import ctypes
import time

winmm = ctypes.windll.winmm

# MIDI callback type
CALLBACK_FUNCTION = 0x00030000
MIDI_CALLBACK = ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_uint, 
                                 ctypes.c_void_p, ctypes.c_ulong, ctypes.c_ulong)

received = []

def midi_callback(hMidiIn, wMsg, dwInstance, dwParam1, dwParam2):
    """Simple callback to detect any MIDI"""
    MIM_DATA = 0x3C3
    if wMsg == MIM_DATA:
        msg = dwParam1
        status = msg & 0xFF
        data1 = (msg >> 8) & 0xFF
        data2 = (msg >> 16) & 0xFF
        print(f"MIDI: 0x{status:02X} {data1:02X} {data2:02X}")
        received.append((status, data1, data2))

callback = MIDI_CALLBACK(midi_callback)

# Find V1-M
num_in = winmm.midiInGetNumDevs()
print(f"Found {num_in} MIDI input devices")

class MIDIINCAPS(ctypes.Structure):
    _fields_ = [
        ("wMid", ctypes.c_ushort),
        ("wPid", ctypes.c_ushort),
        ("vDriverVersion", ctypes.c_uint),
        ("szPname", ctypes.c_wchar * 32),
        ("dwSupport", ctypes.c_uint)
    ]

v1m_id = None
for i in range(num_in):
    caps = MIDIINCAPS()
    if winmm.midiInGetDevCapsW(i, ctypes.byref(caps), ctypes.sizeof(caps)) == 0:
        print(f"  [{i}] {caps.szPname}")
        if "icon" in caps.szPname.lower() or "v1-m" in caps.szPname.lower():
            if v1m_id is None:  # Take the first match (device 0)
                v1m_id = i

if v1m_id is None:
    print("Icon V1-M not found!")
    exit(1)

print(f"\nOpening Icon V1-M on device {v1m_id}...")

# Open device
handle = ctypes.c_void_p()
result = winmm.midiInOpen(
    ctypes.byref(handle),
    v1m_id,
    callback,
    None,
    CALLBACK_FUNCTION
)

if result != 0:
    print(f"Failed to open: error {result}")
    exit(1)

print("Device opened!")

# Start receiving
result = winmm.midiInStart(handle)
if result != 0:
    print(f"Failed to start: error {result}")
    winmm.midiInClose(handle)
    exit(1)

print("Started receiving!")
print("\nMove a fader on the V1-M (press Ctrl+C to stop)...\n")

try:
    while True:
        time.sleep(0.1)
except KeyboardInterrupt:
    print(f"\n\nReceived {len(received)} messages")

winmm.midiInStop(handle)
winmm.midiInClose(handle)
print("Closed")
