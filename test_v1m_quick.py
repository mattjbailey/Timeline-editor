"""
Quick test for DAW 2 and DAW 3 modes
"""
import ctypes
import time
from ctypes import wintypes

winmm = ctypes.windll.winmm
h_midi_out = wintypes.HANDLE()
result = winmm.midiOutOpen(ctypes.byref(h_midi_out), 0, 0, 0, 0)
if result != 0:
    exit(1)

class MIDIHDR(ctypes.Structure):
    _fields_ = [
        ("lpData", ctypes.POINTER(ctypes.c_char)),
        ("dwBufferLength", wintypes.DWORD),
        ("dwBytesRecorded", wintypes.DWORD),
        ("dwUser", ctypes.POINTER(wintypes.DWORD)),
        ("dwFlags", wintypes.DWORD),
        ("lpNext", ctypes.c_void_p),
        ("reserved", wintypes.DWORD),
        ("dwOffset", wintypes.DWORD),
        ("dwReserved", wintypes.DWORD * 4)
    ]

def send_sysex(data):
    buffer = ctypes.create_string_buffer(bytes(data))
    header = MIDIHDR()
    header.lpData = ctypes.cast(buffer, ctypes.POINTER(ctypes.c_char))
    header.dwBufferLength = len(data)
    header.dwFlags = 0
    
    winmm.midiOutPrepareHeader(h_midi_out, ctypes.byref(header), ctypes.sizeof(header))
    winmm.midiOutLongMsg(h_midi_out, ctypes.byref(header), ctypes.sizeof(header))
    
    timeout = 100
    while (header.dwFlags & 0x00000001) == 0 and timeout > 0:
        time.sleep(0.01)
        timeout -= 1
    
    winmm.midiOutUnprepareHeader(h_midi_out, ctypes.byref(header), ctypes.sizeof(header))

try:
    mode = input("Which DAW mode is V1-M in now? (1, 2, or 3): ")
    
    print(f"\n{'='*70}")
    print(f"Testing DAW {mode} Mode")
    print('='*70)
    
    # Test the working protocol we found earlier
    for test_num, (device_id, pos) in enumerate([
        (0x14, 0), (0x10, 0), (0x11, 0), (0x15, 0),
        (0x14, 56), (0x10, 56)
    ], 1):
        text = f"DAW{mode}T{test_num}"[:7].ljust(7)
        sysex = [0xF0, 0x00, 0x00, 0x66, device_id, 0x12, pos]
        sysex.extend([ord(c) for c in text])
        sysex.append(0xF7)
        
        print(f"Test {test_num}: Dev=0x{device_id:02X} Pos={pos:2d} Text='{text.strip()}'")
        send_sysex(sysex)
        time.sleep(0.3)
    
    print(f"\n{'='*70}")
    worked = input("Did ANY test update the display? (yes/no): ").lower()
    
    if worked.startswith('y'):
        which = input("Which test number worked? ")
        print(f"\n✓ SUCCESS! DAW {mode} mode works with test #{which}")
    else:
        print(f"\n✗ DAW {mode} mode doesn't support LCD updates")
        print("Try switching to a different DAW mode and run this test again")

finally:
    winmm.midiOutClose(h_midi_out)
