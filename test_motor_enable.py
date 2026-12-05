"""
Try to enable Icon V1-M motorized faders with initialization
"""
import ctypes
import time
from ctypes import wintypes

winmm = ctypes.windll.winmm

# Open MIDI output
h_midi_out = wintypes.HANDLE()
result = winmm.midiOutOpen(ctypes.byref(h_midi_out), 0, 0, 0, 0)
if result != 0:
    print(f"Failed to open MIDI output: {result}")
    exit(1)

print("=" * 70)
print("Icon V1-M Motor Enable Test")
print("=" * 70)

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
    print("\n1. Sending Mackie Control handshake...")
    # Try MCU device query
    send_sysex([0xF0, 0x00, 0x00, 0x66, 0x14, 0x00, 0xF7])
    time.sleep(0.2)
    
    print("2. Sending motor enable (if exists)...")
    # Some devices need motor enable
    send_sysex([0xF0, 0x00, 0x00, 0x66, 0x14, 0x0A, 0x01, 0xF7])
    time.sleep(0.2)
    
    print("3. Testing fader 1 with Pitch Bend...")
    # Now try pitch bend
    for position in [0, 8191, 16383]:
        lsb = position & 0x7F
        msb = (position >> 7) & 0x7F
        msg = 0xE0 | (lsb << 8) | (msb << 16)
        print(f"   Position {position}: 0x{msg:08X}")
        winmm.midiOutShortMsg(h_midi_out, msg)
        time.sleep(1)
    
    print("\n4. Trying fader touch mode...")
    # Try setting fader touch mode (some devices need this)
    send_sysex([0xF0, 0x00, 0x00, 0x66, 0x14, 0x0F, 0x00, 0xF7])
    time.sleep(0.2)
    
    print("5. Testing again after touch mode...")
    for position in [0, 16383]:
        lsb = position & 0x7F
        msb = (position >> 7) & 0x7F
        msg = 0xE0 | (lsb << 8) | (msb << 16)
        print(f"   Position {position}: 0x{msg:08X}")
        winmm.midiOutShortMsg(h_midi_out, msg)
        time.sleep(1)
    
    print("\n" + "=" * 70)
    print("Did the faders move?")
    print("  NO → Motorized faders likely require:")
    print("       • iMAP software configuration")
    print("       • DAW mode 2 or 3")
    print("       • USB connection to specific DAW software")
    print("\nIcon V1-M motorized faders may only work when connected to")
    print("supported DAW software (Bitwig, Logic, etc.)")

finally:
    winmm.midiOutClose(h_midi_out)
    print("\nMIDI device closed")
