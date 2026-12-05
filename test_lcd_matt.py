"""
Quick test to display "Matt" on Icon V1-M large LCD
"""
import ctypes
import time
from ctypes import wintypes

# Windows MIDI API
winmm = ctypes.windll.winmm

# Open MIDI output device
h_midi_out = wintypes.HANDLE()
result = winmm.midiOutOpen(ctypes.byref(h_midi_out), 0, 0, 0, 0)
if result != 0:
    print(f"Failed to open MIDI output device: {result}")
    exit(1)

print("MIDI output device opened successfully")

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
    """Send a SysEx message"""
    buffer = ctypes.create_string_buffer(bytes(data))
    header = MIDIHDR()
    header.lpData = ctypes.cast(buffer, ctypes.POINTER(ctypes.c_char))
    header.dwBufferLength = len(data)
    header.dwFlags = 0
    
    # Prepare header
    result = winmm.midiOutPrepareHeader(h_midi_out, ctypes.byref(header), ctypes.sizeof(header))
    if result != 0:
        print(f"Failed to prepare header: {result}")
        return False
    
    # Send long message
    result = winmm.midiOutLongMsg(h_midi_out, ctypes.byref(header), ctypes.sizeof(header))
    if result != 0:
        print(f"Failed to send message: {result}")
        return False
    
    # Wait for completion
    timeout = 100
    while (header.dwFlags & 0x00000001) == 0 and timeout > 0:
        time.sleep(0.01)
        timeout -= 1
    
    # Unprepare header
    winmm.midiOutUnprepareHeader(h_midi_out, ctypes.byref(header), ctypes.sizeof(header))
    return True

try:
    # Update fader 1 display to show "Matt"
    text = "Matt   "  # Pad to 7 characters
    position = 0  # Fader 1 position
    
    # F0 00 00 66 14 12 [position] [text] F7
    sysex = [0xF0, 0x00, 0x00, 0x66, 0x14, 0x12, position]
    sysex.extend([ord(c) for c in text])
    sysex.append(0xF7)
    
    print(f"\nSending 'Matt' to fader 1 large display...")
    print(f"SysEx: {' '.join(f'{b:02X}' for b in sysex)}")
    
    if send_sysex(sysex):
        print("✓ Sent successfully!")
        print("\nCheck the large display above fader 1 on your Icon V1-M")
        print("It should now show: Matt")
    else:
        print("✗ Failed to send")

finally:
    winmm.midiOutClose(h_midi_out)
    print("\nMIDI device closed")
