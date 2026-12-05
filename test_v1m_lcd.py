"""
Test different SysEx messages to update Icon V1-M LCD displays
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
        print(f"  Failed to prepare header: {result}")
        return False
    
    # Send long message
    result = winmm.midiOutLongMsg(h_midi_out, ctypes.byref(header), ctypes.sizeof(header))
    if result != 0:
        print(f"  Failed to send message: {result}")
        return False
    
    # Wait for completion
    timeout = 100
    while (header.dwFlags & 0x00000001) == 0 and timeout > 0:  # MHDR_DONE
        time.sleep(0.01)
        timeout -= 1
    
    # Unprepare header
    winmm.midiOutUnprepareHeader(h_midi_out, ctypes.byref(header), ctypes.sizeof(header))
    return True

def test_mcu_protocol():
    """Test Mackie Control Universal protocol with different device IDs"""
    print("\n=== Testing Mackie Control Universal Protocol ===")
    
    # Try different device IDs (0x10-0x17 is common range)
    for device_id in [0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17]:
        print(f"\nDevice ID: 0x{device_id:02X}")
        
        # Update LCD for fader 1 (position 0) with "TEST"
        text = "TEST   "  # 7 characters
        position = 0
        
        # F0 00 00 66 [device_id] 12 [position] [text] F7
        sysex = [0xF0, 0x00, 0x00, 0x66, device_id, 0x12, position]
        sysex.extend([ord(c) for c in text])
        sysex.append(0xF7)
        
        print(f"  Sending: {' '.join(f'{b:02X}' for b in sysex)}")
        if send_sysex(sysex):
            print("  Sent successfully")
            time.sleep(0.5)

def test_roland_protocol():
    """Test Roland/Generic SysEx for LCD"""
    print("\n=== Testing Roland/Generic Protocol ===")
    
    # Try simple text display commands
    for device_id in [0x41, 0x42, 0x7F]:  # Roland, Generic
        print(f"\nDevice ID: 0x{device_id:02X}")
        text = "TEST"
        
        # F0 [device_id] [model] [command] [data] F7
        sysex = [0xF0, device_id, 0x00, 0x00, 0x01]  # Basic display command
        sysex.extend([ord(c) for c in text])
        sysex.append(0xF7)
        
        print(f"  Sending: {' '.join(f'{b:02X}' for b in sysex)}")
        if send_sysex(sysex):
            print("  Sent successfully")
            time.sleep(0.5)

def test_simple_text():
    """Test simple SysEx text commands"""
    print("\n=== Testing Simple Text Commands ===")
    
    text = "TEST"
    
    # Try various simple formats
    formats = [
        [0xF0, 0x00, 0x00, 0x00],  # Minimal header
        [0xF0, 0x7E, 0x00, 0x06],  # Universal Non-Real Time
        [0xF0, 0x7F, 0x00, 0x01],  # Universal Real Time
    ]
    
    for i, header in enumerate(formats):
        print(f"\nFormat {i+1}: {' '.join(f'{b:02X}' for b in header)}")
        sysex = header[:]
        sysex.extend([ord(c) for c in text])
        sysex.append(0xF7)
        
        print(f"  Sending: {' '.join(f'{b:02X}' for b in sysex)}")
        if send_sysex(sysex):
            print("  Sent successfully")
            time.sleep(0.5)

# Run all tests
try:
    print("Testing Icon V1-M LCD update commands...")
    print("Watch your Icon V1-M LCD displays - they should change if any format works")
    print("\nPress Ctrl+C to stop\n")
    
    test_mcu_protocol()
    test_roland_protocol()
    test_simple_text()
    
    print("\n=== Tests Complete ===")
    print("Did any of the LCD displays change?")
    print("If yes, note which device ID/format worked!")

finally:
    winmm.midiOutClose(h_midi_out)
    print("\nMIDI device closed")
