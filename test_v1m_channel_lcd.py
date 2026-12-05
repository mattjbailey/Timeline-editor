"""
Test updating Icon V1-M per-channel LCD screens
Now that we know SysEx works, let's target the smaller channel displays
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
    while (header.dwFlags & 0x00000001) == 0 and timeout > 0:
        time.sleep(0.01)
        timeout -= 1
    
    # Unprepare header
    winmm.midiOutUnprepareHeader(h_midi_out, ctypes.byref(header), ctypes.sizeof(header))
    return True

def test_channel_displays():
    """Test updating individual channel displays"""
    print("\n=== Testing Channel Display Updates ===")
    print("Watching for changes on the small 'ch01' type displays...\n")
    
    # In Mackie Control, there are different display areas
    # 0x12 = LCD display (what worked for the large screen)
    # Let's try different command types for the smaller displays
    
    device_ids = [0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17]
    
    # Try different positions (0-8 for channels 1-9)
    for channel in range(1, 10):
        print(f"\nTrying to update Channel {channel} display:")
        
        text = f"CH{channel:02d}"  # "CH01", "CH02", etc.
        
        # Try different command bytes
        for cmd in [0x12, 0x13, 0x14, 0x15, 0x20, 0x21]:
            for device_id in device_ids:
                # Position might be channel-1 or channel-1 * 7
                for pos_mult in [1, 7]:
                    position = (channel - 1) * pos_mult
                    
                    # F0 00 00 66 [device_id] [cmd] [position] [text] F7
                    sysex = [0xF0, 0x00, 0x00, 0x66, device_id, cmd, position]
                    sysex.extend([ord(c) for c in text])
                    sysex.append(0xF7)
                    
                    if send_sysex(sysex):
                        time.sleep(0.05)
        
        print(f"  Tested multiple formats for channel {channel}")
        time.sleep(0.3)

def test_simple_positions():
    """Test simple sequential positions"""
    print("\n=== Testing Simple Position Updates ===")
    print("Trying positions 56-63 (common for channel names in MCU)...\n")
    
    # In Mackie Control, positions 56-63 are often used for channel names
    for i in range(9):
        position = 56 + i  # Positions 56-64
        text = f"TST{i+1}"
        
        # Use device ID 0x14 (standard MCU)
        sysex = [0xF0, 0x00, 0x00, 0x66, 0x14, 0x12, position]
        sysex.extend([ord(c) for c in text])
        sysex.append(0xF7)
        
        print(f"Channel {i+1} (position {position}): {text}")
        send_sysex(sysex)
        time.sleep(0.2)

def test_bottom_displays():
    """Test lower display line"""
    print("\n=== Testing Lower Display Line ===")
    print("MCU often has upper/lower display lines...\n")
    
    # Try offset positions (upper line is 0-55, lower might be 56+)
    for channel in range(1, 10):
        text = f"F{channel} "[:4]  # 4 chars
        position = 55 + channel  # Try offset positions
        
        sysex = [0xF0, 0x00, 0x00, 0x66, 0x14, 0x12, position]
        sysex.extend([ord(c) for c in text])
        sysex.append(0xF7)
        
        print(f"Channel {channel} lower (position {position}): {text}")
        send_sysex(sysex)
        time.sleep(0.2)

# Run tests
try:
    print("Testing Icon V1-M channel display updates...")
    print("Watch the small 'ch01' style displays on your Icon V1-M\n")
    
    # Start with simple positions
    test_simple_positions()
    
    input("\nPress Enter to try lower display line...")
    test_bottom_displays()
    
    input("\nPress Enter to try comprehensive channel test...")
    test_channel_displays()
    
    print("\n=== Tests Complete ===")
    print("Did any of the small channel displays change?")
    print("If yes, which test/channel number showed the change?")

finally:
    winmm.midiOutClose(h_midi_out)
    print("\nMIDI device closed")
