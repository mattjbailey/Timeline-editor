"""
Test Icon V1-M LCD displays using Mackie Control and HUI protocols
The V1-M has 3 DAW modes - make sure it's in the right mode!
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
    """Send a SysEx message"""
    buffer = ctypes.create_string_buffer(bytes(data))
    header = MIDIHDR()
    header.lpData = ctypes.cast(buffer, ctypes.POINTER(ctypes.c_char))
    header.dwBufferLength = len(data)
    header.dwFlags = 0
    
    result = winmm.midiOutPrepareHeader(h_midi_out, ctypes.byref(header), ctypes.sizeof(header))
    if result != 0:
        return False
    
    result = winmm.midiOutLongMsg(h_midi_out, ctypes.byref(header), ctypes.sizeof(header))
    if result != 0:
        return False
    
    timeout = 100
    while (header.dwFlags & 0x00000001) == 0 and timeout > 0:
        time.sleep(0.01)
        timeout -= 1
    
    winmm.midiOutUnprepareHeader(h_midi_out, ctypes.byref(header), ctypes.sizeof(header))
    return True

def test_mackie_control_extended():
    """Test Mackie Control with all device IDs and display commands"""
    print("\n╔══════════════════════════════════════════════════════════════════════╗")
    print("║  TEST 1: Mackie Control Protocol - Extended Commands                ║")
    print("╚══════════════════════════════════════════════════════════════════════╝")
    
    # Test all Mackie device IDs (0x10-0x17 for XT units)
    for device_id in [0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17]:
        print(f"\n--- Device ID: 0x{device_id:02X} ---")
        
        # Test different LCD commands
        commands = [
            (0x12, "LCD Update"),
            (0x13, "LCD Update Alt"),
            (0x1A, "Version Request"),
            (0x20, "LCD Line 1"),
            (0x21, "LCD Line 2"),
        ]
        
        for cmd, desc in commands:
            # Try updating fader 1 position
            text = "TEST1  "[:7]
            position = 0
            
            sysex = [0xF0, 0x00, 0x00, 0x66, device_id, cmd, position]
            sysex.extend([ord(c) for c in text])
            sysex.append(0xF7)
            
            print(f"  {desc} (0x{cmd:02X}): ", end="")
            if send_sysex(sysex):
                print("✓ Sent")
            else:
                print("✗ Failed")
            time.sleep(0.1)

def test_hui_protocol():
    """Test HUI protocol for LCD displays"""
    print("\n╔══════════════════════════════════════════════════════════════════════╗")
    print("║  TEST 2: HUI Protocol - Display Commands                            ║")
    print("╚══════════════════════════════════════════════════════════════════════╝")
    
    # HUI uses manufacturer ID 00 00 66 05 00
    print("\nHUI Display Zone Updates...")
    
    # HUI display zones
    zones = [
        (0x10, "Channel 1 Name Top"),
        (0x11, "Channel 2 Name Top"),
        (0x12, "Channel 3 Name Top"),
        (0x13, "Channel 4 Name Top"),
        (0x14, "Channel 5 Name Top"),
        (0x15, "Channel 6 Name Top"),
        (0x16, "Channel 7 Name Top"),
        (0x17, "Channel 8 Name Top"),
        (0x18, "Channel 9 Name Top"),
        (0x20, "Channel 1 Name Bottom"),
        (0x21, "Channel 2 Name Bottom"),
    ]
    
    for zone, desc in zones:
        text = "TEST"[:4]  # HUI typically uses 4 chars per zone
        
        # HUI SysEx: F0 00 00 66 05 00 [zone] [text] F7
        sysex = [0xF0, 0x00, 0x00, 0x66, 0x05, 0x00, zone]
        sysex.extend([ord(c) for c in text])
        sysex.append(0xF7)
        
        print(f"  Zone 0x{zone:02X} ({desc}): ", end="")
        if send_sysex(sysex):
            print("✓ Sent")
        else:
            print("✗ Failed")
        time.sleep(0.1)

def test_mackie_display_types():
    """Test different Mackie display update types"""
    print("\n╔══════════════════════════════════════════════════════════════════════╗")
    print("║  TEST 3: Mackie Control - Display Update Types                      ║")
    print("╚══════════════════════════════════════════════════════════════════════╝")
    
    print("\nTrying 7-segment display updates (might be the small 'ch01' displays)...")
    
    # Try 7-segment display commands (might be the small displays)
    # Some Mackie controllers use separate commands for 7-segment displays
    
    for channel in range(1, 10):
        # Try channel display commands
        text = f"CH{channel}"[:4]
        
        # Various possible 7-segment/small display commands
        for cmd in [0x10, 0x11, 0x1F, 0x30, 0x31, 0x40, 0x41]:
            sysex = [0xF0, 0x00, 0x00, 0x66, 0x14, cmd, channel - 1]
            sysex.extend([ord(c) for c in text])
            sysex.append(0xF7)
            
            if send_sysex(sysex):
                time.sleep(0.05)
        
        print(f"  Channel {channel}: Tested multiple commands")

def test_full_display_update():
    """Test updating the entire display at once"""
    print("\n╔══════════════════════════════════════════════════════════════════════╗")
    print("║  TEST 4: Full Display Update                                        ║")
    print("╚══════════════════════════════════════════════════════════════════════╝")
    
    print("\nUpdating all 9 faders on large display...")
    
    # Update positions 0-62 (9 faders × 7 chars each)
    fader_names = ["FADER1 ", "FADER2 ", "FADER3 ", "FADER4 ", "FADER5 ", 
                   "FADER6 ", "FADER7 ", "FADER8 ", "FADER9 "]
    
    for i, name in enumerate(fader_names):
        position = i * 7
        sysex = [0xF0, 0x00, 0x00, 0x66, 0x14, 0x12, position]
        sysex.extend([ord(c) for c in name])
        sysex.append(0xF7)
        
        print(f"  Fader {i+1} (pos {position}): {name.strip()}", end=" ")
        if send_sysex(sysex):
            print("✓")
        else:
            print("✗")
        time.sleep(0.1)

def test_lower_display_line():
    """Test the lower display line (positions 56+)"""
    print("\n╔══════════════════════════════════════════════════════════════════════╗")
    print("║  TEST 5: Lower Display Line (might be small displays)               ║")
    print("╚══════════════════════════════════════════════════════════════════════╝")
    
    print("\nTrying lower display line positions 56-62...")
    
    for i in range(9):
        text = f"CH{i+1:02d}"[:4] + "   "  # Pad to 7 chars
        position = 56 + (i * 7)  # Lower line starts at 56
        
        sysex = [0xF0, 0x00, 0x00, 0x66, 0x14, 0x12, position]
        sysex.extend([ord(c) for c in text])
        sysex.append(0xF7)
        
        print(f"  Position {position}: {text.strip()}", end=" ")
        if send_sysex(sysex):
            print("✓")
        else:
            print("✗")
        time.sleep(0.1)

# Run all tests
try:
    print("\nTesting Icon V1-M LCD Displays")
    print("Make sure your V1-M is in the correct DAW mode!")
    print("Watch BOTH the large display AND the small 'ch01' style displays\n")
    
    input("Press Enter to start TEST 1 (Mackie Control Extended)...")
    test_mackie_control_extended()
    
    input("\nPress Enter to start TEST 2 (HUI Protocol)...")
    test_hui_protocol()
    
    input("\nPress Enter to start TEST 3 (Display Types)...")
    test_mackie_display_types()
    
    input("\nPress Enter to start TEST 4 (Full Display Update)...")
    test_full_display_update()
    
    input("\nPress Enter to start TEST 5 (Lower Display Line)...")
    test_lower_display_line()
    
    print("\n" + "=" * 70)
    print("║  TESTS COMPLETE!                                                    ║")
    print("=" * 70)
    print("\nDid you see any changes on:")
    print("  1. The large display? (Which test?)")
    print("  2. The small 'ch01' displays? (Which test?)")
    print("\nPlease report which tests worked!")

finally:
    winmm.midiOutClose(h_midi_out)
    print("\nMIDI device closed")
