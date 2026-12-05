"""
Test Icon V1-M in DAW 1 mode - try different display protocols
"""
import ctypes
import time
from ctypes import wintypes

# Windows MIDI API
winmm = ctypes.windll.winmm

h_midi_out = wintypes.HANDLE()
result = winmm.midiOutOpen(ctypes.byref(h_midi_out), 0, 0, 0, 0)
if result != 0:
    print(f"Failed to open MIDI output: {result}")
    exit(1)

print("=" * 70)
print("Icon V1-M DAW 1 Mode - Display Test")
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

def send_sysex(data, desc=""):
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
    if desc:
        print(f"{desc}: {' '.join(f'{b:02X}' for b in data)}")
    return True

try:
    print("\nTEST 1: Try all variations for large display")
    print("-" * 70)
    
    # Try every reasonable combination
    test_num = 1
    for device_id in range(0x10, 0x18):  # 0x10-0x17
        for cmd in [0x12, 0x13, 0x14]:  # Different LCD commands
            for pos in [0, 56]:  # Upper/lower line
                text = f"T{test_num:02d}    "[:7]
                sysex = [0xF0, 0x00, 0x00, 0x66, device_id, cmd, pos]
                sysex.extend([ord(c) for c in text])
                sysex.append(0xF7)
                
                print(f"  Test {test_num}: Dev=0x{device_id:02X} Cmd=0x{cmd:02X} Pos={pos} Text='{text.strip()}'")
                send_sysex(sysex)
                time.sleep(0.15)
                test_num += 1
                
                if test_num > 10:
                    print("\n  ⏸️  Pausing - Check if any test worked so far...")
                    input("  Press Enter to continue...")
                    break
            if test_num > 10:
                break
        if test_num > 10:
            break
    
    print("\nTEST 2: Try without position byte")
    print("-" * 70)
    
    for device_id in [0x10, 0x14, 0x15]:
        text = "NOPOS  "
        # Try: F0 00 00 66 [dev] 12 [text] F7 (no position byte)
        sysex = [0xF0, 0x00, 0x00, 0x66, device_id, 0x12]
        sysex.extend([ord(c) for c in text])
        sysex.append(0xF7)
        
        print(f"  Dev 0x{device_id:02X}: {' '.join(f'{b:02X}' for b in sysex)}")
        send_sysex(sysex)
        time.sleep(0.3)
    
    print("\nTEST 3: Try with channel prefix")
    print("-" * 70)
    
    for channel in range(1, 10):
        text = f"CH{channel}    "[:7]
        # Try: F0 00 00 66 14 12 [channel-1] [position] [text] F7
        sysex = [0xF0, 0x00, 0x00, 0x66, 0x14, 0x12, channel-1, 0x00]
        sysex.extend([ord(c) for c in text])
        sysex.append(0xF7)
        
        print(f"  Channel {channel}: {text.strip()}")
        send_sysex(sysex)
        time.sleep(0.2)
    
    print("\nTEST 4: Try Icon-specific manufacturer ID")
    print("-" * 70)
    
    # Maybe Icon uses their own manufacturer ID?
    # Try some common ones
    for mfg_id in [[0x00, 0x20, 0x32], [0x00, 0x21, 0x09], [0x00, 0x01, 0x05]]:
        text = "ICON   "
        sysex = [0xF0] + mfg_id + [0x14, 0x12, 0x00]
        sysex.extend([ord(c) for c in text])
        sysex.append(0xF7)
        
        mfg_str = ' '.join(f'{b:02X}' for b in mfg_id)
        print(f"  Mfg ID {mfg_str}")
        send_sysex(sysex)
        time.sleep(0.3)
    
    print("\nTEST 5: Try Logic Control protocol")
    print("-" * 70)
    
    # Logic Control uses 0x66 but different structure
    text = "LOGIC  "
    sysex = [0xF0, 0x00, 0x00, 0x66, 0x10, 0x12, 0x00]  # Logic uses 0x10
    sysex.extend([ord(c) for c in text])
    sysex.append(0xF7)
    send_sysex(sysex, "  Logic Control")
    time.sleep(0.5)
    
    print("\n" + "=" * 70)
    print("RESULTS")
    print("=" * 70)
    print("\nDid ANY of the tests update the large display?")
    print("If yes, which test number showed the text?")
    print("\nIf NO tests worked:")
    print("  1. Try switching to DAW 2 mode (press DAW button)")
    print("  2. Or try DAW 3 mode")
    print("  3. The display might only be controllable in a specific mode")

finally:
    winmm.midiOutClose(h_midi_out)
    print("\nMIDI device closed")
