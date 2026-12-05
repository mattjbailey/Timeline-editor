"""
Diagnose Icon V1-M mode and try initialization
"""
import ctypes
import time
from ctypes import wintypes
import threading

# Windows MIDI API
winmm = ctypes.windll.winmm

print("=" * 70)
print("Icon V1-M Mode Diagnostic")
print("=" * 70)

# MIDI Input callback
received_messages = []

@ctypes.WINFUNCTYPE(None, wintypes.HANDLE, wintypes.UINT, ctypes.POINTER(wintypes.DWORD), wintypes.DWORD, wintypes.DWORD)
def midi_in_callback(h_midi_in, w_msg, dw_instance, dw_param1, dw_param2):
    if w_msg == 0x3C3:  # MIM_DATA
        received_messages.append({
            'timestamp': time.time(),
            'data': dw_param1,
            'status': dw_param1 & 0xFF,
            'data1': (dw_param1 >> 8) & 0xFF,
            'data2': (dw_param1 >> 16) & 0xFF,
        })

# Open MIDI input
h_midi_in = wintypes.HANDLE()
result = winmm.midiInOpen(ctypes.byref(h_midi_in), 0, 
                          ctypes.cast(midi_in_callback, wintypes.LPVOID), 0, 0x30000)
if result == 0:
    winmm.midiInStart(h_midi_in)
    print("✓ MIDI input opened - listening for V1-M messages...")
else:
    print(f"✗ Failed to open MIDI input: {result}")

# Open MIDI output
h_midi_out = wintypes.HANDLE()
result = winmm.midiOutOpen(ctypes.byref(h_midi_out), 0, 0, 0, 0)
if result == 0:
    print("✓ MIDI output opened")
else:
    print(f"✗ Failed to open MIDI output: {result}")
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

def send_sysex(data, description=""):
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
    
    if description:
        print(f"  Sent: {description}")
        print(f"    {' '.join(f'{b:02X}' for b in data)}")
    
    return True

try:
    print("\n" + "=" * 70)
    print("STEP 1: Detect current V1-M mode")
    print("=" * 70)
    print("\nMove a fader on your Icon V1-M...")
    
    start_time = time.time()
    last_count = 0
    while time.time() - start_time < 5:
        if len(received_messages) > last_count:
            msg = received_messages[-1]
            status = msg['status']
            channel = status & 0x0F
            msg_type = status & 0xF0
            
            if msg_type == 0xB0:  # CC
                print(f"  CC: Channel {channel}, CC#{msg['data1']}, Value {msg['data2']}")
            elif msg_type == 0xE0:  # Pitch Bend
                print(f"  Pitch Bend: Channel {channel}, Value {msg['data1']} {msg['data2']}")
            elif msg_type == 0x90:  # Note On
                print(f"  Note On: Channel {channel}, Note {msg['data1']}, Velocity {msg['data2']}")
            
            last_count = len(received_messages)
        time.sleep(0.1)
    
    if len(received_messages) == 0:
        print("  ✗ No messages received - check MIDI connection!")
    else:
        print(f"\n  ✓ Received {len(received_messages)} messages")
    
    print("\n" + "=" * 70)
    print("STEP 2: Send device inquiry (Universal SysEx)")
    print("=" * 70)
    
    # Universal Device Inquiry
    inquiry = [0xF0, 0x7E, 0x7F, 0x06, 0x01, 0xF7]
    send_sysex(inquiry, "Universal Device Inquiry")
    time.sleep(0.5)
    
    print("\n" + "=" * 70)
    print("STEP 3: Send Mackie Control handshake/initialization")
    print("=" * 70)
    
    # Try Mackie Control device query
    mackie_queries = [
        ([0xF0, 0x00, 0x00, 0x66, 0x14, 0x00, 0xF7], "Mackie Device Query"),
        ([0xF0, 0x00, 0x00, 0x66, 0x10, 0x00, 0xF7], "Mackie XT1 Query"),
        ([0xF0, 0x00, 0x00, 0x66, 0x14, 0x1A, 0x00, 0xF7], "Mackie Version Request"),
    ]
    
    for sysex, desc in mackie_queries:
        send_sysex(sysex, desc)
        time.sleep(0.3)
    
    print("\n" + "=" * 70)
    print("STEP 4: Send HUI initialization")
    print("=" * 70)
    
    # HUI ping
    hui_init = [0xF0, 0x00, 0x00, 0x66, 0x05, 0x00, 0x00, 0xF7]
    send_sysex(hui_init, "HUI Ping")
    time.sleep(0.3)
    
    print("\n" + "=" * 70)
    print("STEP 5: Try display update AFTER initialization")
    print("=" * 70)
    
    # Now try the display update that supposedly worked before
    text = "TEST   "
    position = 0
    sysex = [0xF0, 0x00, 0x00, 0x66, 0x14, 0x12, position]
    sysex.extend([ord(c) for c in text])
    sysex.append(0xF7)
    
    send_sysex(sysex, "Display Update (Mackie 0x14)")
    time.sleep(0.5)
    
    # Try other device IDs
    for dev_id in [0x10, 0x11, 0x15]:
        sysex = [0xF0, 0x00, 0x00, 0x66, dev_id, 0x12, position]
        sysex.extend([ord(c) for c in text])
        sysex.append(0xF7)
        send_sysex(sysex, f"Display Update (Device 0x{dev_id:02X})")
        time.sleep(0.2)
    
    print("\n" + "=" * 70)
    print("STEP 6: Check which DAW mode is active")
    print("=" * 70)
    print("\nYour Icon V1-M has 3 DAW modes. Check the display:")
    print("  - Is it showing a mode indicator?")
    print("  - Try pressing the DAW MODE button to cycle through modes")
    print("  - Common modes: Mackie Control, HUI, Cubase, Logic, etc.")
    print("\nAfter changing the mode, you may need to:")
    print("  1. Disconnect and reconnect USB")
    print("  2. Run this test again")
    
    print("\n" + "=" * 70)
    print("Results Summary:")
    print("=" * 70)
    print(f"Messages received: {len(received_messages)}")
    print(f"Did the large display change? (Should show 'TEST')")
    print(f"Current DAW mode on V1-M: [Check the device]")

finally:
    winmm.midiInStop(h_midi_in)
    winmm.midiInClose(h_midi_in)
    winmm.midiOutClose(h_midi_out)
    print("\nMIDI devices closed")
