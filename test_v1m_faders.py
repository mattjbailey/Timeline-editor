"""
Test Icon V1-M Fader MIDI Input
Shows raw MIDI data to diagnose fader channel identification
"""
import ctypes
import ctypes.wintypes
import time
from collections import defaultdict

# Track last seen values per fader
last_values = {}
fader_history = defaultdict(list)

def get_midi_devices():
    """Get list of MIDI input devices."""
    winmm = ctypes.windll.winmm
    num_devs = winmm.midiInGetNumDevs()
    
    class MIDIINCAPS(ctypes.Structure):
        _fields_ = [
            ("wMid", ctypes.wintypes.WORD),
            ("wPid", ctypes.wintypes.WORD),
            ("vDriverVersion", ctypes.wintypes.DWORD),
            ("szPname", ctypes.c_wchar * 32),
            ("dwSupport", ctypes.wintypes.DWORD),
        ]
    
    devices = []
    for i in range(num_devs):
        caps = MIDIINCAPS()
        res = winmm.midiInGetDevCapsW(i, ctypes.byref(caps), ctypes.sizeof(caps))
        if res == 0:
            devices.append((i, caps.szPname))
    return devices

def test_v1m_faders():
    """Test V1-M fader input and show what makes each fader unique."""
    winmm = ctypes.windll.winmm
    
    # List devices
    print("=" * 80)
    print("ICON V1-M FADER TEST")
    print("=" * 80)
    print("\nAvailable MIDI Input Devices:")
    devices = get_midi_devices()
    for i, name in devices:
        print(f"  [{i}] {name}")
    
    if not devices:
        print("\nNo MIDI devices found!")
        return
    
    # Select device
    print("\nEnter device number to test (or press Enter for device 0): ", end="")
    choice = input().strip()
    device_id = int(choice) if choice else 0
    
    print(f"\nConnecting to device {device_id}...")
    print("\n" + "=" * 80)
    print("INSTRUCTIONS:")
    print("  1. Move FADER 1 on your Icon V1-M")
    print("  2. Then move FADER 2")
    print("  3. Then move FADER 3, etc.")
    print("\n  Watch the 'Unique ID' column - each fader should have a DIFFERENT ID")
    print("  Press Ctrl+C to stop")
    print("=" * 80)
    print()
    
    # Define callback
    DWORD_PTR = ctypes.c_size_t
    CALLBACK = ctypes.WINFUNCTYPE(None, ctypes.wintypes.HANDLE, ctypes.wintypes.UINT, 
                                  DWORD_PTR, DWORD_PTR, DWORD_PTR)
    
    def midi_callback(hMidiIn, wMsg, dwInstance, dwParam1, dwParam2):
        MIM_DATA = 0x3C3
        
        if wMsg == MIM_DATA:
            msg = dwParam1
            status = msg & 0xFF
            data1 = (msg >> 8) & 0xFF
            data2 = (msg >> 16) & 0xFF
            status_type = status & 0xF0
            channel = status & 0x0F
            
            # Check if this is a pitch bend message (V1-M faders use pitch bend)
            if status_type == 0xE0:
                # Pitch bend: 14-bit value from data1 (LSB) and data2 (MSB)
                pb_value = (data2 << 7) | data1
                fader_num = channel + 1  # 1-indexed
                unique_id = f"pb:{fader_num}"
                
                # Format output
                print(f"  Status: 0x{status:02X}  |  Type: 0xE0 (Pitch Bend)  |  "
                      f"Channel: {channel}  |  Fader #: {fader_num}  |  "
                      f"Value: {pb_value:5d}/16383  |  Unique ID: {unique_id}")
                
                last_values[unique_id] = pb_value
                fader_history[unique_id].append(pb_value)
            
            # Check for CC messages (some MIDI controllers use CC for faders)
            elif status_type == 0xB0:
                cc_num = data1
                cc_value = data2
                unique_id = f"cc:{cc_num}"
                
                print(f"  Status: 0x{status:02X}  |  Type: 0xB0 (CC)  |  "
                      f"Channel: {channel}  |  CC#: {cc_num:3d}  |  "
                      f"Value: {cc_value:3d}/127  |  Unique ID: {unique_id}")
                
                last_values[unique_id] = cc_value
                fader_history[unique_id].append(cc_value)
            
            # Check for Note On (some controllers use notes)
            elif status_type == 0x90 and data2 > 0:
                note_num = data1
                velocity = data2
                unique_id = f"note:{note_num}"
                
                print(f"  Status: 0x{status:02X}  |  Type: 0x90 (Note On)  |  "
                      f"Channel: {channel}  |  Note: {note_num:3d}  |  "
                      f"Velocity: {velocity:3d}  |  Unique ID: {unique_id}")
    
    # Create callback reference
    callback_func = CALLBACK(midi_callback)
    
    # Open MIDI device
    hIn = ctypes.c_void_p()
    res = winmm.midiInOpen(ctypes.byref(hIn), device_id, callback_func, 0, 0x00030000)
    if res != 0:
        print(f"ERROR: Failed to open MIDI device {device_id}, error code={res}")
        return
    
    # Start receiving
    res = winmm.midiInStart(hIn)
    if res != 0:
        winmm.midiInClose(hIn)
        print(f"ERROR: Failed to start MIDI input, error code={res}")
        return
    
    print("✓ Connected! Move your faders now...\n")
    
    try:
        while True:
            time.sleep(0.1)
    except KeyboardInterrupt:
        print("\n\n" + "=" * 80)
        print("SUMMARY")
        print("=" * 80)
        print(f"\nDetected {len(last_values)} unique fader(s):")
        for unique_id, value in sorted(last_values.items()):
            count = len(fader_history[unique_id])
            print(f"  {unique_id:12s} - Last value: {value:5d}  (moved {count} times)")
        
        if len(last_values) == 1:
            print("\n⚠️  WARNING: Only ONE unique fader detected!")
            print("   If you moved multiple faders, they're all sending the same ID.")
            print("   This means your Icon V1-M might be misconfigured or in the wrong mode.")
        elif len(last_values) > 1:
            print(f"\n✓ SUCCESS: Detected {len(last_values)} unique faders!")
            print("   Each fader has a different Unique ID - MIDI learning should work.")
            print("   The issue might be in the application's fader mapping code.")
        
        print("\n" + "=" * 80)
    finally:
        winmm.midiInStop(hIn)
        winmm.midiInClose(hIn)
        print("\nMIDI device closed.")

if __name__ == "__main__":
    test_v1m_faders()
