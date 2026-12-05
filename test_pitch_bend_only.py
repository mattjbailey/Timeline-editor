"""
Icon V1-M Pitch Bend Test (Method 1 Only)
Tests only Pitch Bend messages to confirm motor control works.
"""
import ctypes
import time
import sys

# Windows MIDI constants
CALLBACK_FUNCTION = 0x00030000

# Load Windows multimedia library
winmm = ctypes.windll.winmm

# MIDI callback function type
MIDI_CALLBACK = ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_uint, 
                                 ctypes.c_void_p, ctypes.c_ulong, ctypes.c_ulong)

received_messages = []

def midi_in_callback(hMidiIn, wMsg, dwInstance, dwParam1, dwParam2):
    """Callback for incoming MIDI messages"""
    if wMsg == 0x3C3:  # MIM_DATA
        status = dwParam1 & 0xFF
        data1 = (dwParam1 >> 8) & 0xFF
        data2 = (dwParam1 >> 16) & 0xFF
        timestamp = dwParam2
        
        message_type = status & 0xF0
        channel = status & 0x0F
        
        msg_info = {
            'timestamp': timestamp,
            'status': status,
            'data1': data1,
            'data2': data2,
            'channel': channel,
            'type': message_type
        }
        
        # Decode message type
        if message_type == 0xB0:
            msg_info['name'] = 'Control Change'
            print(f"  CC Ch{channel}: CC#{data1}={data2}")
        elif message_type == 0xE0:
            msg_info['name'] = 'Pitch Bend'
            msg_info['pitch_value'] = data1 + (data2 << 7)
            print(f"  Pitch Bend Ch{channel}: {msg_info['pitch_value']}")
        else:
            msg_info['name'] = 'Other'
        
        received_messages.append(msg_info)

callback = MIDI_CALLBACK(midi_in_callback)

def open_midi_input(device_id):
    """Open MIDI input device"""
    handle = ctypes.c_void_p()
    result = winmm.midiInOpen(
        ctypes.byref(handle),
        device_id,
        callback,
        None,
        CALLBACK_FUNCTION
    )
    if result != 0:
        raise Exception(f"Failed to open MIDI input: {result}")
    
    winmm.midiInStart(handle)
    return handle

def open_midi_output(device_id):
    """Open MIDI output device"""
    handle = ctypes.c_void_p()
    result = winmm.midiOutOpen(
        ctypes.byref(handle),
        device_id,
        None,
        None,
        0
    )
    if result != 0:
        raise Exception(f"Failed to open MIDI output: {result}")
    return handle

def send_pitch_bend(out_handle, channel, value_14bit):
    """Send a Pitch Bend message (14-bit value)"""
    lsb = value_14bit & 0x7F
    msb = (value_14bit >> 7) & 0x7F
    status = 0xE0 | channel
    
    message = status | (lsb << 8) | (msb << 16)
    result = winmm.midiOutShortMsg(out_handle, message)
    
    return result == 0

def list_midi_devices():
    """List available MIDI devices"""
    num_in = winmm.midiInGetNumDevs()
    num_out = winmm.midiOutGetNumDevs()
    
    print(f"\n=== MIDI Input Devices ({num_in}) ===")
    class MIDIINCAPS(ctypes.Structure):
        _fields_ = [
            ("wMid", ctypes.c_ushort),
            ("wPid", ctypes.c_ushort),
            ("vDriverVersion", ctypes.c_uint),
            ("szPname", ctypes.c_wchar * 32),
            ("dwSupport", ctypes.c_uint)
        ]
    
    in_devices = []
    for i in range(num_in):
        caps = MIDIINCAPS()
        if winmm.midiInGetDevCapsW(i, ctypes.byref(caps), ctypes.sizeof(caps)) == 0:
            print(f"  [{i}] {caps.szPname}")
            in_devices.append((i, caps.szPname))
    
    print(f"\n=== MIDI Output Devices ({num_out}) ===")
    class MIDIOUTCAPS(ctypes.Structure):
        _fields_ = [
            ("wMid", ctypes.c_ushort),
            ("wPid", ctypes.c_ushort),
            ("vDriverVersion", ctypes.c_uint),
            ("szPname", ctypes.c_wchar * 32),
            ("wTechnology", ctypes.c_ushort),
            ("wVoices", ctypes.c_ushort),
            ("wNotes", ctypes.c_ushort),
            ("wChannelMask", ctypes.c_ushort),
            ("dwSupport", ctypes.c_uint)
        ]
    
    out_devices = []
    for i in range(num_out):
        caps = MIDIOUTCAPS()
        if winmm.midiOutGetDevCapsW(i, ctypes.byref(caps), ctypes.sizeof(caps)) == 0:
            print(f"  [{i}] {caps.szPname}")
            out_devices.append((i, caps.szPname))
    
    return in_devices, out_devices

def main():
    print("="*60)
    print("Icon V1-M Pitch Bend Test (CONFIRMED METHOD)")
    print("="*60)
    
    # List devices
    in_devices, out_devices = list_midi_devices()
    
    if not in_devices or not out_devices:
        print("\nNo MIDI devices found!")
        return
    
    # Find Icon V1-M
    v1m_in = None
    v1m_out = None
    
    for i, name in in_devices:
        if "icon" in name.lower() or "v1-m" in name.lower() or "v1m" in name.lower():
            v1m_in = i
            print(f"\n✓ Found V1-M input: [{i}] {name}")
            break
    
    for i, name in out_devices:
        if "icon" in name.lower() or "v1-m" in name.lower() or "v1m" in name.lower():
            v1m_out = i
            print(f"✓ Found V1-M output: [{i}] {name}")
            break
    
    if v1m_in is None or v1m_out is None:
        print("\n✗ Icon V1-M not found!")
        return
    
    # Open devices
    print(f"\nOpening devices...")
    in_handle = open_midi_input(v1m_in)
    out_handle = open_midi_output(v1m_out)
    print(f"✓ Devices opened")
    
    print(f"\n{'='*60}")
    print(f"PITCH BEND TEST MODE")
    print(f"{'='*60}")
    print(f"Instructions:")
    print(f"  1. Move a fader on your Icon V1-M")
    print(f"  2. Watch the fader move back automatically")
    print(f"  3. Press Enter to test another fader")
    print(f"  4. Type 'quit' to exit")
    print(f"{'='*60}\n")
    
    try:
        while True:
            # Clear message buffer
            received_messages.clear()
            
            print("Move a fader now...")
            
            # Wait for fader movement
            start_time = time.time()
            detected_fader = None
            
            while time.time() - start_time < 5.0:  # 5 second timeout
                time.sleep(0.05)
                
                # Check for fader movement
                for msg in received_messages:
                    if msg['name'] == 'Pitch Bend' or (msg['name'] == 'Control Change' and msg['data1'] == 0):
                        detected_fader = msg
                        break
                
                if detected_fader:
                    break
            
            if not detected_fader:
                print("No fader detected. Try again or type 'quit'")
                response = input("\nPress Enter to continue (or 'quit'): ").strip().lower()
                if response == 'quit':
                    break
                continue
            
            # Found a fader!
            channel = detected_fader['channel']
            
            if detected_fader['name'] == 'Pitch Bend':
                current_value = detected_fader['pitch_value']
            else:
                current_value = detected_fader['data2'] * 128
            
            print(f"\n{'='*60}")
            print(f"DETECTED: Fader on Channel {channel}")
            print(f"Current Position: {current_value} (14-bit)")
            print(f"{'='*60}")
            
            # Test three positions
            test_positions = [
                (0, "BOTTOM (0)"),
                (8192, "MIDDLE (8192)"),
                (16383, "TOP (16383)")
            ]
            
            for target_value, label in test_positions:
                print(f"\nSending Pitch Bend to move fader to {label}...")
                print(f"  Channel: {channel}")
                print(f"  Value: {target_value}")
                print(f"  LSB: {target_value & 0x7F}")
                print(f"  MSB: {(target_value >> 7) & 0x7F}")
                print(f"  Message: 0xE{channel:X} {target_value & 0x7F:02X} {(target_value >> 7) & 0x7F:02X}")
                
                success = send_pitch_bend(out_handle, channel, target_value)
                
                if success:
                    print(f"  ✓ Sent successfully")
                else:
                    print(f"  ✗ Failed to send")
                
                time.sleep(1.5)  # Wait to see fader move
            
            print(f"\n{'='*60}")
            print(f"Did the fader move to all three positions?")
            response = input("Press Enter to test another fader (or 'quit'): ").strip().lower()
            if response == 'quit':
                break
            print(f"\n")
    
    except KeyboardInterrupt:
        print(f"\n\nExiting...")
    
    finally:
        # Cleanup
        winmm.midiInStop(in_handle)
        winmm.midiInClose(in_handle)
        winmm.midiOutClose(out_handle)
        print("✓ Closed MIDI devices")

if __name__ == "__main__":
    main()
