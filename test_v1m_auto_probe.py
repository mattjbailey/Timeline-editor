"""
Icon V1-M Auto-Probe Test
Monitors MIDI input and automatically tests multiple output methods when fader moves.
"""
import ctypes
import time
import sys

# Windows MIDI constants
CALLBACK_FUNCTION = 0x00030000
MIDI_MAPPER = -1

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
        if message_type == 0x80:
            msg_info['name'] = 'Note Off'
        elif message_type == 0x90:
            msg_info['name'] = 'Note On'
        elif message_type == 0xB0:
            msg_info['name'] = 'Control Change'
        elif message_type == 0xE0:
            msg_info['name'] = 'Pitch Bend'
            # Calculate 14-bit pitch bend value
            msg_info['pitch_value'] = data1 + (data2 << 7)
        elif message_type == 0xF0:
            msg_info['name'] = 'System'
        else:
            msg_info['name'] = f'Unknown 0x{message_type:02X}'
        
        received_messages.append(msg_info)
        
        # Print immediately
        if msg_info['name'] == 'Pitch Bend':
            print(f"  [{timestamp:08d}] {msg_info['name']} Ch{channel}: Value={msg_info['pitch_value']} (0x{status:02X} {data1:02X} {data2:02X})")
        else:
            print(f"  [{timestamp:08d}] {msg_info['name']} Ch{channel}: {data1}, {data2} (0x{status:02X} {data1:02X} {data2:02X})")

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
    
    # Start receiving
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

def send_short_msg(out_handle, status, data1, data2):
    """Send a short MIDI message"""
    message = status | (data1 << 8) | (data2 << 16)
    result = winmm.midiOutShortMsg(out_handle, message)
    if result != 0:
        print(f"  ERROR sending message: {result}")
    return result == 0

def send_sysex(out_handle, data):
    """Send a SysEx message"""
    # Prepare MIDIHDR structure
    class MIDIHDR(ctypes.Structure):
        _fields_ = [
            ("lpData", ctypes.POINTER(ctypes.c_char)),
            ("dwBufferLength", ctypes.c_ulong),
            ("dwBytesRecorded", ctypes.c_ulong),
            ("dwUser", ctypes.POINTER(ctypes.c_ulong)),
            ("dwFlags", ctypes.c_ulong),
            ("lpNext", ctypes.c_void_p),
            ("reserved", ctypes.c_ulong),
            ("dwOffset", ctypes.c_ulong),
            ("dwReserved", ctypes.POINTER(ctypes.c_ulong))
        ]
    
    buffer = ctypes.create_string_buffer(bytes(data))
    header = MIDIHDR()
    header.lpData = ctypes.cast(buffer, ctypes.POINTER(ctypes.c_char))
    header.dwBufferLength = len(data)
    header.dwBytesRecorded = len(data)
    header.dwFlags = 0
    
    # Prepare the header
    result = winmm.midiOutPrepareHeader(out_handle, ctypes.byref(header), ctypes.sizeof(header))
    if result != 0:
        print(f"  ERROR preparing SysEx: {result}")
        return False
    
    # Send the message
    result = winmm.midiOutLongMsg(out_handle, ctypes.byref(header), ctypes.sizeof(header))
    if result != 0:
        print(f"  ERROR sending SysEx: {result}")
        winmm.midiOutUnprepareHeader(out_handle, ctypes.byref(header), ctypes.sizeof(header))
        return False
    
    # Wait for completion
    time.sleep(0.05)
    
    # Unprepare the header
    winmm.midiOutUnprepareHeader(out_handle, ctypes.byref(header), ctypes.sizeof(header))
    return True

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

def try_motor_methods(out_handle, channel, target_value):
    """Try various methods to move the motorized fader"""
    print(f"\n{'='*60}")
    print(f"ATTEMPTING TO MOVE FADER ON CHANNEL {channel} TO VALUE {target_value}")
    print(f"{'='*60}")
    
    results = []
    
    # Method 1: Pitch Bend (MCU standard)
    print(f"\n[Method 1] Pitch Bend (MCU Mode)")
    print(f"  Sending: 0xE{channel:X} with value {target_value} (LSB={target_value & 0x7F}, MSB={(target_value >> 7) & 0x7F})")
    success = send_short_msg(out_handle, 0xE0 | channel, target_value & 0x7F, (target_value >> 7) & 0x7F)
    results.append(("Pitch Bend", success))
    time.sleep(0.5)
    
    # Method 2: CC #0 (direct control)
    print(f"\n[Method 2] Control Change CC#0")
    cc_value = target_value >> 7  # Convert 14-bit to 7-bit
    print(f"  Sending: 0xB{channel:X} CC#0 Value={cc_value}")
    success = send_short_msg(out_handle, 0xB0 | channel, 0, cc_value)
    results.append(("CC #0", success))
    time.sleep(0.5)
    
    # Method 3: High-res CC (CC#0 + CC#32)
    print(f"\n[Method 3] High-Resolution CC (CC#0 + CC#32)")
    msb = (target_value >> 7) & 0x7F
    lsb = target_value & 0x7F
    print(f"  Sending: 0xB{channel:X} CC#0={msb}, then CC#32={lsb}")
    send_short_msg(out_handle, 0xB0 | channel, 0, msb)
    time.sleep(0.01)
    success = send_short_msg(out_handle, 0xB0 | channel, 32, lsb)
    results.append(("High-Res CC", success))
    time.sleep(0.5)
    
    # Method 4: CC #7 (Volume)
    print(f"\n[Method 4] Control Change CC#7 (Volume)")
    print(f"  Sending: 0xB{channel:X} CC#7 Value={cc_value}")
    success = send_short_msg(out_handle, 0xB0 | channel, 7, cc_value)
    results.append(("CC #7", success))
    time.sleep(0.5)
    
    # Method 5: Motor reset + position
    print(f"\n[Method 5] Motor Reset + Position")
    print(f"  Sending motor reset SysEx...")
    send_sysex(out_handle, [0xF0, 0x00, 0x00, 0x66, 0x14, 0x0A, 0x00, 0xF7])
    time.sleep(0.1)
    print(f"  Sending position via Pitch Bend...")
    success = send_short_msg(out_handle, 0xE0 | channel, target_value & 0x7F, (target_value >> 7) & 0x7F)
    results.append(("Reset + Pitch", success))
    time.sleep(0.5)
    
    # Method 6: Mackie handshake + motor enable + position
    print(f"\n[Method 6] Full MCU Init Sequence")
    print(f"  1. MCU Handshake...")
    send_sysex(out_handle, [0xF0, 0x00, 0x00, 0x66, 0x14, 0x00, 0xF7])
    time.sleep(0.1)
    print(f"  2. Motor Enable...")
    send_sysex(out_handle, [0xF0, 0x00, 0x00, 0x66, 0x14, 0x0A, 0x01, 0xF7])
    time.sleep(0.1)
    print(f"  3. Touch Mode Off...")
    send_sysex(out_handle, [0xF0, 0x00, 0x00, 0x66, 0x14, 0x0F, 0x00, 0xF7])
    time.sleep(0.1)
    print(f"  4. Sending position via Pitch Bend...")
    success = send_short_msg(out_handle, 0xE0 | channel, target_value & 0x7F, (target_value >> 7) & 0x7F)
    results.append(("Full MCU Init", success))
    time.sleep(0.5)
    
    # Method 7: Alternate pitch bend encoding
    print(f"\n[Method 7] Alternate Pitch Bend Encoding (center-based)")
    # Some devices expect center=8192, so try offset encoding
    centered_value = target_value - 8192
    print(f"  Sending: 0xE{channel:X} centered value {centered_value}")
    success = send_short_msg(out_handle, 0xE0 | channel, target_value & 0x7F, (target_value >> 7) & 0x7F)
    results.append(("Centered Pitch", success))
    time.sleep(0.5)
    
    print(f"\n{'='*60}")
    print(f"MOTOR TEST RESULTS:")
    print(f"{'='*60}")
    for method, success in results:
        status = "✓ Sent" if success else "✗ Failed"
        print(f"  {method:20s} : {status}")
    print(f"{'='*60}")
    print(f"\nDid the fader move? If yes, note which method worked!")

def main():
    print("="*60)
    print("Icon V1-M Auto-Probe Test")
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
        print("\n✗ Icon V1-M not found! Please select devices:")
        if v1m_in is None:
            v1m_in = int(input(f"  Input device ID (0-{len(in_devices)-1}): "))
        if v1m_out is None:
            v1m_out = int(input(f"  Output device ID (0-{len(out_devices)-1}): "))
    
    # Open devices
    print(f"\nOpening devices...")
    in_handle = open_midi_input(v1m_in)
    out_handle = open_midi_output(v1m_out)
    print(f"✓ Devices opened")
    
    print(f"\n{'='*60}")
    print(f"MONITORING MODE")
    print(f"{'='*60}")
    print(f"Part 1: Press the DAW button on your Icon V1-M")
    print(f"        (watching for any MIDI messages it sends)")
    print(f"\nPart 2: Move ANY fader on your Icon V1-M")
    print(f"        (will auto-test multiple motor control methods)")
    print(f"\nPress Ctrl+C to exit")
    print(f"{'='*60}\n")
    
    last_check = time.time()
    tested_faders = set()  # Track which faders we've tested
    
    try:
        while True:
            time.sleep(0.1)
            
            # Check for fader movement every 100ms
            now = time.time()
            if now - last_check > 0.1 and received_messages:
                # Look for recent fader messages
                recent_fader = None
                for msg in received_messages[-10:]:  # Check last 10 messages
                    if msg['name'] == 'Pitch Bend':
                        # Fader moved via Pitch Bend
                        fader_key = f"pb_ch{msg['channel']}"
                        if fader_key not in tested_faders:
                            recent_fader = msg
                            tested_faders.add(fader_key)
                            break
                    elif msg['name'] == 'Control Change' and msg['data1'] == 0:
                        # Fader moved via CC
                        fader_key = f"cc_ch{msg['channel']}"
                        if fader_key not in tested_faders:
                            recent_fader = msg
                            tested_faders.add(fader_key)
                            break
                
                if recent_fader:
                    print(f"\n\n*** FADER DETECTED ON CHANNEL {recent_fader['channel']} ***")
                    
                    # Calculate target value (opposite end of the range)
                    if recent_fader['name'] == 'Pitch Bend':
                        current_value = recent_fader['pitch_value']
                        # Move to opposite end
                        if current_value < 8192:
                            target_value = 16383  # Max
                        else:
                            target_value = 0  # Min
                    else:
                        current_value = recent_fader['data2']
                        target_value = (127 - current_value) * 128  # Convert to 14-bit and invert
                    
                    print(f"Current value: {current_value}")
                    print(f"Target value: {target_value}")
                    print(f"\nWill now attempt to move fader to {target_value}...")
                    time.sleep(1)
                    
                    # Try all methods
                    try_motor_methods(out_handle, recent_fader['channel'], target_value)
                    
                    print(f"\n{'='*60}")
                    print(f"Move another fader to test more channels, or Ctrl+C to exit")
                    print(f"{'='*60}\n")
                
                last_check = now
    
    except KeyboardInterrupt:
        print(f"\n\n{'='*60}")
        print(f"SUMMARY")
        print(f"{'='*60}")
        print(f"Total messages received: {len(received_messages)}")
        print(f"Faders tested: {len(tested_faders)}")
        print(f"\nPress Enter to close...")
        input()
    
    finally:
        # Cleanup
        winmm.midiInStop(in_handle)
        winmm.midiInClose(in_handle)
        winmm.midiOutClose(out_handle)

if __name__ == "__main__":
    main()
