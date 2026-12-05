"""
Test sending CC to Icon V1-M to move motorized faders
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

print("MIDI output opened successfully")
print("Testing motorized fader feedback on Icon V1-M\n")

try:
    # Test moving fader 1 (Channel 0, CC#0)
    # Icon V1-M faders: Channel 0-8, all use CC#0
    
    for test in range(3):
        print(f"\n=== Test {test + 1} ===")
        
        # Move fader 1 to position 0 (bottom)
        channel = 0
        cc_num = 0
        value = 0
        status = 0xB0 | channel
        msg = status | (cc_num << 8) | (value << 16)
        print(f"Moving Fader 1 to 0: Ch={channel} CC={cc_num} Val={value} (0x{msg:08X})")
        winmm.midiOutShortMsg(h_midi_out, msg)
        time.sleep(1)
        
        # Move fader 1 to position 127 (top)
        value = 127
        msg = status | (cc_num << 8) | (value << 16)
        print(f"Moving Fader 1 to 127: Ch={channel} CC={cc_num} Val={value} (0x{msg:08X})")
        winmm.midiOutShortMsg(h_midi_out, msg)
        time.sleep(1)
        
        # Move fader 1 to middle (64)
        value = 64
        msg = status | (cc_num << 8) | (value << 16)
        print(f"Moving Fader 1 to 64: Ch={channel} CC={cc_num} Val={value} (0x{msg:08X})")
        winmm.midiOutShortMsg(h_midi_out, msg)
        time.sleep(1)
    
    print("\n=== Testing all 9 faders ===")
    # Test all 9 faders
    for fader in range(1, 10):
        channel = fader - 1  # Channels 0-8
        cc_num = 0
        value = 64  # Middle position
        
        status = 0xB0 | channel
        msg = status | (cc_num << 8) | (value << 16)
        print(f"Fader {fader}: Ch={channel} CC={cc_num} Val={value}")
        winmm.midiOutShortMsg(h_midi_out, msg)
        time.sleep(0.3)
    
    print("\n=== Sweep Test ===")
    # Sweep fader 1 from 0 to 127
    channel = 0
    cc_num = 0
    for value in range(0, 128, 8):
        status = 0xB0 | channel
        msg = status | (cc_num << 8) | (value << 16)
        print(f"Sweep: Val={value}")
        winmm.midiOutShortMsg(h_midi_out, msg)
        time.sleep(0.1)
    
    print("\n✓ Test complete!")
    print("\nDid the Icon V1-M motorized faders move?")
    print("- If YES: Motorized feedback works, we just need the mapping")
    print("- If NO: Icon V1-M might need special motor control messages")

finally:
    winmm.midiOutClose(h_midi_out)
    print("\nMIDI device closed")
