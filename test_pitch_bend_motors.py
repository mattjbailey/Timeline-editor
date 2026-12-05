"""
Test Icon V1-M motorized faders using Pitch Bend (MCU mode)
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

print("=" * 70)
print("Icon V1-M Motorized Fader Test - Pitch Bend (MCU Mode)")
print("=" * 70)

try:
    # Test Fader 1 with Pitch Bend
    print("\n=== Test 1: Fader 1 Movement (Pitch Bend Channel 0) ===")
    
    channel = 0  # Fader 1 = Channel 0
    
    for position in [0, 8191, 16383, 8191, 0]:  # Bottom, middle, top, middle, bottom
        lsb = position & 0x7F
        msb = (position >> 7) & 0x7F
        status = 0xE0 | channel
        msg = status | (lsb << 8) | (msb << 16)
        
        print(f"  Position {position:5d}: LSB={lsb:3d} MSB={msb:3d} Msg=0x{msg:08X}")
        winmm.midiOutShortMsg(h_midi_out, msg)
        time.sleep(0.8)
    
    print("\n=== Test 2: All Faders to Middle ===")
    # Move all 9 faders to middle position
    position = 8191  # Middle
    lsb = position & 0x7F
    msb = (position >> 7) & 0x7F
    
    for fader in range(1, 10):
        channel = fader - 1  # Faders 1-9 = Channels 0-8
        status = 0xE0 | channel
        msg = status | (lsb << 8) | (msb << 16)
        
        print(f"  Fader {fader} (Ch{channel}): Msg=0x{msg:08X}")
        winmm.midiOutShortMsg(h_midi_out, msg)
        time.sleep(0.2)
    
    print("\n=== Test 3: Sequential Sweep ===")
    # Sweep each fader from bottom to top
    for fader in range(1, 10):
        channel = fader - 1
        print(f"  Sweeping Fader {fader}...")
        
        for position in range(0, 16384, 2048):
            lsb = position & 0x7F
            msb = (position >> 7) & 0x7F
            status = 0xE0 | channel
            msg = status | (lsb << 8) | (msb << 16)
            
            winmm.midiOutShortMsg(h_midi_out, msg)
            time.sleep(0.05)
    
    print("\n=== Test 4: Master Fader (Channel 8) ===")
    # Test master fader specifically
    channel = 8  # Master = Channel 8 (9th channel, 0-indexed)
    
    for position in [0, 16383, 0]:
        lsb = position & 0x7F
        msb = (position >> 7) & 0x7F
        status = 0xE0 | channel
        msg = status | (lsb << 8) | (msb << 16)
        
        print(f"  Master Position {position:5d}: Msg=0x{msg:08X}")
        winmm.midiOutShortMsg(h_midi_out, msg)
        time.sleep(1)
    
    print("\n" + "=" * 70)
    print("✓ Test Complete!")
    print("=" * 70)
    print("\nDid the Icon V1-M motorized faders move?")
    print("  YES → Pitch Bend works! Motorized feedback will work in the app")
    print("  NO  → V1-M might be in a different mode (check DAW mode setting)")

finally:
    winmm.midiOutClose(h_midi_out)
    print("\nMIDI device closed")
