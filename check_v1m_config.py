"""
Quick check: Are your Icon V1-M faders configured correctly?
"""
import ctypes
import ctypes.wintypes
from collections import defaultdict
import time

seen_keys = set()

def check():
    winmm = ctypes.windll.winmm
    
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
            
            if status_type == 0xE0:  # Pitch Bend
                fader_num = channel + 1
                key = f"pb:{fader_num}"
                if key not in seen_keys:
                    seen_keys.add(key)
                    print(f"✓ Fader sends unique ID: {key}")
            elif status_type == 0xB0:  # CC
                cc_num = data1
                key = f"cc:{cc_num}"
                if key not in seen_keys:
                    seen_keys.add(key)
                    print(f"✓ Fader sends unique ID: {key}")
    
    callback_func = CALLBACK(midi_callback)
    hIn = ctypes.c_void_p()
    
    res = winmm.midiInOpen(ctypes.byref(hIn), 0, callback_func, 0, 0x00030000)
    if res != 0:
        print(f"Cannot open MIDI device (error {res})")
        return
    
    winmm.midiInStart(hIn)
    
    print("="*60)
    print("Icon V1-M Configuration Check")
    print("="*60)
    print("\nMove EACH fader slowly, one at a time...")
    print("You should see DIFFERENT unique IDs for each fader.\n")
    print("If they all show the SAME ID, your V1-M needs reconfiguration.\n")
    
    try:
        for i in range(30):
            time.sleep(0.5)
            if len(seen_keys) >= 9:
                print(f"\n✓✓✓ SUCCESS! Detected {len(seen_keys)} unique faders!")
                print("Your Icon V1-M is configured correctly.")
                break
        else:
            print(f"\n⚠️  WARNING: Only detected {len(seen_keys)} unique fader(s):")
            for key in sorted(seen_keys):
                print(f"   - {key}")
            if len(seen_keys) == 1:
                print("\nAll your faders are sending the SAME MIDI message!")
                print("You need to reconfigure your Icon V1-M.")
    except KeyboardInterrupt:
        pass
    finally:
        winmm.midiInStop(hIn)
        winmm.midiInClose(hIn)

if __name__ == "__main__":
    check()
