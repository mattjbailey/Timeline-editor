"""V1-M Display Diagnostic Script.

Tests whether MCU 0x12 (large LCD) controls fader 1-2 small screen top row.

Run with:  python test_v1m_display.py
"""
import sys, time, os
sys.path.insert(0, '.')
os.environ['QT_QPA_PLATFORM'] = 'offscreen'

from PyQt6.QtWidgets import QApplication
app = QApplication(sys.argv)

from lighting_designer.gui import MIDIManager

def main():
    midi = MIDIManager()
    
    ports = midi.get_input_ports()
    print(f"Available MIDI input ports: {ports}")
    
    v1m_port = None
    for p in ports:
        if 'icon' in p.lower() or 'v1' in p.lower():
            v1m_port = p
            break
    
    if not v1m_port:
        if ports:
            v1m_port = ports[0]
        else:
            print("No MIDI ports available.")
            return
    
    print(f"Connecting to: {v1m_port}")
    midi.connect(v1m_port)
    time.sleep(0.5)
    
    if not midi.is_connected:
        print("Failed to connect.")
        return

    print(f"Connected: {midi.get_connected_devices()}\n")

    # Get output handle for raw SysEx
    hOut = None
    for conn in midi._connections:
        h = conn.get('winmm_out_handle')
        if h is not None:
            hOut = h
            break
    if hOut is None:
        print("No output handle!")
        return

    print("=" * 60)
    print("THEORY: MCU 0x12 controls faders 1-2 small screen top row")
    print("=" * 60)

    # Step 1: Clear ONLY secondary display (0x13)
    print("\n[Step 1] Clearing secondary display (0x13) only...")
    blank = b' ' * 112
    for dev in (0x15, 0x14):
        sysex = bytes([0xF0, 0x00, 0x02, 0x4E, dev, 0x13, 0]) + blank + bytes([0xF7])
        midi._send_sysex_to_handle(hOut, sysex)
    time.sleep(0.2)
    ans = input("Is 'pf2' STILL on fader 1 top row? (yes/no) > ")
    print(f"  [1] {ans}")

    # Step 2: Now clear MCU large LCD (0x12)
    print("\n[Step 2] Clearing MCU large LCD (0x12)...")
    for slot in range(1, 9):
        midi.update_v1m_lcd(slot, '', row=0)
    time.sleep(0.2)
    ans = input("Is 'pf2' NOW GONE from fader 1 top row? (yes/no) > ")
    print(f"  [2] {ans}")

    # Step 3: Write 'HELLO' to large LCD fader 1
    print("\n[Step 3] Writing 'HELLO' to large LCD fader 1...")
    midi.update_v1m_lcd(1, 'HELLO  ' + '       ', row=0)
    time.sleep(0.2)
    ans = input("Does fader 1 SMALL SCREEN top row say 'HELLO'? (yes/no) > ")
    print(f"  [3] {ans}")

    # Step 4: Write 'BOTTOM' to secondary display fader 1
    print("\n[Step 4] Writing to secondary display fader 1: upper='IGNORD', lower='BOTTOM'")
    midi.update_v1m_strip(1, upper='IGNORD', lower='BOTTOM')
    time.sleep(0.2)
    ans = input("Fader 1 small screen: top='HELLO', bottom='BOTTOM'? Is 'IGNORD' visible anywhere? > ")
    print(f"  [4] {ans}")

    # Step 5: Full display
    print("\n[Step 5] Full display — all 8 faders with LCD + strip + colors")
    for ch in range(1, 9):
        name = f'Fdr {ch}'
        val = f' {ch*12:3d}%'
        midi.update_v1m_lcd(ch, name.ljust(7) + val.ljust(7), row=0)
        midi.update_v1m_strip(ch, upper=name, lower=val)
    colors = [
        (255, 0, 0), (0, 255, 0), (0, 0, 255), (255, 255, 0),
        (255, 0, 255), (0, 255, 255), (255, 128, 0), (255, 255, 255),
    ]
    midi.update_v1m_strip_colors(colors)
    ans = input("All 8 faders correct — large LCD, small screens (2 rows), colors? > ")
    print(f"  [5] {ans}")

    print("\nDone!")

if __name__ == '__main__':
    main()
