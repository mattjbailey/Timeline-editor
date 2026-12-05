#!/usr/bin/env python3
"""Verify Art-Net capture stores correct data."""

import socket
import time
import base64
import struct
import threading

def create_artnet_packet(universe, dmx_data):
    """Create an Art-Net DMX packet."""
    header = b"Art-Net\x00"  # ID
    opcode = struct.pack('<H', 0x5000)  # OpDmx
    prot = struct.pack('>H', 14)  # Protocol version 14
    seq = b"\x00"
    phys = b"\x00"
    uni = struct.pack('<H', universe)
    length = struct.pack('>H', 512)
    
    dmx = bytearray(512)
    for ch, val in dmx_data.items():
        if 1 <= ch <= 512:
            dmx[ch-1] = val
    
    return header + opcode + prot + seq + phys + uni + length + bytes(dmx)

def send_test_packets(target_ip="127.0.0.1", port=6454, count=10, interval=0.1):
    """Send test Art-Net packets."""
    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    sock.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
    
    print(f"Sending {count} Art-Net packets to {target_ip}:{port}")
    
    for i in range(count):
        # Vary the DMX values
        dmx = {
            1: (i * 25) % 256,  # Ch1: 0, 25, 50, ...
            2: 128,              # Ch2: constant
            10: (255 - i * 20) % 256,  # Ch10: decreasing
        }
        
        packet = create_artnet_packet(universe=0, dmx_data=dmx)
        sock.sendto(packet, (target_ip, port))
        
        print(f"  [{i+1}] Sent packet: Ch1={dmx[1]}, Ch2={dmx[2]}, Ch10={dmx[10]}")
        time.sleep(interval)
    
    sock.close()
    print("Done sending packets")

def verify_capture_format():
    """Verify captured event format is correct."""
    import json
    import os
    
    # Look for any recent timeline files
    files = []
    for root, dirs, filenames in os.walk('.'):
        for f in filenames:
            if f.endswith('.timeline'):
                path = os.path.join(root, f)
                files.append((path, os.path.getmtime(path)))
    
    if not files:
        print("No timeline files found")
        return
    
    # Sort by modification time, newest first
    files.sort(key=lambda x: x[1], reverse=True)
    newest = files[0][0]
    
    print(f"\nChecking newest timeline: {newest}")
    
    with open(newest, 'r') as f:
        data = json.load(f)
    
    events = data if isinstance(data, list) else data.get('events', [])
    print(f"Total events: {len(events)}")
    
    if not events:
        print("No events")
        return
    
    # Check payload sizes
    sizes = {}
    for evt in events:
        payload = evt.get('payload', '')
        if payload:
            try:
                decoded = base64.b64decode(payload)
                size = len(decoded)
                sizes[size] = sizes.get(size, 0) + 1
            except:
                sizes['invalid'] = sizes.get('invalid', 0) + 1
        else:
            sizes['empty'] = sizes.get('empty', 0) + 1
    
    print(f"Payload sizes: {sizes}")
    
    # Check first few events
    print("\nFirst 5 events:")
    for i, evt in enumerate(events[:5]):
        t = evt.get('t', 0)
        u = evt.get('universe', '?')
        sparse = evt.get('sparse', False)
        payload = evt.get('payload', '')
        
        if payload:
            try:
                decoded = base64.b64decode(payload)
                dmx = decoded[18:] if len(decoded) > 18 else b''
                nonzero = [(ch+1, dmx[ch]) for ch in range(min(len(dmx), 512)) if dmx[ch] != 0][:5]
                print(f"  [{i}] t={t:.3f} u={u} sparse={sparse} payload={len(decoded)}b dmx_sample={nonzero}")
            except Exception as e:
                print(f"  [{i}] t={t:.3f} u={u} decode error: {e}")
        else:
            print(f"  [{i}] t={t:.3f} u={u} empty payload")

if __name__ == '__main__':
    import sys
    if len(sys.argv) > 1 and sys.argv[1] == 'send':
        # Send test packets (run this while recording in the app)
        send_test_packets(count=20, interval=0.05)
    else:
        # Verify existing captures
        verify_capture_format()
