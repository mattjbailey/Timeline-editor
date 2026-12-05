#!/usr/bin/env python3
"""Create a test timeline with Art-Net events"""

import json
import base64
import struct

# Create Art-Net DMX data: all zeros except channel 1=100, 2=200 for universe 0
dmx_data = bytearray(512)
dmx_data[0] = 100   # Channel 1 = 100
dmx_data[1] = 200   # Channel 2 = 200

# Create Art-Net header
ID = b"Art-Net\x00"
opcode = struct.pack('<H', 0x5000)  # OpDmx = 0x5000 little-endian
prot = struct.pack('>H', 14)        # ProtVer 14 big-endian
seq = bytes([1])
phys = b"\x00"
uni = struct.pack('<H', 0)          # Universe 0
length = struct.pack('>H', 512)

header = ID + opcode + prot + seq + phys + uni + length
payload = header + bytes(dmx_data)

# Create multiple events with slight time offset
events = []
for i in range(10):
    t = i * 0.5  # Every 0.5 seconds
    event = {
        "t": t,
        "universe": 0,
        "opcode": 80,  # Art-Net opcode
        "session": 1,
        "payload": base64.b64encode(payload).decode('ascii')
    }
    events.append(event)

# Create the timeline object
timeline_data = {
    "events": events,
    "metadata": {
        "created": "test",
        "version": 1
    }
}

# Save as JSON
with open('test_simple.timeline', 'w') as f:
    json.dump(events, f, indent=2)

print(f"Created test_simple.timeline with {len(events)} Art-Net events")
print(f"First event: t={events[0]['t']}, universe={events[0]['universe']}")
print(f"Last event: t={events[-1]['t']}, universe={events[-1]['universe']}")
