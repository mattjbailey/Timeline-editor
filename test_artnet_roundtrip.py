"""
Art-Net Capture/Playback Diagnostic Tool

This tool sends known Art-Net packets and helps verify they are captured correctly.
It can also analyze timeline files to check event timing and packet integrity.
"""
import socket
import struct
import time
import sys
import os
import json
import base64

# Art-Net packet structure:
# Bytes 0-7:   "Art-Net\x00" (8 bytes)
# Bytes 8-9:   OpCode (0x5000 = DMX, little-endian so 0x00 0x50)
# Bytes 10-11: Protocol version (0x00 0x0E)
# Byte 12:     Sequence (0-255)
# Byte 13:     Physical port (usually 0)
# Bytes 14-15: Universe (little-endian)
# Bytes 16-17: Length (big-endian, 2-512)
# Bytes 18+:   DMX data

def create_artnet_packet(universe: int, sequence: int, dmx_data: bytes) -> bytes:
    """Create a valid Art-Net DMX packet."""
    header = b"Art-Net\x00"  # 8 bytes
    opcode = struct.pack('<H', 0x5000)  # DMX opcode, little-endian
    protocol = struct.pack('>H', 14)  # Protocol version 14, big-endian
    seq = bytes([sequence & 0xFF])  # Sequence number
    physical = bytes([0])  # Physical port
    uni = struct.pack('<H', universe & 0xFFFF)  # Universe, little-endian
    length = struct.pack('>H', len(dmx_data))  # Length, big-endian
    
    return header + opcode + protocol + seq + physical + uni + length + dmx_data

def send_test_pattern(target_ip: str, universe: int, num_packets: int, interval_ms: float):
    """Send a test pattern of Art-Net packets."""
    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    sock.setsockopt(socket.SOL_SOCKET, socket.SO_BROADCAST, 1)
    
    print(f"Sending {num_packets} packets to {target_ip}:6454, universe {universe}")
    print(f"Interval: {interval_ms}ms ({1000/interval_ms:.1f} fps)")
    print()
    
    start_time = time.perf_counter()
    sent_times = []
    
    for i in range(num_packets):
        # Create DMX data with identifiable pattern
        # First byte = packet number (0-255), rest = sequence pattern
        dmx = bytearray(512)
        dmx[0] = i & 0xFF  # Packet counter in channel 1
        dmx[1] = (i >> 8) & 0xFF  # High byte in channel 2
        dmx[2] = 255  # Marker value in channel 3
        # Ramp pattern in channels 4-15
        for j in range(12):
            dmx[3 + j] = (i + j * 20) & 0xFF
        
        packet = create_artnet_packet(universe, i & 0xFF, bytes(dmx))
        
        send_time = time.perf_counter() - start_time
        sock.sendto(packet, (target_ip, 6454))
        sent_times.append(send_time)
        
        if i < 5 or i >= num_packets - 3:
            print(f"  Sent packet {i+1}/{num_packets} at t={send_time:.4f}s, ch1={dmx[0]}")
        elif i == 5:
            print("  ...")
        
        # Wait for next interval
        if i < num_packets - 1:
            target_time = start_time + (i + 1) * (interval_ms / 1000)
            sleep_time = target_time - time.perf_counter()
            if sleep_time > 0:
                time.sleep(sleep_time)
    
    elapsed = time.perf_counter() - start_time
    actual_fps = num_packets / elapsed if elapsed > 0 else 0
    
    print()
    print(f"Sent {num_packets} packets in {elapsed:.3f}s ({actual_fps:.1f} actual fps)")
    
    # Save send times for comparison
    with open('test_artnet_send_times.json', 'w') as f:
        json.dump({
            'universe': universe,
            'num_packets': num_packets,
            'interval_ms': interval_ms,
            'elapsed': elapsed,
            'send_times': sent_times
        }, f, indent=2)
    print("Saved send times to test_artnet_send_times.json")
    
    sock.close()
    return sent_times

def analyze_timeline(filepath: str):
    """Analyze a timeline file for Art-Net event timing."""
    # Add timeline module to path
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from timeline import format as timeline_format
    
    print(f"\n=== Analyzing Timeline: {filepath} ===\n")
    
    try:
        data = timeline_format.load_timeline(filepath)
    except Exception as e:
        print(f"Error loading timeline: {e}")
        return
    
    if not data:
        print("No events in timeline!")
        return
    
    # Filter to Art-Net events only
    artnet_events = [e for e in data if e.get('opcode') == 80]
    print(f"Total events: {len(data)}")
    print(f"Art-Net events: {len(artnet_events)}")
    
    if not artnet_events:
        print("No Art-Net events found!")
        return
    
    # Sort by time
    artnet_events.sort(key=lambda e: e.get('t', 0))
    
    # Time range
    times = [e.get('t', 0) for e in artnet_events]
    min_t = min(times)
    max_t = max(times)
    duration = max_t - min_t
    
    print(f"\nTime range: {min_t:.4f}s to {max_t:.4f}s ({duration:.3f}s duration)")
    if duration > 0:
        print(f"Average rate: {len(artnet_events)/duration:.1f} events/sec")
    
    # Per-universe breakdown
    by_universe = {}
    for e in artnet_events:
        u = e.get('universe', 0)
        if u not in by_universe:
            by_universe[u] = []
        by_universe[u].append(e)
    
    print(f"\nUniverses: {sorted(by_universe.keys())}")
    for u, events in sorted(by_universe.items()):
        u_times = [e.get('t', 0) for e in events]
        print(f"  Universe {u}: {len(events)} events, {min(u_times):.4f}s - {max(u_times):.4f}s")
    
    # Analyze timing gaps
    print("\n=== Timing Analysis ===")
    
    deltas = []
    for i in range(1, len(artnet_events)):
        delta = artnet_events[i].get('t', 0) - artnet_events[i-1].get('t', 0)
        deltas.append(delta)
    
    if deltas:
        avg_delta = sum(deltas) / len(deltas)
        min_delta = min(deltas)
        max_delta = max(deltas)
        
        print(f"Inter-event timing:")
        print(f"  Average: {avg_delta*1000:.2f}ms ({1/avg_delta:.1f} fps)" if avg_delta > 0 else "  Average: N/A")
        print(f"  Min: {min_delta*1000:.3f}ms")
        print(f"  Max: {max_delta*1000:.2f}ms")
        
        # Distribution
        under_1ms = sum(1 for d in deltas if d < 0.001)
        under_10ms = sum(1 for d in deltas if d < 0.01)
        over_50ms = sum(1 for d in deltas if d > 0.05)
        over_100ms = sum(1 for d in deltas if d > 0.1)
        
        print(f"\nGap distribution:")
        print(f"  < 1ms (batched): {under_1ms} ({100*under_1ms/len(deltas):.1f}%)")
        print(f"  < 10ms: {under_10ms} ({100*under_10ms/len(deltas):.1f}%)")
        print(f"  > 50ms (slow): {over_50ms} ({100*over_50ms/len(deltas):.1f}%)")
        print(f"  > 100ms (very slow): {over_100ms} ({100*over_100ms/len(deltas):.1f}%)")
        
        if under_1ms > len(deltas) * 0.3:
            print("\n⚠️  WARNING: Many events have near-identical timestamps!")
            print("   This suggests capture is batching packets instead of timestamping individually.")
    
    # Check first few events in detail
    print("\n=== First 10 Events ===")
    for i, e in enumerate(artnet_events[:10]):
        payload = e.get('payload', '')
        try:
            raw = base64.b64decode(payload) if payload else b''
            dmx = raw[18:18+16] if len(raw) > 18 else b''
            dmx_str = ' '.join(f'{b:3d}' for b in dmx)
        except:
            dmx_str = "(decode error)"
        print(f"  [{i}] t={e.get('t', 0):.4f}s U{e.get('universe', 0)} DMX[1-16]: {dmx_str}")
    
    # Check last few events
    print("\n=== Last 5 Events ===")
    for i, e in enumerate(artnet_events[-5:]):
        payload = e.get('payload', '')
        try:
            raw = base64.b64decode(payload) if payload else b''
            dmx = raw[18:18+16] if len(raw) > 18 else b''
            dmx_str = ' '.join(f'{b:3d}' for b in dmx)
        except:
            dmx_str = "(decode error)"
        idx = len(artnet_events) - 5 + i
        print(f"  [{idx}] t={e.get('t', 0):.4f}s U{e.get('universe', 0)} DMX[1-16]: {dmx_str}")

def compare_send_vs_capture(send_times_file: str, timeline_file: str):
    """Compare sent packet times with captured event times."""
    print("\n=== Comparing Send vs Capture ===\n")
    
    # Load send times
    with open(send_times_file, 'r') as f:
        send_data = json.load(f)
    
    send_times = send_data['send_times']
    universe = send_data['universe']
    
    # Load timeline
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from timeline import format as timeline_format
    
    data = timeline_format.load_timeline(timeline_file)
    if not data:
        print("No events in timeline!")
        return
    
    # Filter to matching universe
    events = [e for e in data if e.get('universe') == universe and e.get('opcode') == 80]
    events.sort(key=lambda e: e.get('t', 0))
    
    print(f"Sent: {len(send_times)} packets to universe {universe}")
    print(f"Captured: {len(events)} events from universe {universe}")
    
    if len(events) < len(send_times):
        print(f"\n⚠️  MISSING {len(send_times) - len(events)} packets!")
    elif len(events) > len(send_times):
        print(f"\n⚠️  EXTRA {len(events) - len(send_times)} events (duplicates?)")
    
    # Compare timing
    if events:
        capture_times = [e.get('t', 0) for e in events]
        capture_start = min(capture_times)
        
        # Normalize capture times to start at 0
        capture_times_norm = [t - capture_start for t in capture_times]
        
        # Compare first N events
        n = min(len(send_times), len(capture_times_norm), 20)
        print(f"\n=== Timing Comparison (first {n} events) ===")
        print(f"{'Pkt':>4} {'Sent':>10} {'Captured':>10} {'Diff':>10}")
        
        total_drift = 0
        for i in range(n):
            sent = send_times[i]
            captured = capture_times_norm[i] if i < len(capture_times_norm) else None
            if captured is not None:
                diff = captured - sent
                total_drift += diff
                print(f"{i:>4} {sent:>10.4f} {captured:>10.4f} {diff*1000:>+10.2f}ms")
            else:
                print(f"{i:>4} {sent:>10.4f} {'MISSING':>10}")
        
        if n > 0:
            avg_drift = total_drift / n
            print(f"\nAverage drift: {avg_drift*1000:+.2f}ms")

def listen_and_count(interface: str, duration: float):
    """Listen for Art-Net packets and count them."""
    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    sock.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 2 * 1024 * 1024)
    sock.bind((interface, 6454))
    sock.settimeout(0.1)
    
    print(f"Listening on {interface}:6454 for {duration}s...")
    
    start = time.perf_counter()
    packets = []
    
    while time.perf_counter() - start < duration:
        try:
            data, addr = sock.recvfrom(1024)
            if data.startswith(b"Art-Net\x00"):
                t = time.perf_counter() - start
                universe = struct.unpack('<H', data[14:16])[0] if len(data) >= 16 else 0
                packets.append((t, universe, len(data)))
        except socket.timeout:
            pass
    
    sock.close()
    
    print(f"\nReceived {len(packets)} Art-Net packets in {duration}s")
    
    # Group by universe
    by_uni = {}
    for t, u, size in packets:
        if u not in by_uni:
            by_uni[u] = []
        by_uni[u].append(t)
    
    for u, times in sorted(by_uni.items()):
        if len(times) > 1:
            deltas = [times[i] - times[i-1] for i in range(1, len(times))]
            avg_delta = sum(deltas) / len(deltas)
            print(f"  Universe {u}: {len(times)} packets ({1/avg_delta:.1f} fps)")
        else:
            print(f"  Universe {u}: {len(times)} packets")
    
    return packets

if __name__ == "__main__":
    print("Art-Net Capture/Playback Diagnostic Tool")
    print("=" * 50)
    
    if len(sys.argv) < 2:
        print("""
Usage:
  python test_artnet_roundtrip.py send <ip> [universe] [packets] [interval_ms]
      Send test pattern packets
      
  python test_artnet_roundtrip.py analyze <timeline_file>
      Analyze timeline file event timing
      
  python test_artnet_roundtrip.py compare <send_times.json> <timeline_file>
      Compare send times with captured events
      
  python test_artnet_roundtrip.py listen <interface> [duration_sec]
      Listen and count Art-Net packets (verify traffic)
      
Examples:
  python test_artnet_roundtrip.py send 127.0.0.1 0 100 33
      Send 100 packets at 30fps to universe 0
      
  python test_artnet_roundtrip.py analyze "new test timeline.timeline"
      Analyze the captured timeline
      
  python test_artnet_roundtrip.py listen 0.0.0.0 5
      Listen for 5 seconds on all interfaces
""")
        sys.exit(1)
    
    cmd = sys.argv[1].lower()
    
    if cmd == "send":
        ip = sys.argv[2] if len(sys.argv) > 2 else "127.0.0.1"
        universe = int(sys.argv[3]) if len(sys.argv) > 3 else 0
        packets = int(sys.argv[4]) if len(sys.argv) > 4 else 100
        interval = float(sys.argv[5]) if len(sys.argv) > 5 else 33.33  # ~30fps
        send_test_pattern(ip, universe, packets, interval)
        
    elif cmd == "analyze":
        if len(sys.argv) < 3:
            print("Error: specify timeline file")
            sys.exit(1)
        analyze_timeline(sys.argv[2])
        
    elif cmd == "compare":
        if len(sys.argv) < 4:
            print("Error: specify send_times.json and timeline file")
            sys.exit(1)
        compare_send_vs_capture(sys.argv[2], sys.argv[3])
        
    elif cmd == "listen":
        interface = sys.argv[2] if len(sys.argv) > 2 else "0.0.0.0"
        duration = float(sys.argv[3]) if len(sys.argv) > 3 else 5.0
        listen_and_count(interface, duration)
        
    else:
        print(f"Unknown command: {cmd}")
        sys.exit(1)
