#!/usr/bin/env python3
"""Test Art-Net capture and playback data integrity."""

import json
import base64
import os

def test_timeline_data():
    """Check a saved timeline file for payload sizes."""
    # Look for any .timeline file
    timeline_files = [f for f in os.listdir('.') if f.endswith('.timeline')]
    if not timeline_files:
        print("No .timeline files found in current directory")
        return
    
    for tf in timeline_files[:1]:  # Check first one
        print(f"\n=== Checking {tf} ===")
        try:
            with open(tf, 'r') as f:
                data = json.load(f)
        except Exception as e:
            print(f"Failed to load: {e}")
            continue
        
        events = data if isinstance(data, list) else data.get('events', [])
        print(f"Total events: {len(events)}")
        
        if not events:
            print("No events found")
            continue
        
        # Sample first 10 and last 10 events
        samples = events[:10] + events[-10:] if len(events) > 20 else events
        
        payload_sizes = []
        sparse_count = 0
        full_count = 0
        
        for i, evt in enumerate(events):
            payload_b64 = evt.get('payload', '')
            sparse = evt.get('sparse', False)
            changes = evt.get('changes', {})
            
            if payload_b64:
                try:
                    payload = base64.b64decode(payload_b64)
                    payload_sizes.append(len(payload))
                except:
                    payload_sizes.append(0)
            else:
                payload_sizes.append(0)
            
            if sparse:
                sparse_count += 1
            else:
                full_count += 1
        
        print(f"Sparse events: {sparse_count}, Full events: {full_count}")
        
        # Payload size distribution
        size_counts = {}
        for s in payload_sizes:
            size_counts[s] = size_counts.get(s, 0) + 1
        print(f"Payload size distribution: {size_counts}")
        
        # Check first few events in detail
        print("\nFirst 5 events:")
        for i, evt in enumerate(events[:5]):
            t = evt.get('t', 0)
            u = evt.get('universe', 0)
            sparse = evt.get('sparse', False)
            changes = evt.get('changes', {})
            payload_b64 = evt.get('payload', '')
            
            payload_len = 0
            if payload_b64:
                try:
                    payload = base64.b64decode(payload_b64)
                    payload_len = len(payload)
                except:
                    pass
            
            print(f"  [{i}] t={t:.3f} u={u} sparse={sparse} payload_len={payload_len} changes_count={len(changes)}")
            
            # If payload is full 530 bytes, show sample DMX values
            if payload_len == 530:
                dmx = payload[18:]
                nonzero = [(ch+1, dmx[ch]) for ch in range(min(512, len(dmx))) if dmx[ch] != 0][:8]
                print(f"       Sample non-zero channels: {nonzero}")
            elif payload_len == 18:
                print(f"       WARNING: Only header saved, no DMX data!")

if __name__ == '__main__':
    test_timeline_data()
