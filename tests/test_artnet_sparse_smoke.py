#!/usr/bin/env python3
"""
Smoke test: verify changes-only Art-Net events merge without flicker.
- Two sessions on the same universe send sparse changes.
- Non-priority playback merging should overlay only changed channels.
"""

import base64

def merge_due_events(due_events, last_sent_by_universe=None, last_frame_by_session=None):
    """Replicate the non-priority merge path from timeline/gui.py for testing."""
    if last_sent_by_universe is None:
        last_sent_by_universe = {}
    if last_frame_by_session is None:
        last_frame_by_session = {}

    to_send = sorted(due_events, key=lambda e: e.get('t', 0))
    merged_by_universe = {}
    header_by_universe = {}

    for evt in to_send:
        u = int(evt.get('universe', 0))
        base = last_sent_by_universe.get(u, bytearray(512))
        merged = bytearray(merged_by_universe.get(u, base))
        sid = int(evt.get('session', 1))
        last_frame_by_session.setdefault(sid, {})
        last_frame_by_session[sid].setdefault(u, None)

        if evt.get('sparse') and evt.get('changes'):
            for ch, val in evt['changes'].items():
                ch_i = int(ch) - 1
                if 0 <= ch_i < 512:
                    merged[ch_i] = int(val)
        else:
            # Decode full frame and overlay safely
            payload_b64 = evt.get('payload', '')
            try:
                payload = base64.b64decode(payload_b64) if payload_b64 else b''
            except Exception:
                payload = b''
            header = payload[:18] if len(payload) >= 18 else None
            body = payload[18:18+512] if len(payload) > 18 else b''
            dmx = bytearray(body)
            if len(dmx) < 512:
                dmx.extend(b"\x00" * (512 - len(dmx)))
            if header is not None:
                header_by_universe[u] = header

            prev = last_frame_by_session[sid][u]
            if prev is None:
                for ch_i in range(512):
                    v = dmx[ch_i]
                    if v != 0:
                        merged[ch_i] = v
            else:
                for ch_i in range(512):
                    v = dmx[ch_i]
                    if v != prev[ch_i]:
                        merged[ch_i] = v
            last_frame_by_session[sid][u] = bytearray(dmx)

        merged_by_universe[u] = merged

    return merged_by_universe, header_by_universe, last_sent_by_universe, last_frame_by_session


def run_smoke():
    # Build sparse events for two sessions
    due = []
    # t=1.0 both sessions
    due.append({
        't': 1.0,
        'universe': 0,
        'session': 10,
        'sparse': True,
        'changes': {1: 255},  # ch1 -> 255
    })
    due.append({
        't': 1.0,
        'universe': 0,
        'session': 11,
        'sparse': True,
        'changes': {2: 128},  # ch2 -> 128
    })

    merged, _, last_sent, last_frame = merge_due_events(due)
    buf = merged[0]
    assert buf[0] == 255 and buf[1] == 128, f"Expected ch1=255,ch2=128 got {buf[0]}, {buf[1]}"
    # Emulate playback updating last_sent_by_universe
    last_sent[0] = buf

    # Now a full frame from session 10 with zeros should NOT clear ch2
    full_evt = {
        't': 1.05,
        'universe': 0,
        'session': 10,
        'sparse': False,
        # empty/zero payload of 512, encoded
        'payload': base64.b64encode(b'Art-Net\x00\x00\x50\x00\x00\x0E\x00\x00\x00\x02\x00'[:18] + (b"\x00" * 512)).decode('ascii')
    }
    merged2, _, last_sent, last_frame = merge_due_events([full_evt], last_sent, last_frame)
    buf2 = merged2[0]
    # ch1 stays 0 (no non-zero in first-frame overlay), ch2 remains 128
    assert buf2[1] == 128, f"Ch2 should remain 128; got {buf2[1]}"
    last_sent[0] = buf2

    # Now sparse change from session 10 sets ch1 to 10; ch2 should remain 128
    due2 = [{
        't': 1.1,
        'universe': 0,
        'session': 10,
        'sparse': True,
        'changes': {1: 10},
    }]
    merged3, _, _, _ = merge_due_events(due2, last_sent, last_frame)
    buf3 = merged3[0]
    assert buf3[0] == 10 and buf3[1] == 128, f"Expected ch1=10,ch2=128 got {buf3[0]}, {buf3[1]}"

    print("✓ Art-Net sparse merge smoke test passed: overlay only changed channels, no flicker")


if __name__ == '__main__':
    run_smoke()
