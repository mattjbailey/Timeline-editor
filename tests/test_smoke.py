#!/usr/bin/env python
"""
Automated smoke test for TimelineEditor.
Run this after making changes to verify core functionality still works.

Usage:
    python tests/test_smoke.py

This tests non-GUI functionality. For GUI tests, use the QA_CHECKLIST.md.
"""

import sys
import os
import time
import tempfile
import json

# Add parent to path for imports
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

# Track test results
PASSED = []
FAILED = []

def test(name):
    """Decorator to register and run a test."""
    def decorator(func):
        def wrapper():
            try:
                func()
                PASSED.append(name)
                print(f"  ✓ {name}")
                return True
            except Exception as e:
                FAILED.append((name, str(e)))
                print(f"  ✗ {name}: {e}")
                return False
        return wrapper
    return decorator


# ============= IMPORT TESTS =============

@test("Import timeline.format")
def test_import_format():
    from timeline import format as fmt
    assert hasattr(fmt, 'save_timeline') or hasattr(fmt, 'load_timeline'), "Missing save/load functions"

@test("Import timeline.recorder")
def test_import_recorder():
    from timeline import recorder
    assert recorder is not None

@test("Import timeline.player")  
def test_import_player():
    from timeline import player
    assert player is not None


# ============= FORMAT TESTS =============

@test("Timeline save/load roundtrip")
def test_timeline_roundtrip():
    from timeline.format import save_timeline, load_timeline
    
    test_data = [
        {"t": 0.0, "universe": 1, "opcode": 80, "session": 1, "payload": "AAAA"},
        {"t": 1.5, "universe": 1, "opcode": 80, "session": 1, "payload": "////"},
    ]
    
    with tempfile.NamedTemporaryFile(suffix='.timeline', delete=False) as f:
        temp_path = f.name
    
    try:
        save_timeline(test_data, temp_path)
        loaded = load_timeline(temp_path)
        assert len(loaded) == len(test_data), f"Expected {len(test_data)} events, got {len(loaded)}"
        assert loaded[0]["t"] == test_data[0]["t"], "First event time mismatch"
        assert loaded[1]["payload"] == test_data[1]["payload"], "Payload mismatch"
    finally:
        if os.path.exists(temp_path):
            os.unlink(temp_path)


@test("Meta file save/load")
def test_meta_roundtrip():
    meta_data = {
        "audio_file": "test.wav",
        "markers": [{"t": 1.0, "label": "Test"}],
        "session_priorities": {1: 1, 2: 2}
    }
    
    with tempfile.NamedTemporaryFile(suffix='.meta', delete=False, mode='w') as f:
        json.dump(meta_data, f)
        temp_path = f.name
    
    try:
        with open(temp_path, 'r') as f:
            loaded = json.load(f)
        assert loaded["audio_file"] == meta_data["audio_file"]
        assert len(loaded["markers"]) == 1
    finally:
        if os.path.exists(temp_path):
            os.unlink(temp_path)


# ============= DATA STRUCTURE TESTS =============

@test("Timeline event structure")
def test_event_structure():
    """Verify event dict has all required fields."""
    event = {
        "t": 1.5,
        "universe": 1, 
        "opcode": 80,
        "session": 1,
        "payload": "base64data"
    }
    required = ["t", "universe", "opcode", "session", "payload"]
    for field in required:
        assert field in event, f"Missing required field: {field}"


@test("Session bounds calculation")
def test_session_bounds():
    """Test that session time bounds can be calculated."""
    events = [
        {"t": 0.0, "session": 1},
        {"t": 1.0, "session": 1},
        {"t": 2.0, "session": 1},
        {"t": 0.5, "session": 2},
        {"t": 3.0, "session": 2},
    ]
    
    # Calculate bounds per session
    bounds = {}
    for e in events:
        sid = e["session"]
        t = e["t"]
        if sid not in bounds:
            bounds[sid] = [t, t]
        else:
            bounds[sid][0] = min(bounds[sid][0], t)
            bounds[sid][1] = max(bounds[sid][1], t)
    
    assert bounds[1] == [0.0, 2.0], f"Session 1 bounds wrong: {bounds[1]}"
    assert bounds[2] == [0.5, 3.0], f"Session 2 bounds wrong: {bounds[2]}"


# ============= AUDIO TESTS =============

@test("Audio library availability")
def test_audio_libs():
    """Check that at least one audio library is available."""
    has_soundfile = False
    has_sounddevice = False
    
    try:
        import soundfile
        has_soundfile = True
    except ImportError:
        pass
    
    try:
        import sounddevice
        has_sounddevice = True
    except ImportError:
        pass
    
    assert has_soundfile or has_sounddevice, "No audio library available (need soundfile or sounddevice)"


@test("NumPy available")
def test_numpy():
    import numpy as np
    arr = np.array([1, 2, 3])
    assert arr.sum() == 6


# ============= TIMING TESTS =============

@test("High-resolution timer available")
def test_perf_counter():
    t1 = time.perf_counter()
    time.sleep(0.01)
    t2 = time.perf_counter()
    elapsed = t2 - t1
    assert 0.005 < elapsed < 0.05, f"Timer resolution issue: {elapsed}"


# ============= RUN ALL TESTS =============

def run_all():
    print("\n" + "="*50)
    print("TimelineEditor Smoke Tests")
    print("="*50 + "\n")
    
    tests = [
        test_import_format,
        test_import_recorder,
        test_import_player,
        test_timeline_roundtrip,
        test_meta_roundtrip,
        test_event_structure,
        test_session_bounds,
        test_audio_libs,
        test_numpy,
        test_perf_counter,
    ]
    
    for t in tests:
        t()
    
    print("\n" + "-"*50)
    print(f"Results: {len(PASSED)} passed, {len(FAILED)} failed")
    
    if FAILED:
        print("\nFailed tests:")
        for name, error in FAILED:
            print(f"  - {name}: {error}")
        print()
        return 1
    else:
        print("All tests passed! ✓\n")
        return 0


if __name__ == "__main__":
    sys.exit(run_all())
