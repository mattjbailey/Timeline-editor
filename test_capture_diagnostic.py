"""Diagnostic script to analyze timeline capture issues."""
import json
import os
import sys

def analyze_timeline_file(filepath):
    """Analyze a timeline file to check event spacing and consistency."""
    from timeline import format as timeline_format
    
    print(f"\n=== Analyzing: {filepath} ===")
    
    # Load the timeline
    try:
        data = timeline_format.load_timeline(filepath)
    except Exception as e:
        print(f"Error loading timeline: {e}")
        return
    
    if not data:
        print("No events in timeline!")
        return
    
    print(f"Total events: {len(data)}")
    
    # Get time range
    times = [e.get('t', 0) for e in data]
    min_t = min(times)
    max_t = max(times)
    duration = max_t - min_t
    
    print(f"Time range: {min_t:.3f}s to {max_t:.3f}s ({duration:.2f}s duration)")
    
    # Events per second
    if duration > 0:
        eps = len(data) / duration
        print(f"Events per second: {eps:.1f}")
    
    # Session breakdown
    sessions = {}
    for e in data:
        sid = e.get('session', 1)
        if sid not in sessions:
            sessions[sid] = []
        sessions[sid].append(e)
    
    print(f"\nSessions: {sorted(sessions.keys())}")
    for sid, events in sorted(sessions.items()):
        session_times = [e.get('t', 0) for e in events]
        print(f"  Session {sid}: {len(events)} events, {min(session_times):.3f}s - {max(session_times):.3f}s")
    
    # Universe breakdown
    universes = {}
    for e in data:
        u = e.get('universe', 0)
        if u not in universes:
            universes[u] = []
        universes[u].append(e)
    
    print(f"\nUniverses: {sorted(universes.keys())}")
    for u, events in sorted(universes.items()):
        print(f"  Universe {u}: {len(events)} events")
    
    # Analyze inter-event timing per session
    print("\n=== Event Timing Analysis ===")
    for sid, events in sorted(sessions.items()):
        sorted_events = sorted(events, key=lambda e: e.get('t', 0))
        if len(sorted_events) < 2:
            continue
        
        # Calculate inter-event times
        deltas = []
        for i in range(1, len(sorted_events)):
            delta = sorted_events[i].get('t', 0) - sorted_events[i-1].get('t', 0)
            deltas.append(delta)
        
        avg_delta = sum(deltas) / len(deltas)
        min_delta = min(deltas)
        max_delta = max(deltas)
        
        # Count time gaps
        gaps_over_100ms = sum(1 for d in deltas if d > 0.1)
        gaps_over_500ms = sum(1 for d in deltas if d > 0.5)
        gaps_under_1ms = sum(1 for d in deltas if d < 0.001)
        
        print(f"\nSession {sid}:")
        print(f"  Avg delta: {avg_delta*1000:.2f}ms ({1/avg_delta:.1f} fps)" if avg_delta > 0 else "  Avg delta: N/A")
        print(f"  Min delta: {min_delta*1000:.2f}ms")
        print(f"  Max delta: {max_delta*1000:.2f}ms")
        print(f"  Gaps > 100ms: {gaps_over_100ms}")
        print(f"  Gaps > 500ms: {gaps_over_500ms}")
        print(f"  Events < 1ms apart: {gaps_under_1ms}")
        
        # Check for suspicious patterns
        if gaps_under_1ms > 10:
            print(f"  ⚠️ Many events with near-identical timestamps - possible batching issue!")
        if max_delta > 1.0:
            print(f"  ⚠️ Large gap of {max_delta:.2f}s detected - possible capture issue!")

def compare_timelines(file1, file2):
    """Compare two timeline files."""
    print("\n=== Comparing Timelines ===")
    analyze_timeline_file(file1)
    analyze_timeline_file(file2)

if __name__ == "__main__":
    if len(sys.argv) < 2:
        print("Usage: python test_capture_diagnostic.py <timeline_file> [timeline_file2]")
        print("\nLooking for .timeline files in current directory...")
        for f in os.listdir('.'):
            if f.endswith('.timeline'):
                print(f"  Found: {f}")
        sys.exit(1)
    
    if len(sys.argv) >= 3:
        compare_timelines(sys.argv[1], sys.argv[2])
    else:
        analyze_timeline_file(sys.argv[1])
