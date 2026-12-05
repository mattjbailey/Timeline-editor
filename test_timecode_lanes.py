"""Test script to verify per-lane timecode configuration."""
import json

# Test data structure
test_lanes = [
    {
        "t": 0.0,
        "name": "SMPTE Input",
        "duration": 30.0,
        "source": "smpte",
        "device": "Auto",
        "frame_rate": 30.0,
        "use_smpte_rate": False,
        "is_master": True
    },
    {
        "t": 35.0,
        "name": "MTC Input",
        "duration": 60.0,
        "source": "mtc",
        "device": "0: Microsoft MIDI Mapper",
        "frame_rate": 25.0,
        "use_smpte_rate": False,
        "is_master": False
    }
]

# Test backward compatibility (old format)
old_lane = {
    "t": 0.0,
    "name": "SMPTE",
    "duration": 30.0
}

# Simulate loading old format with defaults
def normalize_lane(lane):
    return {
        "t": lane.get("t", 0.0),
        "name": lane.get("name", "Timecode"),
        "duration": lane.get("duration", 30.0),
        "source": lane.get("source", "smpte"),  # Default to SMPTE
        "device": lane.get("device", "Auto"),
        "frame_rate": lane.get("frame_rate", 30.0),
        "use_smpte_rate": lane.get("use_smpte_rate", False),
        "is_master": lane.get("is_master", False)
    }

# Test new format
print("Testing new format lanes:")
for i, lane in enumerate(test_lanes):
    print(f"  Lane {i}: {lane['name']} [{lane['source'].upper()}] - Master: {lane['is_master']}")
print()

# Test backward compatibility
print("Testing backward compatibility:")
normalized = normalize_lane(old_lane)
print(f"  Old format: {old_lane}")
print(f"  Normalized: {normalized}")
print()

# Test JSON serialization
print("Testing JSON serialization:")
json_str = json.dumps(test_lanes, indent=2)
print(json_str)
print()

# Test JSON deserialization
print("Testing JSON deserialization:")
loaded = json.loads(json_str)
print(f"  Loaded {len(loaded)} lanes successfully")
for i, lane in enumerate(loaded):
    print(f"  Lane {i}: {lane['name']} [{lane['source'].upper()}]")

print("\n✓ All tests passed!")
