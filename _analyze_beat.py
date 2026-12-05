"""Analyze beat detection pipeline in visualizer_effects.py"""
import re

path = r"c:\app-2-2-2026\lighting_designer\visualizer_effects.py"
with open(path, "r", encoding="utf-8") as f:
    lines = f.readlines()

# 1. Find all render() methods
render_lines = []
for i, line in enumerate(lines):
    if "def render(self" in line:
        render_lines.append(i + 1)

print(f"=== TOTAL render() methods: {len(render_lines)} ===")
for ln in render_lines:
    print(f"  Line {ln}")

# 2. Find all that use MicBeatDetector
print(f"\n=== Lines with MicBeatDetector usage ===")
mic_lines = []
for i, line in enumerate(lines):
    if "MicBeatDetector" in line and "class MicBeatDetector" not in line:
        mic_lines.append((i + 1, line.strip()))
print(f"Total: {len(mic_lines)}")

# 3. For each render() method, check if it uses MicBeatDetector
print(f"\n=== render() methods that use MicBeatDetector ===")
beat_renders = []
non_beat_renders = []
for idx, rline in enumerate(render_lines):
    # Look ahead up to 200 lines or next render method
    end = render_lines[idx + 1] if idx + 1 < len(render_lines) else len(lines)
    end = min(end, rline + 200)
    block = "".join(lines[rline - 1:end])
    # Find the class name by searching backwards
    class_name = "?"
    for j in range(rline - 2, max(0, rline - 50), -1):
        m = re.match(r"^class\s+(\w+)", lines[j])
        if m:
            class_name = m.group(1)
            break
    if "MicBeatDetector" in block:
        beat_renders.append((rline, class_name))
    else:
        non_beat_renders.append((rline, class_name))

print(f"Beat-reactive render() methods: {len(beat_renders)}")
for ln, cn in beat_renders:
    print(f"  Line {ln}: {cn}")

print(f"\nNon-beat render() methods: {len(non_beat_renders)}")

# 4. Check for bd.energy vs getattr(bd, 'energy', ...) patterns
print(f"\n=== Checking for direct bd.attribute access (potential bugs) ===")
# Look for patterns like bd.energy, bd.is_beat, etc without getattr
for i, line in enumerate(lines):
    stripped = line.strip()
    # Skip comments and print statements  
    if stripped.startswith("#") or stripped.startswith("print"):
        continue
    # Look for bd.energy, bd.is_beat, bd.bass_energy etc NOT inside getattr
    for attr in ['energy', 'is_beat', 'beat_intensity', 'bass_energy', 'mid_energy', 'treble_energy', 'beat_count', 'source']:
        # Match bd.attr or mic.attr but NOT inside getattr()
        pattern = rf'\b(bd|mic)\.{attr}\b'
        if re.search(pattern, stripped):
            # Check if it's inside a getattr call
            if f"getattr(" not in stripped and not stripped.startswith("#") and not stripped.startswith("print") and "docstring" not in stripped:
                print(f"  Line {i+1}: {stripped[:120]}")

# 5. Check for bd.get() calls (the old broken pattern supposedly fixed)
print(f"\n=== Checking for OLD bd.get() / mic.get() pattern ===")
for i, line in enumerate(lines):
    stripped = line.strip()
    if re.search(r'\b(bd|mic)\.get\(', stripped) and "MicBeatDetector.get()" not in stripped:
        print(f"  Line {i+1}: {stripped[:120]}")

print("\nDone.")
