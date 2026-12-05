import re, sys

path = r'c:\app-2-2-2026\lighting_designer\visualizer_effects.py'
with open(path, 'r', encoding='utf-8') as f:
    lines = f.readlines()

count = 0
for i, line in enumerate(lines):
    if 'bd.get(' in line:
        new_line = re.sub(
            r"bd\.get\('(\w+)',\s*([^)]+)\)",
            r"getattr(bd, '\1', \2)",
            line
        )
        if new_line != line:
            lines[i] = new_line
            count += 1
            sys.stdout.write(f"Fixed line {i+1}: {new_line.strip()}\n")
            sys.stdout.flush()

sys.stdout.write(f"Total: {count} lines fixed\n")
sys.stdout.flush()

if count > 0:
    with open(path, 'w', encoding='utf-8') as f:
        f.writelines(lines)
    sys.stdout.write("File saved\n")
    sys.stdout.flush()
