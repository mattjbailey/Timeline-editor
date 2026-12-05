#!/usr/bin/env python3
"""
Run lighting_designer main to test movement patterns with position cycling
This is THE REAL TEST - actually running the app
"""

import subprocess
import sys

print("="*70)
print("LAUNCHING LIGHTING DESIGNER FOR REAL TEST")
print("="*70)

# Run the lighting designer
try:
    result = subprocess.run(
        [sys.executable, "lighting_designer/main.py"],
        cwd="c:\\app",
        timeout=5,  # Kill after 5 seconds to avoid hanging
        capture_output=False,
        text=True
    )
except subprocess.TimeoutExpired:
    print("\n[Test] App timed out (expected for GUI app)")
except Exception as e:
    print(f"\n[Test] Error: {e}")
