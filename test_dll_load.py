#!/usr/bin/env python3
"""Test different loading methods for libltc."""
import ctypes
import os
import sys

print(f"Python: {sys.version}")
print(f"Platform: {sys.platform}")

dll_path = r"C:\program\build_deps\libltc-install\bin\msys-ltc-11.dll"
msys_path = r"C:\msys64\usr\bin"

# Method 1: Add to PATH environment
print("\n--- Method 1: Using PATH ---")
os.environ['PATH'] = msys_path + ';' + os.path.dirname(dll_path) + ';' + os.environ.get('PATH', '')
print(f"PATH now includes: {msys_path}")

try:
    dll1 = ctypes.CDLL(dll_path)
    print(f"Loaded: {dll1}")
    
    # Try calling with default calling convention
    dll1.ltc_decoder_create.restype = ctypes.c_void_p
    dll1.ltc_decoder_create.argtypes = [ctypes.c_int, ctypes.c_int]
    
    print("Calling ltc_decoder_create(1470, 32)...")
    result = dll1.ltc_decoder_create(1470, 32)
    print(f"Result: {result}")
    
except Exception as e:
    print(f"Error: {e}")
    import traceback
    traceback.print_exc()

# Method 2: Using WINMODE (Python 3.8+)
print("\n--- Method 2: Using winmode=0 ---")
try:
    # winmode=0 uses default search mode which might work better with MSYS2
    dll2 = ctypes.CDLL(dll_path, winmode=0)
    print(f"Loaded: {dll2}")
    
    dll2.ltc_decoder_create.restype = ctypes.c_void_p
    dll2.ltc_decoder_create.argtypes = [ctypes.c_int, ctypes.c_int]
    
    print("Calling ltc_decoder_create(1470, 32)...")
    result = dll2.ltc_decoder_create(1470, 32)
    print(f"Result: {result}")
    
except Exception as e:
    print(f"Error: {e}")
    import traceback
    traceback.print_exc()

# Method 3: Try LoadLibrary directly with full path resolution
print("\n--- Method 3: Using kernel32.LoadLibraryW ---")
try:
    kernel32 = ctypes.windll.kernel32
    kernel32.SetDllDirectoryW(msys_path)
    kernel32.SetDllDirectoryW(os.path.dirname(dll_path))
    
    handle = kernel32.LoadLibraryW(dll_path)
    print(f"Handle: {handle}")
    
    if handle:
        dll3 = ctypes.CDLL(dll_path)
        print(f"CDLL loaded: {dll3}")
        
        dll3.ltc_decoder_create.restype = ctypes.c_void_p
        dll3.ltc_decoder_create.argtypes = [ctypes.c_int, ctypes.c_int]
        
        print("Calling ltc_decoder_create(1470, 32)...")
        result = dll3.ltc_decoder_create(1470, 32)
        print(f"Result: {result}")
        
except Exception as e:
    print(f"Error: {e}")
    import traceback
    traceback.print_exc()

print("\nTest complete!")
