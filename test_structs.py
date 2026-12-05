#!/usr/bin/env python3
"""Debug LTC decoder struct sizes."""
import sys
import os
import ctypes

sys.path.insert(0, r'C:\program')

print("Testing struct definitions...")

# Import and check struct sizes
try:
    from timeline.ltc_decoder import LTCFrame, LTCFrameExt, SMPTETimecode
    
    print(f"LTCFrame size: {ctypes.sizeof(LTCFrame)} bytes (expected: 10)")
    print(f"LTCFrameExt size: {ctypes.sizeof(LTCFrameExt)} bytes")
    print(f"SMPTETimecode size: {ctypes.sizeof(SMPTETimecode)} bytes")
    
    # Check LTCFrame fields
    print("\nLTCFrame fields:")
    for name, ctype, bits in LTCFrame._fields_:
        print(f"  {name}: {ctype}, bits={bits if len([name, ctype, bits]) == 3 else 'N/A'}")
        
except Exception as e:
    print(f"Error: {e}")
    import traceback
    traceback.print_exc()

# Try loading the DLL and checking function existence
print("\n--- Testing DLL load ---")
dll_path = r"C:\program\build_deps\libltc-install\bin\msys-ltc-11.dll"
msys_path = r"C:\msys64\usr\bin"

try:
    if hasattr(os, 'add_dll_directory'):
        os.add_dll_directory(msys_path)
        os.add_dll_directory(os.path.dirname(dll_path))
    
    dll = ctypes.CDLL(dll_path)
    print(f"DLL loaded: {dll}")
    
    # Check what functions exist
    funcs = ['ltc_decoder_create', 'ltc_decoder_free', 'ltc_decoder_write', 
             'ltc_decoder_write_float', 'ltc_decoder_write_s16',
             'ltc_decoder_read', 'ltc_decoder_queue_length',
             'ltc_frame_to_time']
    
    print("\nAvailable functions:")
    for fn in funcs:
        try:
            f = getattr(dll, fn)
            print(f"  {fn}: OK")
        except Exception as e:
            print(f"  {fn}: NOT FOUND - {e}")
            
except Exception as e:
    print(f"DLL load error: {e}")
    import traceback
    traceback.print_exc()
