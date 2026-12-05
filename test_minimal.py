#!/usr/bin/env python3
"""Minimal test of ltc_decoder_create."""
import ctypes
import os

print("Starting minimal test...")

# Add DLL directories
msys_path = r"C:\msys64\usr\bin"
dll_path = r"C:\program\build_deps\libltc-install\bin\msys-ltc-11.dll"

if hasattr(os, 'add_dll_directory'):
    os.add_dll_directory(msys_path)
    os.add_dll_directory(os.path.dirname(dll_path))
    print("Added DLL directories")

# Load DLL
dll = ctypes.CDLL(dll_path)
print(f"DLL loaded: {dll}")

# Set up ltc_decoder_create
# LTCDecoder* ltc_decoder_create(int apv, int queue_size)
dll.ltc_decoder_create.restype = ctypes.c_void_p
dll.ltc_decoder_create.argtypes = [ctypes.c_int, ctypes.c_int]

# apv = audio frames per video frame = sample_rate / fps
sample_rate = 44100
fps = 30
apv = sample_rate // fps  # 1470
queue_size = 32

print(f"Creating decoder with apv={apv}, queue_size={queue_size}")
decoder = dll.ltc_decoder_create(apv, queue_size)
print(f"Decoder pointer: {decoder}")

if decoder:
    print("SUCCESS: Decoder created!")
    
    # Try to write some data
    import numpy as np
    
    dll.ltc_decoder_write_float.restype = None
    dll.ltc_decoder_write_float.argtypes = [
        ctypes.c_void_p,
        ctypes.POINTER(ctypes.c_float),
        ctypes.c_size_t,
        ctypes.c_longlong
    ]
    
    # Generate test audio (just noise, won't produce LTC frames)
    audio = np.random.randn(4096).astype(np.float32) * 0.1
    buf_ptr = audio.ctypes.data_as(ctypes.POINTER(ctypes.c_float))
    
    print("Writing audio data...")
    dll.ltc_decoder_write_float(decoder, buf_ptr, len(audio), 0)
    print("Write succeeded!")
    
    # Check queue
    dll.ltc_decoder_queue_length.restype = ctypes.c_int
    dll.ltc_decoder_queue_length.argtypes = [ctypes.c_void_p]
    
    q_len = dll.ltc_decoder_queue_length(decoder)
    print(f"Queue length: {q_len}")
    
    # Free decoder
    dll.ltc_decoder_free.restype = ctypes.c_int
    dll.ltc_decoder_free.argtypes = [ctypes.c_void_p]
    dll.ltc_decoder_free(decoder)
    print("Decoder freed!")
else:
    print("FAILED: Decoder returned NULL")

print("Test complete!")
