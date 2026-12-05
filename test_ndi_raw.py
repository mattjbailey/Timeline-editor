"""
Minimal NDI send test — bypasses shared.ndi_output to test raw ctypes calls.
Usage: python test_ndi_raw.py
"""
import ctypes
import ctypes.wintypes
import os
import sys
import time

# Find the DLL
DLL_NAME = "Processing.NDI.Lib.x64.dll"
dll_path = None

# Check lighting_designer/libs
src = os.path.dirname(os.path.abspath(__file__))
candidate = os.path.join(src, "lighting_designer", "libs", DLL_NAME)
if os.path.isfile(candidate):
    dll_path = candidate

if not dll_path:
    for var in ("NDI_RUNTIME_DIR_V6", "NDI_RUNTIME_DIR_V5"):
        d = os.environ.get(var, "")
        if d:
            c = os.path.join(d, DLL_NAME)
            if os.path.isfile(c):
                dll_path = c
                break

print(f"DLL path: {dll_path}")
assert dll_path and os.path.isfile(dll_path), "NDI DLL not found!"

dll = ctypes.CDLL(dll_path)
print(f"DLL loaded: {dll}")

# Initialize
init_fn = dll.NDIlib_initialize
init_fn.restype = ctypes.c_bool
ok = init_fn()
print(f"NDIlib_initialize: {ok}")
assert ok, "NDIlib_initialize failed!"

# Structures
class SendCreate(ctypes.Structure):
    _fields_ = [
        ("p_ndi_name", ctypes.c_char_p),
        ("p_groups", ctypes.c_char_p),
        ("clock_video", ctypes.c_bool),
        ("clock_audio", ctypes.c_bool),
    ]

class VideoFrame(ctypes.Structure):
    _fields_ = [
        ("xres", ctypes.c_int),
        ("yres", ctypes.c_int),
        ("FourCC", ctypes.c_int),
        ("frame_rate_N", ctypes.c_int),
        ("frame_rate_D", ctypes.c_int),
        ("picture_aspect_ratio", ctypes.c_float),
        ("frame_format_type", ctypes.c_int),
        ("timecode", ctypes.c_int64),
        ("p_data", ctypes.c_void_p),
        ("line_stride_in_bytes", ctypes.c_int),
        ("p_metadata", ctypes.c_char_p),
        ("timestamp", ctypes.c_int64),
    ]

BGRA = ord('B') | (ord('G') << 8) | (ord('R') << 16) | (ord('A') << 24)

# Create send instance
desc = SendCreate(
    p_ndi_name=b"NDI_RAW_TEST",
    p_groups=None,
    clock_video=True,   # Let NDI pace the frames
    clock_audio=False,
)

# Try both function names
for fn_name in ("NDIlib_send_create_v2", "NDIlib_send_create"):
    try:
        create_fn = getattr(dll, fn_name)
        create_fn.restype = ctypes.c_void_p
        create_fn.argtypes = [ctypes.POINTER(SendCreate)]
        sender = create_fn(ctypes.byref(desc))
        print(f"{fn_name} returned: {sender} (0x{sender:X} if non-null)")
        if sender:
            print(f"  Using {fn_name}")
            break
    except AttributeError:
        print(f"  {fn_name} not found in DLL")
        continue
else:
    print("FATAL: No send_create function worked!")
    sys.exit(1)

assert sender, "send_create returned NULL!"

# Create a frame: solid green
W, H = 640, 360
STRIDE = W * 4
pixel_data = bytearray(STRIDE * H)
for i in range(W * H):
    off = i * 4
    pixel_data[off] = 0       # B
    pixel_data[off+1] = 255   # G
    pixel_data[off+2] = 0     # R
    pixel_data[off+3] = 255   # A

# Make a persistent ctypes buffer
buf = (ctypes.c_char * len(pixel_data)).from_buffer_copy(bytes(pixel_data))
buf_addr = ctypes.addressof(buf)

send_fn = dll.NDIlib_send_send_video_v2
send_fn.argtypes = [ctypes.c_void_p, ctypes.POINTER(VideoFrame)]
send_fn.restype = None

print(f"\nSending green frames for 10s at 30fps from 'NDI_RAW_TEST'...")
print(f"  Resolution: {W}x{H}, FourCC: BGRA (0x{BGRA:08X})")
print(f"  Buffer addr: 0x{buf_addr:X}, size: {len(pixel_data)}")
print(f"  clock_video=True (NDI will pace sends)")
print(f"\n  >>> Check your NDI receiver NOW for source 'NDI_RAW_TEST' <<<\n")

for i in range(300):  # 10 seconds * 30fps
    tc = int(i * (10_000_000 / 30))
    frame = VideoFrame(
        xres=W,
        yres=H,
        FourCC=BGRA,
        frame_rate_N=30,
        frame_rate_D=1,
        picture_aspect_ratio=float(W) / float(H),
        frame_format_type=1,  # progressive
        timecode=tc,
        p_data=buf_addr,
        line_stride_in_bytes=STRIDE,
        p_metadata=None,
        timestamp=0,
    )
    send_fn(sender, ctypes.byref(frame))
    if i == 0:
        print(f"  First frame sent!")
    if i % 90 == 0:
        print(f"  Sent {i+1} frames...")

print(f"\nDone! Sent 300 frames.")

# Destroy
destroy_fn = dll.NDIlib_send_destroy
destroy_fn.argtypes = [ctypes.c_void_p]
destroy_fn.restype = None
destroy_fn(sender)

dll.NDIlib_destroy()
print("Cleaned up.")
