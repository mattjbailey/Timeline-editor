"""
Debug script: Tests VLC vmem -> NDI frame pipeline.
Run with: python test_ndi_video.py <video_file>
"""
import sys
import os
import time
import ctypes

# ---- Step 1: Check NDI ----
print("=" * 60)
print("STEP 1: NDI Runtime")
try:
    from shared.ndi_output import NDI_AVAILABLE, get_ndi_status, NDISenderRaw
    print(f"  NDI_AVAILABLE: {NDI_AVAILABLE}")
    print(f"  Status: {get_ndi_status()}")
except Exception as e:
    print(f"  FAILED to import shared.ndi_output: {e}")
    sys.exit(1)

if not NDI_AVAILABLE:
    print("  NDI runtime not found - cannot continue")
    sys.exit(1)

# ---- Step 2: Check VLC ----
print("\nSTEP 2: VLC")
try:
    import vlc
    print(f"  python-vlc version: {vlc.__version__}")
    inst = vlc.Instance('--quiet')
    print(f"  VLC Instance created OK")
    inst.release()
except Exception as e:
    print(f"  FAILED: {e}")
    sys.exit(1)

# ---- Step 3: Find a video file ----
print("\nSTEP 3: Video file")
if len(sys.argv) > 1:
    video_path = sys.argv[1]
else:
    # Try to find any video in common locations
    for ext in ('*.mp4', '*.avi', '*.mkv', '*.mov'):
        import glob
        files = glob.glob(os.path.join(os.path.expanduser('~'), 'Videos', ext))
        if files:
            video_path = files[0]
            break
    else:
        print("  No video file provided. Usage: python test_ndi_video.py <video.mp4>")
        sys.exit(1)

print(f"  Video: {video_path}")
if not os.path.isfile(video_path):
    print(f"  ERROR: File not found!")
    sys.exit(1)

# ---- Step 4: Create NDI sender ----
print("\nSTEP 4: NDI Sender")
W, H = 1280, 720
STRIDE = W * 4
sender = NDISenderRaw("TE_Debug_Test", W, H, 30)
print(f"  Sender active: {sender.is_active}")
if not sender.is_active:
    print("  ERROR: Sender not active!")
    sys.exit(1)

# ---- Step 5: Send a solid color test frame (no VLC) ----
print("\nSTEP 5: Send test frame (solid blue - no VLC)")
test_frame = bytearray(STRIDE * H)
for i in range(W * H):
    offset = i * 4
    test_frame[offset] = 255    # B
    test_frame[offset+1] = 0    # G
    test_frame[offset+2] = 0    # R
    test_frame[offset+3] = 255  # A
sender.send_frame_bgra(bytes(test_frame), W, H, STRIDE)
print("  Sent! Check your NDI receiver for a solid BLUE frame from 'TE_Debug_Test'")
print("  Waiting 3 seconds...")
# Send multiple frames so receiver can pick it up
for i in range(90):  # 3 seconds at 30fps
    sender.send_frame_bgra(bytes(test_frame), W, H, STRIDE)
    time.sleep(1/30)
print("  Done sending test frames")

input("\n  >> Did you see the blue frame in NDI receiver? (press Enter to continue) ")

# ---- Step 6: VLC vmem test ----
print("\nSTEP 6: VLC vmem callback test")
frame_buf = (ctypes.c_ubyte * (STRIDE * H))()
buf_addr = ctypes.addressof(frame_buf)
frame_count = [0]
errors = []

@ctypes.CFUNCTYPE(ctypes.c_void_p, ctypes.c_void_p, ctypes.POINTER(ctypes.c_void_p))
def lock_cb(opaque, planes):
    planes[0] = buf_addr
    return 0

@ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_void_p, ctypes.POINTER(ctypes.c_void_p))
def unlock_cb(opaque, picture, planes):
    frame_count[0] += 1
    if frame_count[0] <= 3:
        print(f"    vmem callback #{frame_count[0]} fired!")
    # Check if buffer has non-zero data
    if frame_count[0] == 1:
        sample = bytes(frame_buf[:100])
        non_zero = sum(1 for b in sample if b != 0)
        print(f"    First 100 bytes: {non_zero} non-zero")

@ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_void_p)
def display_cb(opaque, picture):
    pass

# Keep references alive
_cbs = (lock_cb, unlock_cb, display_cb)

print(f"  Creating VLC instance with --vout=vmem...")

# Try different VLC arg combinations
for attempt, vlc_args in enumerate([
    ['--quiet', '--no-video-title-show', '--no-osd', '--no-audio', '--vout=vmem'],
    ['--quiet', '--no-video-title-show', '--no-osd', '--no-audio'],
    ['--quiet', '--vout=vmem'],
]):
    print(f"\n  Attempt {attempt+1}: args={vlc_args}")
    frame_count[0] = 0

    try:
        inst = vlc.Instance(*vlc_args)
        player = inst.media_player_new()

        player.video_set_callbacks(lock_cb, unlock_cb, display_cb, None)
        player.video_set_format("RV32", W, H, STRIDE)

        media = inst.media_new(video_path)
        player.set_media(media)

        try:
            player.audio_set_volume(0)
            player.audio_set_mute(True)
        except Exception:
            pass

        print(f"  Playing video for 5 seconds...")
        player.play()

        for i in range(50):  # 5 seconds
            time.sleep(0.1)
            state = player.get_state()
            if i == 0 or i == 10 or i == 20:
                print(f"    t={i*0.1:.1f}s state={state} frames={frame_count[0]}")

        print(f"  Final frame count: {frame_count[0]}")
        print(f"  Player state: {player.get_state()}")

        player.stop()
        media.release()
        player.release()
        inst.release()

        if frame_count[0] > 0:
            print(f"  SUCCESS with attempt {attempt+1}!")
            break
        else:
            print(f"  No frames received with these args, trying next...")

    except Exception as e:
        print(f"  ERROR: {e}")
        import traceback
        traceback.print_exc()

# ---- Step 7: Full pipeline test ----
if frame_count[0] > 0:
    print(f"\nSTEP 7: Full VLC vmem -> NDI pipeline (10 seconds)")
    frame_count[0] = 0
    ndi_sent = [0]

    @ctypes.CFUNCTYPE(ctypes.c_void_p, ctypes.c_void_p, ctypes.POINTER(ctypes.c_void_p))
    def lock_cb2(opaque, planes):
        planes[0] = buf_addr
        return 0

    @ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_void_p, ctypes.POINTER(ctypes.c_void_p))
    def unlock_cb2(opaque, picture, planes):
        frame_count[0] += 1
        try:
            raw = bytes(frame_buf)
            sender.send_frame_bgra(raw, W, H, STRIDE)
            ndi_sent[0] += 1
        except Exception as exc:
            if ndi_sent[0] == 0:
                print(f"    NDI send error: {exc}")

    @ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_void_p)
    def display_cb2(opaque, picture):
        pass

    _cbs2 = (lock_cb2, unlock_cb2, display_cb2)

    winning_args = vlc_args  # from the successful attempt above
    inst = vlc.Instance(*winning_args)
    player = inst.media_player_new()
    player.video_set_callbacks(lock_cb2, unlock_cb2, display_cb2, None)
    player.video_set_format("RV32", W, H, STRIDE)
    media = inst.media_new(video_path)
    player.set_media(media)
    try:
        player.audio_set_volume(0)
        player.audio_set_mute(True)
    except Exception:
        pass

    player.play()
    print("  Playing... check your NDI receiver for video from 'TE_Debug_Test'")
    for i in range(100):
        time.sleep(0.1)
        if i % 20 == 0:
            print(f"    t={i*0.1:.1f}s  vlc_frames={frame_count[0]}  ndi_sent={ndi_sent[0]}")

    print(f"\n  RESULT: VLC delivered {frame_count[0]} frames, {ndi_sent[0]} sent to NDI")
    player.stop()
    media.release()
    player.release()
    inst.release()
else:
    print("\nSTEP 7: SKIPPED - VLC vmem not working")

# ---- Cleanup ----
print("\nCleaning up...")
sender.destroy()
print("Done!")
