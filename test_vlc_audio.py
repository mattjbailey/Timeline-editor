"""
Minimal VLC audio test - prove audio works even without video window.
"""
import vlc
import time

# Create a simple test with a known audio file (or video file treated as audio)
# Try to find an MP3 or any media file
import os

# Look for any media file
media_file = None
search_paths = [
    os.path.expanduser("~\\Music"),
    os.path.expanduser("~\\Videos"),
    "C:\\Windows\\Media",  # Windows system sounds
]

for search_path in search_paths:
    if not os.path.exists(search_path):
        continue
    for root, dirs, files in os.walk(search_path):
        for f in files:
            if f.endswith(('.mp3', '.wav', '.mp4', '.mkv', '.avi', '.wma')):
                media_file = os.path.join(root, f)
                break
        if media_file:
            break
    if media_file:
        break

if not media_file:
    print("No media file found!")
    exit(1)

print(f"Testing with: {media_file}")

# Create VLC instance
instance = vlc.Instance('--quiet', '--no-xlib')
player = instance.media_player_new()

# Set HWND to 0 (no window) - this is what we do in VideoPlayer
player.set_hwnd(0)

# Load media
media = instance.media_new(media_file)
player.set_media(media)

# Parse to get duration
media.parse_with_options(vlc.MediaParseFlag.local, 3000)
time.sleep(0.5)  # Wait for parse

print(f"Duration: {media.get_duration() / 1000:.2f}s")

# Play
print("Playing (audio should start even with HWND=0)...")
player.play()

# Wait and check state
for i in range(30):
    time.sleep(0.5)
    state = player.get_state()
    pos = player.get_time() / 1000 if player.get_time() else 0
    print(f"  State: {state}, Position: {pos:.2f}s")
    if state == vlc.State.Ended or state == vlc.State.Error:
        break
    if i == 5:
        print("  (Should be hearing audio now if it works)")

player.stop()
media.release()
instance.release()
print("Done")
