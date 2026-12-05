"""
Minimal test to debug VLC embedded preview window.
"""
import tkinter as tk
import sys
import os
import time

# Add parent to path
sys.path.insert(0, os.path.dirname(__file__))

import vlc

def test_embedded_vlc():
    """Test VLC embedded in a tkinter window."""
    
    # Find a video file
    video_file = None
    for path in [os.path.expanduser("~\\Videos"), "C:\\Users\\Public\\Videos"]:
        if os.path.exists(path):
            for f in os.listdir(path):
                if f.lower().endswith(('.mp4', '.mkv', '.avi', '.mov')):
                    video_file = os.path.join(path, f)
                    break
        if video_file:
            break
    
    if not video_file:
        video_file = input("Enter path to a video file: ").strip().strip('"')
    
    if not os.path.exists(video_file):
        print(f"File not found: {video_file}")
        return
    
    print(f"Testing with: {video_file}")
    
    # Create tkinter window
    root = tk.Tk()
    root.title("VLC Embed Test")
    root.geometry("640x400")
    
    # Create canvas for video
    canvas = tk.Canvas(root, bg='black', width=640, height=360)
    canvas.pack(fill='both', expand=True)
    
    # Control buttons
    btn_frame = tk.Frame(root)
    btn_frame.pack(fill='x')
    
    # Create VLC instance with options to prevent external windows
    instance = vlc.Instance(
        '--quiet',
        '--no-xlib',
        '--no-video-title-show',
        '--no-snapshot-preview', 
        '--no-osd',
        '--no-video-deco'
    )
    player = instance.media_player_new()
    
    # Set HWND to 0 initially (prevent default window)
    player.set_hwnd(0)
    print(f"[Init] Player HWND set to 0")
    
    # Load media
    media = instance.media_new(video_file)
    player.set_media(media)
    print(f"[Load] Media set")
    
    # Parse media for duration
    media.parse_with_options(vlc.MediaParseFlag.local, 3000)
    time.sleep(0.3)
    duration = media.get_duration() / 1000
    print(f"[Load] Duration: {duration:.2f}s")
    
    hwnd_set = [False]
    
    def set_hwnd():
        """Set the HWND after window is visible."""
        hwnd = canvas.winfo_id()
        print(f"[HWND] Canvas HWND: {hwnd}")
        player.set_hwnd(hwnd)
        hwnd_set[0] = True
        print(f"[HWND] Player HWND set to canvas")
    
    def play_clicked():
        if not hwnd_set[0]:
            set_hwnd()
        print(f"[Play] Starting playback...")
        result = player.play()
        print(f"[Play] play() returned: {result}")
    
    def pause_clicked():
        player.pause()
        print("[Pause] Paused")
    
    def stop_clicked():
        player.stop()
        print("[Stop] Stopped")
    
    def check_state():
        state = player.get_state()
        pos = player.get_time() / 1000 if player.get_time() else 0
        status_var.set(f"State: {state} | Pos: {pos:.2f}s | HWND set: {hwnd_set[0]}")
        root.after(200, check_state)
    
    tk.Button(btn_frame, text="Set HWND", command=set_hwnd).pack(side='left', padx=5)
    tk.Button(btn_frame, text="Play", command=play_clicked).pack(side='left', padx=5)
    tk.Button(btn_frame, text="Pause", command=pause_clicked).pack(side='left', padx=5)
    tk.Button(btn_frame, text="Stop", command=stop_clicked).pack(side='left', padx=5)
    
    status_var = tk.StringVar(value="Ready")
    tk.Label(root, textvariable=status_var).pack(pady=5)
    
    # Bind Map event to auto-set HWND
    def on_map(event):
        print(f"[Map] Canvas mapped, setting HWND...")
        root.after(100, set_hwnd)  # Slight delay to ensure window is ready
    
    canvas.bind('<Map>', on_map)
    
    root.after(200, check_state)
    
    print("\n=== Window ready. Click 'Play' to test. ===")
    print("If video appears in a SEPARATE window, HWND embedding is broken.")
    print("If video appears in the BLACK CANVAS area, embedding works.\n")
    
    root.mainloop()
    
    player.stop()
    player.release()
    instance.release()
    print("Done")

if __name__ == "__main__":
    test_embedded_vlc()
