import subprocess, json, os, imageio_ffmpeg, re

ff = imageio_ffmpeg.get_ffmpeg_exe()
proxies = [
    r'C:\Users\mattj\AppData\Local\Temp\ld_video_proxies\proxy_54130b398be4.mkv',
    r'C:\Users\mattj\AppData\Local\Temp\ld_video_proxies\proxy_0d0f3fa36ceb.mkv',
    r'C:\Users\mattj\AppData\Local\Temp\ld_video_proxies\proxy_4770c510459e.mkv',
]
for p in proxies:
    if not os.path.exists(p):
        print(f'NOT FOUND: {p}')
        continue
    r2 = subprocess.run(
        [ff, '-v', 'quiet', '-print_format', 'json', '-show_streams', '-show_format', '-i', p],
        capture_output=True, text=True, timeout=10, creationflags=0x08000000
    )
    if not r2.stdout.strip():
        print(f'ERROR probing {os.path.basename(p)}: {r2.stderr[:100]}')
        continue
    info = json.loads(r2.stdout)
    for s in info.get('streams', []):
        if s.get('codec_type') == 'video':
            nb = s.get('nb_frames', 'N/A')
            fps_str = s.get('avg_frame_rate', '?')
            fmt_dur = info.get('format', {}).get('duration', 'N/A')
            w, h = s.get('width', '?'), s.get('height', '?')
            duration_from_frames = 'N/A'
            if nb != 'N/A' and fps_str != '?':
                try:
                    num, den = fps_str.split('/')
                    fps_val = int(num) / int(den)
                    duration_from_frames = f'{int(nb) / fps_val:.2f}s'
                except Exception:
                    pass
            print(f'{os.path.basename(p)}: {w}x{h}, fps={fps_str}, nb_frames={nb}, format_duration={fmt_dur}, duration_from_frames={duration_from_frames}')
