import sys
sys.path.insert(0, r'C:\app-2-2-2026\lighting_designer')
from ffmpeg_reader import FFmpegVideoReader

proxies = {
    'Olivia Dean': r'C:\Users\mattj\AppData\Local\Temp\ld_video_proxies\proxy_4770c510459e.mkv',
    'Charlie Puth': r'C:\Users\mattj\AppData\Local\Temp\ld_video_proxies\proxy_0d0f3fa36ceb.mkv',
    'Billie Eilish': r'C:\Users\mattj\AppData\Local\Temp\ld_video_proxies\proxy_54130b398be4.mkv',
}

for name, path in proxies.items():
    r = FFmpegVideoReader(path)
    print(f'{name}: fps={r.fps}, frame_count={r.frame_count}, duration={r.duration:.2f}s, '
          f'size={r.width}x{r.height}')
    # What would target_frame be at t=5s?
    for t in [3.0, 5.0, 7.0, 10.0]:
        target = int(t * r.fps)
        done = target >= r.frame_count
        print(f'  t={t}s -> target_frame={target}, >= frame_count({r.frame_count})? {done}')
