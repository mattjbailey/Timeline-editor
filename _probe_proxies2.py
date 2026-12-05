import subprocess, imageio_ffmpeg, os, re
ff = imageio_ffmpeg.get_ffmpeg_exe()
proxies = {
    'Billie Eilish': r'C:\Users\mattj\AppData\Local\Temp\ld_video_proxies\proxy_54130b398be4.mkv',
    'Charlie Puth': r'C:\Users\mattj\AppData\Local\Temp\ld_video_proxies\proxy_0d0f3fa36ceb.mkv',
    'Olivia Dean': r'C:\Users\mattj\AppData\Local\Temp\ld_video_proxies\proxy_4770c510459e.mkv',
}
for name, p in proxies.items():
    r = subprocess.run([ff, '-i', p], capture_output=True, text=True, creationflags=0x08000000)
    stderr = r.stderr
    dur = re.search(r'Duration: (\S+),', stderr)
    fps = re.search(r'(\d+\.?\d*) fps', stderr)
    stream = re.search(r'Stream.*Video.*?(\d{3,5})x(\d{3,5})', stderr)
    dur_str = dur.group(1) if dur else 'N/A'
    fps_str = fps.group(1) if fps else 'N/A'
    size_str = (stream.group(1) + 'x' + stream.group(2)) if stream else 'N/A'
    print(f'{name}: dur={dur_str}, fps={fps_str}, size={size_str}')
    for line in stderr.split('\n'):
        if 'Stream' in line and 'Video' in line:
            print('  ' + line.strip()[:120])
