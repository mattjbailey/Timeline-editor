"""Subprocess-based video frame reader using the ffmpeg binary.

Replaces cv2.VideoCapture for video *file* decoding to avoid crashes
in opencv_videoio_ffmpeg4130_64.dll (0xC0000005 ACCESS_VIOLATION on
Windows — genuine DLL bug, intermittent, varies across console modes).

Uses the ffmpeg binary bundled with imageio-ffmpeg (or system ffmpeg),
piping raw BGR24 frames via stdout.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import numpy as np


def _get_ffmpeg_exe() -> str | None:
    """Return path to an ffmpeg executable, or None."""
    try:
        import imageio_ffmpeg
        p = imageio_ffmpeg.get_ffmpeg_exe()
        if p:
            return p
    except Exception:
        pass
    import shutil
    return shutil.which("ffmpeg")


def _get_ffprobe_exe() -> str | None:
    """Return path to an ffprobe executable, or None."""
    try:
        import imageio_ffmpeg
        ff = imageio_ffmpeg.get_ffmpeg_exe()
        if ff:
            d = os.path.dirname(ff)
            for name in ("ffprobe", "ffprobe.exe"):
                c = os.path.join(d, name)
                if os.path.isfile(c):
                    return c
    except Exception:
        pass
    import shutil
    return shutil.which("ffprobe")


_NO_WINDOW = getattr(subprocess, 'CREATE_NO_WINDOW', 0)


class FFmpegVideoReader:
    """Read video frames via ffmpeg subprocess pipe.

    Provides a subset of the cv2.VideoCapture API used by VideoDecoder:
      .isOpened(), .read(), .seek(frame), .release()

    Metadata (fps, frame_count, width, height, duration) is populated
    from ffprobe on construction.
    """

    def __init__(self, path: str):
        self.path = path
        self.width = 0
        self.height = 0
        self.fps = 30.0
        self.frame_count = 0
        self.duration = 0.0
        self._proc: subprocess.Popen | None = None
        self._frame_bytes = 0
        self._opened = False
        self._pos = 0
        self._ffmpeg = _get_ffmpeg_exe()
        self._probe()

    # ------------------------------------------------------------------
    def _probe(self):
        """Populate metadata via ffprobe / ffmpeg -i."""
        probe = _get_ffprobe_exe()
        if probe:
            try:
                cmd = [
                    probe, "-v", "quiet",
                    "-print_format", "json",
                    "-show_streams", "-show_format",
                    self.path,
                ]
                r = subprocess.run(
                    cmd, capture_output=True, text=True, timeout=15,
                    creationflags=_NO_WINDOW,
                )
                if r.returncode == 0:
                    info = json.loads(r.stdout)
                    for s in info.get("streams", []):
                        if s.get("codec_type") == "video":
                            self.width = int(s.get("width", 0))
                            self.height = int(s.get("height", 0))
                            fps_str = s.get("avg_frame_rate", "0/1")
                            if "/" in fps_str:
                                num, den = fps_str.split("/")[:2]
                                num, den = int(num), int(den)
                                if den > 0:
                                    self.fps = num / den
                            elif fps_str:
                                self.fps = float(fps_str)
                            self.duration = float(
                                info.get("format", {}).get("duration", 0)
                            )
                            fc = int(s.get("nb_frames", 0))
                            if fc > 0:
                                self.frame_count = fc
                            elif self.duration > 0 and self.fps > 0:
                                self.frame_count = int(self.duration * self.fps)
                            break
            except Exception:
                pass

        # Fallback: parse ffmpeg -i stderr
        if self.width == 0 and self._ffmpeg:
            try:
                cmd = [self._ffmpeg, "-i", self.path, "-hide_banner"]
                r = subprocess.run(
                    cmd, capture_output=True, text=True, timeout=10,
                    creationflags=_NO_WINDOW,
                )
                stderr = r.stderr or ""
                m = re.search(
                    r'Video:\s+\w+.*?,\s+(\d{2,5})x(\d{2,5})', stderr
                )
                if m:
                    self.width, self.height = int(m.group(1)), int(m.group(2))
                dm = re.search(
                    r'Duration:\s+(\d+):(\d+):(\d+(?:\.\d+)?)', stderr
                )
                if dm:
                    self.duration = (
                        int(dm.group(1)) * 3600
                        + int(dm.group(2)) * 60
                        + float(dm.group(3))
                    )
                fps_m = re.search(r'(\d+(?:\.\d+)?)\s+fps', stderr)
                if fps_m:
                    self.fps = float(fps_m.group(1))
                if (
                    self.frame_count == 0
                    and self.duration > 0
                    and self.fps > 0
                ):
                    self.frame_count = int(self.duration * self.fps)
            except Exception:
                pass

        if self.fps <= 0:
            self.fps = 30.0
        self._frame_bytes = self.width * self.height * 3

    # ------------------------------------------------------------------
    def _start_pipe(self, start_frame: int = 0):
        """Launch ffmpeg subprocess reading from *start_frame*."""
        self._kill_pipe()
        if not self._ffmpeg or self.width == 0 or self.height == 0:
            return

        cmd = [self._ffmpeg]
        if start_frame > 0 and self.fps > 0:
            cmd += ["-ss", f"{start_frame / self.fps:.3f}"]
        cmd += [
            "-i", self.path,
            "-f", "rawvideo",
            "-pix_fmt", "bgr24",
            "-v", "quiet",
            "-",
        ]

        self._proc = subprocess.Popen(
            cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            creationflags=_NO_WINDOW,
        )
        self._pos = start_frame
        self._opened = True

    def _kill_pipe(self):
        p = self._proc
        if p is not None:
            self._proc = None
            try:
                p.stdout.close()
            except Exception:
                pass
            try:
                p.kill()
                p.wait(timeout=2)
            except Exception:
                pass

    # ------------------------------------------------------------------
    def open(self) -> bool:
        """Start reading from the beginning. Returns True on success."""
        self._start_pipe(0)
        return self._opened

    def isOpened(self) -> bool:
        return (
            self._opened
            and self._proc is not None
            and self._proc.poll() is None
        )

    def read(self) -> tuple[bool, np.ndarray | None]:
        """Read the next frame. Returns ``(success, bgr_ndarray)``."""
        proc = self._proc
        if proc is None or proc.stdout is None:
            return False, None
        try:
            data = proc.stdout.read(self._frame_bytes)
            if data is None or len(data) != self._frame_bytes:
                self._opened = False
                return False, None
            frame = np.frombuffer(data, dtype=np.uint8).reshape(
                self.height, self.width, 3
            ).copy()  # copy so buffer is owned, not referencing pipe
            self._pos += 1
            return True, frame
        except Exception:
            self._opened = False
            return False, None

    def seek(self, frame_number: int):
        """Seek to *frame_number* by restarting the ffmpeg pipe."""
        self._start_pipe(frame_number)

    def get_pos(self) -> int:
        return self._pos

    def release(self):
        self._kill_pipe()
        self._opened = False

    def __del__(self):
        self.release()
