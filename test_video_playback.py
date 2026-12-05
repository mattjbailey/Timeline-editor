"""
Test script to verify video playback in the Visualizer tab.
Creates a test video, adds it as a visualizer item, and attempts playback.
"""
import sys
import os
import tempfile
import time

# Ensure we're in the right directory
os.chdir(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, 'lighting_designer')

def create_test_video():
    """Create a small test video file for testing."""
    import cv2
    import numpy as np
    
    tmp_path = os.path.join(tempfile.gettempdir(), 'viz_test_video.mp4')
    fourcc = cv2.VideoWriter_fourcc(*'mp4v')
    writer = cv2.VideoWriter(tmp_path, fourcc, 30.0, (320, 240))
    for i in range(90):  # 3 seconds at 30fps
        frame = np.zeros((240, 320, 3), dtype=np.uint8)
        frame[:, :, i % 3] = min(255, (i * 10) % 256)
        writer.write(frame)
    writer.release()
    print(f"[Test] Created test video: {tmp_path}")
    return tmp_path


def test_video_decoder_standalone(video_path):
    """Test VideoDecoder independently."""
    print("\n=== Test 1: VideoDecoder standalone ===")
    from visualizer_engine import VideoDecoder
    
    decoder = VideoDecoder(video_path, loop=True)
    print(f"  is_open: {decoder.is_open}")
    print(f"  fps: {decoder.fps}")
    
    if decoder.is_open:
        frame = decoder.read_frame()
        print(f"  First frame: {'OK' if frame is not None else 'NONE'}")
        if frame:
            print(f"  Frame size: {frame.width()}x{frame.height()}")
            print(f"  Frame format: {frame.format()}")
            print(f"  Frame isNull: {frame.isNull()}")
        
        ok_count = 0
        for i in range(10):
            f = decoder.read_frame()
            if f is not None:
                ok_count += 1
        print(f"  Next 10 frames: {ok_count}/10 OK")
        decoder.release()
    else:
        print("  FAILED: Decoder could not open video!")
    print()


def test_engine_play(video_path):
    """Test VisualizerEngine.play() with a video item."""
    print("=== Test 2: VisualizerEngine.play() ===")
    from visualizer_engine import VisualizerEngine, VisualizerItem, VisualizerCanvas
    
    engine = VisualizerEngine()
    canvas = VisualizerCanvas()
    engine.set_preview_canvas(canvas)
    print(f"  Engine created, canvas set: {engine._preview_canvas is not None}")
    
    item = VisualizerItem(
        name="Test Video",
        source_type="video",
        video_path=video_path,
        loop=True,
    )
    print(f"  Item created: type={item.source_type}, path='{item.video_path}'")
    
    engine.play(item)
    print(f"  After play(): playing={engine.is_playing}")
    print(f"  decoder={engine._video_decoder is not None}")
    if engine._video_decoder:
        print(f"  decoder.is_open={engine._video_decoder.is_open}")
    print(f"  effect={engine._active_effect is not None}")
    print(f"  timer active={engine._render_timer.isActive()}")
    
    from PyQt6.QtCore import QCoreApplication
    frame_count = [0]
    
    def on_frame(frame):
        frame_count[0] += 1
        if frame_count[0] == 1:
            print(f"  First frame via signal! size={frame.width()}x{frame.height()}, isNull={frame.isNull()}")
    
    engine.frame_ready.connect(on_frame)
    
    start = time.time()
    while time.time() - start < 2.0:
        QCoreApplication.processEvents()
        time.sleep(0.01)
    
    print(f"  Total frames in 2s: {frame_count[0]}")
    print(f"  Canvas has frame: {canvas._frame is not None}")
    
    engine.stop()
    print()


def test_play_item_function(video_path):
    """Test the _play_item function path."""
    print("=== Test 3: _play_item() function ===")
    from visualizer_engine import VisualizerItem, VisualizerCanvas
    from visualizer_tab import _play_item, _ensure_engine
    
    class MockProject:
        _visualizer_items = []
        _visualizer_pages = []
    
    class MockGUI:
        project = MockProject()
        _viz_active_item_id = None
        _viz_engine = None
        _viz_dmx_toggle = None
        _viz_page_tabs = None
        _viz_buttons = {}
    
    gui = MockGUI()
    
    item = VisualizerItem(
        name="Test Video",
        source_type="video",
        video_path=video_path,
        loop=True,
    )
    gui.project._visualizer_items.append(item)
    
    print(f"  Item video_path: '{item.video_path}'")
    
    _ensure_engine(gui)
    print(f"  Engine created: {gui._viz_engine is not None}")
    
    canvas = VisualizerCanvas()
    gui._viz_engine.set_preview_canvas(canvas)
    
    print(f"  Calling _play_item...")
    try:
        _play_item(gui, item)
        print(f"  _play_item completed successfully")
    except Exception as e:
        print(f"  _play_item FAILED: {e}")
        import traceback
        traceback.print_exc()
        return
    
    print(f"  engine.is_playing: {gui._viz_engine.is_playing}")
    print(f"  decoder: {gui._viz_engine._video_decoder is not None}")
    if gui._viz_engine._video_decoder:
        print(f"  decoder.is_open: {gui._viz_engine._video_decoder.is_open}")
    
    from PyQt6.QtCore import QCoreApplication
    frame_count = [0]
    gui._viz_engine.frame_ready.connect(lambda f: frame_count.__setitem__(0, frame_count[0] + 1))
    
    start = time.time()
    while time.time() - start < 1.0:
        QCoreApplication.processEvents()
        time.sleep(0.01)
    
    print(f"  Frames in 1s: {frame_count[0]}")
    print(f"  Canvas has frame: {canvas._frame is not None}")
    
    gui._viz_engine.stop()
    print()


if __name__ == '__main__':
    os.environ['QT_QPA_PLATFORM'] = 'offscreen'
    from PyQt6.QtWidgets import QApplication
    app = QApplication(sys.argv)
    
    video_path = create_test_video()
    
    test_video_decoder_standalone(video_path)
    test_engine_play(video_path)
    test_play_item_function(video_path)
    
    try:
        os.remove(video_path)
    except Exception:
        pass
    
    print("=== ALL TESTS COMPLETE ===")
