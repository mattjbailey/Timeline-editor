"""DMX Art-Net Timeline Recorder."""
import socket
import time
import threading
import base64


class Recorder:
    """Record DMX events from Art-Net."""
    
    def __init__(self, port=6454):
        self.port = port
        self._lock = threading.Lock()
        self._recording = False
        self.events = []
        self._sock = None
        self._thread = None
    
    @property
    def recording(self):
        with self._lock:
            return self._recording
    
    @recording.setter
    def recording(self, value):
        with self._lock:
            self._recording = value
    
    def start(self):
        """Start recording."""
        self.recording = True
        self.events = []
        
        def record_thread():
            sock = None
            try:
                sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
                sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
                sock.bind(("", self.port))
                sock.settimeout(0.1)
                
                with self._lock:
                    self._sock = sock
                
                start_time = time.perf_counter()
                
                while self.recording:
                    try:
                        data, addr = sock.recvfrom(4096)
                        elapsed = time.perf_counter() - start_time
                        
                        if len(data) > 18:
                            universe = data[14] if len(data) > 14 else 0
                            dmx_data = data[18:18+512] if len(data) > 18 else b""
                            payload_b64 = base64.b64encode(dmx_data).decode()
                            
                            evt = {
                                "t": elapsed,
                                "universe": universe,
                                "opcode": 80,
                                "session": 1,
                                "payload": payload_b64
                            }
                            self.events.append(evt)
                    except socket.timeout:
                        continue
            except Exception as e:
                print(f"Record error: {e}")
            finally:
                # Always close socket in finally block
                with self._lock:
                    self._sock = None
                if sock:
                    try:
                        sock.close()
                    except Exception:
                        pass
        
        self._thread = threading.Thread(target=record_thread, daemon=True)
        self._thread.start()
    
    def stop(self):
        """Stop recording."""
        self.recording = False
        # Don't close socket here - let the thread handle cleanup
    
    def get_events(self):
        """Get recorded events."""
        return self.events
