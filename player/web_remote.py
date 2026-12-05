"""
Web Remote Control Server for Timeline Player

Provides a mobile-friendly web interface for controlling the player
from any device on the same network (iPhone, iPad, Android, browser).

Features:
- PIN-based authentication
- Real-time state sync via WebSocket
- Touch-friendly responsive design
- Full transport control (play, pause, stop, go, next, prev)
- Cue list view with status
- Master fader and blackout
"""

import os
import threading
import logging
from typing import Optional, Dict, Any, Callable
from functools import wraps

# Flask and SocketIO
try:
    from flask import Flask, render_template, request, session, redirect, url_for, jsonify
    from flask_socketio import SocketIO, emit
    HAS_FLASK = True
except ImportError:
    HAS_FLASK = False
    Flask = None
    SocketIO = None


class WebRemoteServer:
    """Web server for remote control of Timeline Player."""
    
    def __init__(self, player_gui):
        """
        Initialize the web remote server.
        
        Args:
            player_gui: Reference to TimelinePlayerGUI instance
        """
        self.player = player_gui
        self.app = None  # Flask app
        self.socketio = None  # SocketIO instance
        self.server_thread: Optional[threading.Thread] = None
        self.is_running = False
        
        # Settings (loaded from player settings)
        self.enabled = False
        self.port = 8080
        self.pin = "1234"
        
        # State cache for efficient updates
        self._last_state: Dict[str, Any] = {}
        
        # Suppress Flask logging
        log = logging.getLogger('werkzeug')
        log.setLevel(logging.ERROR)
        
    def _require_auth(self, f):
        """Decorator to require PIN authentication."""
        @wraps(f)
        def decorated(*args, **kwargs):
            if not session.get('authenticated'):
                return redirect(url_for('login'))
            return f(*args, **kwargs)
        return decorated
    
    def _create_app(self):
        """Create and configure the Flask app."""
        if not HAS_FLASK:
            print("[WebRemote] Flask not available - install flask and flask-socketio")
            return None
        
        # Get template and static directories
        base_dir = os.path.dirname(os.path.abspath(__file__))
        template_dir = os.path.join(base_dir, 'templates')
        static_dir = os.path.join(base_dir, 'static')
        
        # Ensure directories exist
        os.makedirs(template_dir, exist_ok=True)
        os.makedirs(static_dir, exist_ok=True)
        
        app = Flask(__name__, 
                   template_folder=template_dir,
                   static_folder=static_dir)
        app.secret_key = os.urandom(24)
        
        # Configure SocketIO with proper error handling
        socketio = SocketIO(app, cors_allowed_origins="*", async_mode='threading', logger=False, engineio_logger=False)
        
        # Store reference
        self.app = app
        self.socketio = socketio
        
        # Error handler for unhandled exceptions
        @app.errorhandler(Exception)
        def handle_exception(e):
            print(f"[WebRemote] Unhandled error: {e}")
            return jsonify({'error': 'Internal server error'}), 500
        
        # ===== Routes =====
        
        @app.route('/')
        def index():
            try:
                if not session.get('authenticated'):
                    return redirect(url_for('login'))
                return render_template('remote.html')
            except Exception as e:
                print(f"[WebRemote] Error in index: {e}")
                return f"Error: {e}", 500
        
        @app.route('/login', methods=['GET', 'POST'])
        def login():
            error = None
            if request.method == 'POST':
                pin = request.form.get('pin', '')
                if pin == self.pin:
                    session['authenticated'] = True
                    return redirect(url_for('index'))
                else:
                    error = "Invalid PIN"
            return render_template('login.html', error=error)
        
        @app.route('/logout')
        def logout():
            session.pop('authenticated', None)
            return redirect(url_for('login'))
        
        @app.route('/api/state')
        def get_state():
            """Get current player state."""
            if not session.get('authenticated'):
                return jsonify({'error': 'Not authenticated'}), 401
            return jsonify(self._get_player_state())
        
        @app.route('/api/go', methods=['POST'])
        def api_go():
            """Execute GO command."""
            if not session.get('authenticated'):
                return jsonify({'error': 'Not authenticated'}), 401
            self._call_player_method('_go')
            return jsonify({'success': True})
        
        @app.route('/api/stop', methods=['POST'])
        def api_stop():
            """Execute STOP command."""
            if not session.get('authenticated'):
                return jsonify({'error': 'Not authenticated'}), 401
            self._call_player_method('_stop')
            return jsonify({'success': True})
        
        @app.route('/api/pause', methods=['POST'])
        def api_pause():
            """Toggle pause."""
            if not session.get('authenticated'):
                return jsonify({'error': 'Not authenticated'}), 401
            # Use wrapper that toggles pause/resume
            self._toggle_player_pause()
            return jsonify({'success': True})
        
        @app.route('/api/panic', methods=['POST'])
        def api_panic():
            """Execute PANIC/Blackout command."""
            if not session.get('authenticated'):
                return jsonify({'error': 'Not authenticated'}), 401
            self._call_player_method('_panic')
            return jsonify({'success': True})
        
        @app.route('/api/next', methods=['POST'])
        def api_next():
            """Move to next cue."""
            if not session.get('authenticated'):
                return jsonify({'error': 'Not authenticated'}), 401
            self._call_player_method('_select_next_cue')
            return jsonify({'success': True})
        
        @app.route('/api/prev', methods=['POST'])
        def api_prev():
            """Move to previous cue."""
            if not session.get('authenticated'):
                return jsonify({'error': 'Not authenticated'}), 401
            self._call_player_method('_select_prev_cue')
            return jsonify({'success': True})
        
        @app.route('/api/goto/<int:cue_index>', methods=['POST'])
        def api_goto(cue_index):
            """Go to specific cue."""
            if not session.get('authenticated'):
                return jsonify({'error': 'Not authenticated'}), 401
            self._select_cue_by_index(cue_index)
            return jsonify({'success': True})
        
        @app.route('/api/master/<int:value>', methods=['POST'])
        def api_master(value):
            """Set master fader (0-100)."""
            if not session.get('authenticated'):
                return jsonify({'error': 'Not authenticated'}), 401
            value = max(0, min(100, value))
            self._call_player_method('_set_master_level', value)
            return jsonify({'success': True})
        
        @app.route('/api/blackout', methods=['POST'])
        def api_blackout():
            """Toggle blackout."""
            if not session.get('authenticated'):
                return jsonify({'error': 'Not authenticated'}), 401
            self._call_player_method('_toggle_blackout')
            return jsonify({'success': True})
        
        @app.route('/api/volume/<int:value>', methods=['POST'])
        def api_volume(value):
            """Set audio volume (0-100)."""
            if not session.get('authenticated'):
                return jsonify({'error': 'Not authenticated'}), 401
            value = max(0, min(100, value))
            self._set_volume(value)
            return jsonify({'success': True})
        
        # ===== WebSocket Events =====
        
        @socketio.on('connect')
        def handle_connect():
            try:
                if session.get('authenticated'):
                    emit('state_update', self._get_player_state())
                    print(f"[WebRemote] Client connected from {request.remote_addr}")
                else:
                    print(f"[WebRemote] Unauthenticated connection attempt from {request.remote_addr}")
            except Exception as e:
                print(f"[WebRemote] Error in handle_connect: {e}")
        
        @socketio.on('disconnect')
        def handle_disconnect():
            try:
                print(f"[WebRemote] Client disconnected")
            except Exception as e:
                print(f"[WebRemote] Error in handle_disconnect: {e}")
        
        @socketio.on('request_state')
        def handle_request_state():
            try:
                if session.get('authenticated'):
                    emit('state_update', self._get_player_state())
            except Exception as e:
                print(f"[WebRemote] Error in handle_request_state: {e}")
        
        return app
    
    def _get_player_state(self) -> Dict[str, Any]:
        """Get current player state as dictionary."""
        # Get master level from intensity_var
        master_level = 100
        if hasattr(self.player, 'intensity_var'):
            try:
                master_level = self.player.intensity_var.get()
            except:
                pass
        
        # Get selected cue from standby_item or cue_tree selection
        selected_cue = -1
        if hasattr(self.player, '_standby_item') and self.player._standby_item:
            try:
                item = self.player._standby_item
                if item.startswith('cue_'):
                    selected_cue = int(item.split('_')[1])
            except:
                pass
        
        # Get current cue name
        current_cue_name = "--"
        current_cue_index = getattr(self.player, 'current_cue_index', -1)
        cuesheet = getattr(self.player, 'cuesheet', None)
        if cuesheet and cuesheet.cues and current_cue_index >= 0 and current_cue_index < len(cuesheet.cues):
            cue_dict = cuesheet.cues[current_cue_index]
            current_cue_name = cue_dict.get('name', 'Untitled')
        
        is_playing = getattr(self.player, 'is_playing', False)
        is_paused = getattr(self.player, '_is_paused', False)
        
        state = {
            'is_playing': is_playing,
            'is_paused': is_paused,
            'current_cue_index': current_cue_index,
            'selected_cue': selected_cue,
            'playing_cue': current_cue_index if is_playing else -1,
            'current_cue_name': current_cue_name,
            'armed_cue_index': getattr(self.player, 'armed_cue_index', -1),
            'playhead_pos': getattr(self.player, 'playhead_pos', 0.0),
            'audio_duration': getattr(self.player, 'audio_duration', 0.0),
            'master_level': master_level,
            'blackout': master_level == 0,
            'is_locked': getattr(self.player, 'is_locked', False),
            'cues': [],
            'current_file': '',
            'time_elapsed': '00:00',
            'time_remaining': '00:00',
            'progress': 0,
            'volume': self._get_volume(),
        }
        
        # Get cue list
        cuesheet = getattr(self.player, 'cuesheet', None)
        if cuesheet and cuesheet.cues:
            for i, cue_dict in enumerate(cuesheet.cues):
                # Cues are stored as dicts in the cuesheet
                cue_data = {
                    'index': i,
                    'number': cue_dict.get('number', str(i + 1)),
                    'name': cue_dict.get('name', 'Untitled'),
                    'media_file': os.path.basename(cue_dict.get('media_file', '')) if cue_dict.get('media_file') else '',
                    'state': cue_dict.get('state', 'STANDBY'),
                    'is_current': i == state['current_cue_index'],
                    'is_armed': i == state['armed_cue_index'],
                }
                state['cues'].append(cue_data)
        
        # Format time display
        pos = state['playhead_pos']
        dur = state['audio_duration']
        
        def format_time(seconds):
            if seconds < 0:
                seconds = 0
            h = int(seconds // 3600)
            m = int((seconds % 3600) // 60)
            s = int(seconds % 60)
            if h > 0:
                return f"{h:02d}:{m:02d}:{s:02d}"
            return f"{m:02d}:{s:02d}"
        
        state['time_elapsed'] = format_time(pos)
        state['time_remaining'] = format_time(max(0, dur - pos))
        state['progress'] = (pos / dur * 100) if dur > 0 else 0
        
        # Current file name
        audio_file = getattr(self.player, 'audio_file', None)
        if audio_file:
            state['current_file'] = os.path.basename(audio_file)
        
        # Redundancy state
        redundancy_enabled = getattr(self.player, '_redundancy_enabled', False)
        redundancy_mode = getattr(self.player, '_redundancy_mode', 'standalone')
        redundancy_is_active = getattr(self.player, '_redundancy_is_active', True)
        redundancy_partner_connected = getattr(self.player, '_redundancy_partner_connected', False)
        
        state['redundancy'] = {
            'enabled': redundancy_enabled,
            'mode': redundancy_mode,  # 'standalone', 'primary', 'backup'
            'is_active': redundancy_is_active,  # True = outputs enabled, False = shadow mode
            'partner_connected': redundancy_partner_connected,
        }
        
        # Determine if controls should be disabled (backup in shadow mode)
        # Controls are disabled when: backup mode AND not active (shadow mode)
        state['controls_disabled'] = (redundancy_mode == 'backup' and not redundancy_is_active)
        
        return state
    
    def _call_player_method(self, method_name: str, *args):
        """Safely call a method on the player from the web thread."""
        method = getattr(self.player, method_name, None)
        if method and callable(method):
            try:
                # Schedule call on main thread using Tk's after()
                if hasattr(self.player, 'root'):
                    self.player.root.after(0, lambda: method(*args))
                else:
                    method(*args)
            except Exception as e:
                print(f"[WebRemote] Error calling {method_name}: {e}")
    
    def _toggle_player_pause(self):
        """Toggle pause/resume on the player."""
        is_paused = getattr(self.player, '_is_paused', False)
        if is_paused:
            self._call_player_method('_resume_playback')
        else:
            self._call_player_method('_pause_playback')
    
    def _select_cue_by_index(self, index: int):
        """Select a cue by index."""
        print(f"[WebRemote] _select_cue_by_index called with index={index}")
        if hasattr(self.player, 'cue_tree'):
            def do_select():
                item_id = f"cue_{index}"
                print(f"[WebRemote] do_select: item_id={item_id}, exists={self.player.cue_tree.exists(item_id)}")
                if self.player.cue_tree.exists(item_id):
                    self.player.cue_tree.selection_set(item_id)
                    self.player.cue_tree.focus(item_id)
                    self.player.cue_tree.see(item_id)
                    if hasattr(self.player, '_standby_item'):
                        self.player._standby_item = item_id
                        print(f"[WebRemote] Set _standby_item to {item_id}")
                    # Trigger the selection update to refresh next cue display
                    if hasattr(self.player, '_update_next_cue_indicator'):
                        self.player._update_next_cue_indicator()
                    # Also trigger _on_cue_select to update displays
                    if hasattr(self.player, '_on_cue_select'):
                        self.player._on_cue_select(None)
                else:
                    print(f"[WebRemote] ERROR: item_id {item_id} does not exist in cue_tree")
            if hasattr(self.player, 'root'):
                self.player.root.after(0, do_select)
        else:
            print(f"[WebRemote] ERROR: player has no cue_tree")
    
    def _get_volume(self) -> int:
        """Get current audio volume (0-100)."""
        # Try audio_player first
        if hasattr(self.player, 'audio_player') and self.player.audio_player:
            try:
                return int(self.player.audio_player.get_volume() * 100)
            except:
                pass
        # Try video_player (note: stored as _video_player in Player GUI)
        video_player = getattr(self.player, '_video_player', None) or getattr(self.player, 'video_player', None)
        if video_player:
            try:
                return video_player.get_volume()
            except:
                pass
        return 100
    
    def _set_volume(self, value: int):
        """Set audio volume (0-100)."""
        print(f"[WebRemote] _set_volume called with value={value}")
        volume_float = value / 100.0
        
        def do_set_volume():
            print(f"[WebRemote] do_set_volume executing, value={value}")
            # Set on audio_player
            if hasattr(self.player, 'audio_player') and self.player.audio_player:
                try:
                    self.player.audio_player.set_volume(volume_float)
                    print(f"[WebRemote] Set audio_player volume to {volume_float}")
                except Exception as e:
                    print(f"[WebRemote] Error setting audio volume: {e}")
            # Set on video_player (note: stored as _video_player in Player GUI)
            video_player = getattr(self.player, '_video_player', None) or getattr(self.player, 'video_player', None)
            if video_player:
                try:
                    video_player.set_volume(value)
                    print(f"[WebRemote] Called video_player.set_volume({value})")
                except Exception as e:
                    print(f"[WebRemote] Error setting video volume: {e}")
            else:
                print(f"[WebRemote] No video_player available")
            
            # Update GUI audio fader slider
            if hasattr(self.player, 'sub_intensity_var'):
                try:
                    self.player.sub_intensity_var.set(value)
                    self.player.sub_intensity_label.configure(text=f"{value}%")
                except Exception as e:
                    print(f"[WebRemote] Error updating audio fader UI: {e}")
        
        if hasattr(self.player, 'root'):
            self.player.root.after(0, do_set_volume)
        else:
            do_set_volume()
    
    def broadcast_state(self):
        """Broadcast current state to all connected clients."""
        if self.socketio and self.is_running:
            state = self._get_player_state()
            # Always broadcast during playback for smooth time updates
            # Otherwise only broadcast if key state changed
            should_broadcast = state.get('is_playing', False)
            if not should_broadcast:
                # Check if important state changed (ignore time fields for stopped state)
                key_fields = ['is_playing', 'is_paused', 'current_cue_index', 'selected_cue', 'master_level', 'blackout']
                for field in key_fields:
                    if state.get(field) != self._last_state.get(field):
                        should_broadcast = True
                        break
            
            if should_broadcast:
                self._last_state = state
                self.socketio.emit('state_update', state)
    
    def start(self, port: int = 8080, pin: str = "1234"):
        """Start the web server in a background thread."""
        if not HAS_FLASK:
            print("[WebRemote] Cannot start - Flask not installed")
            return False
        
        if self.is_running:
            print("[WebRemote] Server already running")
            return True
        
        self.port = port
        self.pin = pin
        
        # Create app
        self._create_app()
        if not self.app:
            return False
        
        # Start in background thread
        def run_server():
            try:
                print(f"[WebRemote] Starting server on port {self.port}")
                self.socketio.run(
                    self.app, 
                    host='0.0.0.0', 
                    port=self.port, 
                    debug=False,
                    use_reloader=False,
                    log_output=False
                )
            except Exception as e:
                print(f"[WebRemote] Server error: {e}")
                self.is_running = False
        
        self.server_thread = threading.Thread(target=run_server, daemon=True)
        self.server_thread.start()
        self.is_running = True
        
        print(f"[WebRemote] Server started - access at http://localhost:{self.port}")
        return True
    
    def stop(self):
        """Stop the web server."""
        if not self.is_running:
            return
        
        self.is_running = False
        
        # SocketIO doesn't have a clean shutdown from another thread
        # The daemon thread will die when the main app exits
        print("[WebRemote] Server stopped")
    
    def get_url(self) -> str:
        """Get the URL for accessing the remote control."""
        import socket
        try:
            # Get local IP
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            s.connect(('8.8.8.8', 80))
            local_ip = s.getsockname()[0]
            s.close()
            return f"http://{local_ip}:{self.port}"
        except:
            return f"http://localhost:{self.port}"


# Singleton instance
_web_remote: Optional[WebRemoteServer] = None

def get_web_remote(player_gui=None) -> Optional[WebRemoteServer]:
    """Get or create the web remote server instance."""
    global _web_remote
    if _web_remote is None and player_gui is not None:
        _web_remote = WebRemoteServer(player_gui)
    return _web_remote
