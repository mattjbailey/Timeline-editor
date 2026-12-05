"""
OSC (Open Sound Control) utilities for Timeline Editor and Timeline Player.

Provides:
- OSC client for sending messages
- OSC server for receiving messages (with callback support)
- Thread-safe operations
"""

import threading
import time
from typing import Any, Callable, Dict, List, Optional, Tuple, Union


# Try to import python-osc
try:
    from pythonosc.udp_client import SimpleUDPClient
    from pythonosc.osc_message_builder import OscMessageBuilder
    from pythonosc.dispatcher import Dispatcher
    from pythonosc.osc_server import ThreadingOSCUDPServer
    HAS_PYTHONOSC = True
except ImportError:
    HAS_PYTHONOSC = False


class OSCClient:
    """
    Thread-safe OSC client with connection caching.
    
    Usage:
        client = OSCClient()
        client.send("192.168.1.100", 8000, "/play", 1.0)
        client.send("192.168.1.100", 8000, "/volume", 0.8)
    """
    
    def __init__(self, bind_interface: Optional[str] = None):
        """
        Initialize OSC client.
        
        Args:
            bind_interface: Optional interface to bind outgoing socket to
        """
        self.bind_interface = bind_interface
        self._clients: Dict[Tuple[str, int], Any] = {}
        self._lock = threading.Lock()
    
    def _get_client(self, ip: str, port: int) -> Optional[Any]:
        """Get or create a cached client for the target."""
        if not HAS_PYTHONOSC:
            return None
        
        key = (ip, port)
        with self._lock:
            if key not in self._clients:
                try:
                    self._clients[key] = SimpleUDPClient(ip, port)
                except Exception as e:
                    print(f"Error creating OSC client for {ip}:{port}: {e}")
                    return None
            return self._clients[key]
    
    def send(self, ip: str, port: int, address: str, *args) -> bool:
        """
        Send an OSC message.
        
        Args:
            ip: Target IP address
            port: Target port
            address: OSC address (e.g., "/play")
            *args: Message arguments
        
        Returns:
            True if sent successfully
        """
        client = self._get_client(ip, port)
        if client is None:
            return False
        
        try:
            client.send_message(address, list(args) if args else [])
            return True
        except Exception as e:
            print(f"Error sending OSC to {ip}:{port}{address}: {e}")
            return False
    
    def send_bundle(self, ip: str, port: int, 
                    messages: List[Tuple[str, List[Any]]]) -> bool:
        """
        Send multiple OSC messages as a bundle.
        
        Args:
            ip: Target IP address
            port: Target port
            messages: List of (address, args) tuples
        
        Returns:
            True if sent successfully
        """
        # Note: SimpleUDPClient doesn't support bundles directly,
        # so we send messages individually
        success = True
        for address, args in messages:
            if not self.send(ip, port, address, *args):
                success = False
        return success
    
    def clear_cache(self) -> None:
        """Clear cached clients."""
        with self._lock:
            self._clients.clear()


class OSCServer:
    """
    OSC server with callback support.
    
    Usage:
        def handler(address: str, *args):
            print(f"Received {address}: {args}")
        
        server = OSCServer(port=8000, callback=handler)
        server.start()
        # ... later ...
        server.stop()
    """
    
    def __init__(self, port: int = 8000, 
                 interface: str = "0.0.0.0",
                 callback: Optional[Callable[[str, Any], None]] = None):
        """
        Initialize OSC server.
        
        Args:
            port: Port to listen on
            interface: Network interface to bind to
            callback: Function called for each received message
        """
        self.port = port
        self.interface = interface
        self.callback = callback
        
        self._server: Optional[Any] = None
        self._thread: Optional[threading.Thread] = None
        self._running = False
        self._lock = threading.Lock()
        
        # Message handlers for specific addresses
        self._handlers: Dict[str, Callable] = {}
    
    def add_handler(self, address: str, handler: Callable) -> None:
        """
        Add a handler for a specific OSC address.
        
        Args:
            address: OSC address pattern (e.g., "/play")
            handler: Function to call when message is received
        """
        with self._lock:
            self._handlers[address] = handler
    
    def remove_handler(self, address: str) -> None:
        """Remove a handler for an address."""
        with self._lock:
            self._handlers.pop(address, None)
    
    def start(self) -> bool:
        """Start the server. Returns True if started successfully."""
        if not HAS_PYTHONOSC:
            print("Error: python-osc not installed")
            return False
        
        with self._lock:
            if self._running:
                return True
            
            try:
                dispatcher = Dispatcher()
                
                # Set up default handler
                def default_handler(address, *args):
                    # Check for specific handlers first
                    handler = self._handlers.get(address)
                    if handler:
                        try:
                            handler(address, *args)
                        except Exception as e:
                            print(f"Error in OSC handler for {address}: {e}")
                    
                    # Also call general callback if set
                    if self.callback:
                        try:
                            self.callback(address, *args)
                        except Exception as e:
                            print(f"Error in OSC callback: {e}")
                
                dispatcher.set_default_handler(default_handler)
                
                self._server = ThreadingOSCUDPServer(
                    (self.interface, self.port), 
                    dispatcher
                )
                
                self._running = True
                self._thread = threading.Thread(
                    target=self._server.serve_forever,
                    daemon=True
                )
                self._thread.start()
                return True
                
            except Exception as e:
                print(f"Error starting OSC server: {e}")
                self._running = False
                return False
    
    def stop(self) -> None:
        """Stop the server."""
        with self._lock:
            self._running = False
            if self._server:
                try:
                    self._server.shutdown()
                except Exception:
                    pass
                self._server = None
        
        if self._thread:
            self._thread.join(timeout=1.0)
            self._thread = None
    
    @property
    def is_running(self) -> bool:
        """Check if server is running."""
        return self._running


def osc_available() -> bool:
    """Check if OSC support is available."""
    return HAS_PYTHONOSC
