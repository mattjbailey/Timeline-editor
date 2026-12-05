"""
Open Fixture Library (OFL) API Client
Downloads and caches fixture profiles from https://open-fixture-library.org
"""

import json
import os
import urllib.request
import urllib.error
from pathlib import Path
from typing import Optional
from dataclasses import dataclass

# Handle both package and script imports
try:
    from .models import FixtureProfile, FixtureMode, FixtureChannel
except ImportError:
    from models import FixtureProfile, FixtureMode, FixtureChannel


# OFL API endpoints
OFL_API_BASE = "https://open-fixture-library.org/api/v1"
OFL_MANUFACTURERS_URL = f"{OFL_API_BASE}/manufacturers"

# Local cache directory
def get_cache_dir() -> Path:
    """Get the fixture cache directory."""
    if os.name == 'nt':  # Windows
        base = Path(os.environ.get('LOCALAPPDATA', os.path.expanduser('~')))
    else:
        base = Path(os.path.expanduser('~/.local/share'))
    cache_dir = base / 'LightingDesigner' / 'fixtures'
    cache_dir.mkdir(parents=True, exist_ok=True)
    return cache_dir


@dataclass
class OFLSearchResult:
    """A search result from OFL."""
    manufacturer: str
    name: str
    key: str  # e.g., "chauvet-dj/intimidator-spot-375z-irc"
    categories: list[str]
    
    @property
    def full_name(self) -> str:
        return f"{self.manufacturer} {self.name}"


class OFLClient:
    """Client for the Open Fixture Library API."""
    
    def __init__(self):
        self.cache_dir = get_cache_dir()
        self._manufacturers_cache: dict | None = None
        self._search_index: list[OFLSearchResult] | None = None
    
    def _fetch_json(self, url: str, timeout: int = 10) -> dict | list | None:
        """Fetch JSON from URL."""
        try:
            req = urllib.request.Request(url, headers={'User-Agent': 'LightingDesigner/1.0'})
            with urllib.request.urlopen(req, timeout=timeout) as response:
                return json.loads(response.read().decode('utf-8'))
        except (urllib.error.URLError, json.JSONDecodeError, TimeoutError) as e:
            print(f"OFL API error: {e}")
            return None
    
    def get_manufacturers(self) -> dict:
        """Get list of all manufacturers from OFL."""
        if self._manufacturers_cache:
            return self._manufacturers_cache
        
        # Try cache file first
        cache_file = self.cache_dir / 'manufacturers.json'
        if cache_file.exists():
            try:
                with open(cache_file, 'r', encoding='utf-8') as f:
                    self._manufacturers_cache = json.load(f)
                    return self._manufacturers_cache
            except:
                pass
        
        # Fetch from API
        data = self._fetch_json(OFL_MANUFACTURERS_URL)
        if data:
            self._manufacturers_cache = data
            # Cache locally
            try:
                with open(cache_file, 'w', encoding='utf-8') as f:
                    json.dump(data, f)
            except:
                pass
        
        return self._manufacturers_cache or {}
    
    def get_manufacturer_fixtures(self, manufacturer_key: str) -> list[dict]:
        """Get fixtures for a specific manufacturer."""
        url = f"{OFL_API_BASE}/manufacturers/{manufacturer_key}"
        data = self._fetch_json(url)
        if data and 'fixtures' in data:
            return data['fixtures']
        return []
    
    def build_search_index(self, progress_callback=None) -> list[OFLSearchResult]:
        """Build a searchable index of all fixtures."""
        if self._search_index:
            return self._search_index
        
        # Check for cached index
        index_file = self.cache_dir / 'search_index.json'
        if index_file.exists():
            try:
                with open(index_file, 'r', encoding='utf-8') as f:
                    data = json.load(f)
                    if data:  # Only use if not empty
                        self._search_index = [
                            OFLSearchResult(
                                manufacturer=r['manufacturer'],
                                name=r['name'],
                                key=r['key'],
                                categories=r.get('categories', [])
                            )
                            for r in data
                        ]
                        return self._search_index
            except:
                pass
        
        # Build from API - fetch each manufacturer's fixtures
        manufacturers = self.get_manufacturers()
        results = []
        
        total = len(manufacturers)
        for i, (mfr_key, mfr_data) in enumerate(manufacturers.items()):
            mfr_name = mfr_data.get('name', mfr_key)
            
            # Fetch this manufacturer's fixtures
            fixtures = self.get_manufacturer_fixtures(mfr_key)
            
            for fixture in fixtures:
                full_key = f"{mfr_key}/{fixture['key']}"
                results.append(OFLSearchResult(
                    manufacturer=mfr_name,
                    name=fixture.get('name', fixture['key']),
                    key=full_key,
                    categories=fixture.get('categories', [])
                ))
            
            if progress_callback:
                progress_callback(i + 1, total, mfr_name)
        
        self._search_index = results
        
        # Cache the index
        if results:
            try:
                with open(index_file, 'w', encoding='utf-8') as f:
                    json.dump([
                        {'manufacturer': r.manufacturer, 'name': r.name, 'key': r.key, 'categories': r.categories}
                        for r in results
                    ], f)
            except:
                pass
        
        return self._search_index
    
    def search(self, query: str, limit: int = 50) -> list[OFLSearchResult]:
        """Search for fixtures by name."""
        index = self.build_search_index()
        query_lower = query.lower()
        query_parts = query_lower.split()
        
        results = []
        for item in index:
            # Check if all query parts match
            text = f"{item.manufacturer} {item.name}".lower()
            if all(part in text for part in query_parts):
                results.append(item)
                if len(results) >= limit:
                    break
        
        return results
    
    def get_fixture(self, key: str) -> FixtureProfile | None:
        """Get a fixture profile by OFL key."""
        # Check local cache first
        safe_key = key.replace('/', '_')
        cache_file = self.cache_dir / f"{safe_key}.json"
        
        if cache_file.exists():
            try:
                with open(cache_file, 'r', encoding='utf-8') as f:
                    data = json.load(f)
                    return self._parse_ofl_fixture(data, key)
            except Exception as e:
                print(f"[OFL] Cache read error: {e}")
        
        # Fetch from API - OFL uses /{manufacturer}/{fixture}.json format
        url = f"https://open-fixture-library.org/{key}.json"
        print(f"[OFL] Fetching: {url}")
        data = self._fetch_json(url)
        
        if data:
            # Cache locally
            try:
                with open(cache_file, 'w', encoding='utf-8') as f:
                    json.dump(data, f, indent=2)
            except:
                pass
            
            return self._parse_ofl_fixture(data, key)
        
        return None
    
    def _parse_ofl_fixture(self, data: dict, key: str) -> FixtureProfile:
        """Parse OFL fixture JSON into our FixtureProfile model."""
        manufacturer = data.get('manufacturerKey', key.split('/')[0]).replace('-', ' ').title()
        name = data.get('name', key.split('/')[-1].replace('-', ' ').title())
        categories = data.get('categories', ['Other'])
        
        print(f"[OFL Parse] Fixture: {manufacturer} {name}")
        print(f"[OFL Parse] Data keys: {list(data.keys())}")
        
        modes = []
        modes_data = data.get('modes', [])
        print(f"[OFL Parse] Found {len(modes_data)} modes")
        
        for mode_data in modes_data:
            mode_name = mode_data.get('name', 'Default')
            channels = []
            
            # OFL can have 'channels' as list of strings OR list of objects
            mode_channels = mode_data.get('channels', [])
            print(f"[OFL Parse] Mode '{mode_name}' has {len(mode_channels)} channel refs")
            
            available_channels = data.get('availableChannels', {})
            print(f"[OFL Parse] Available channels: {list(available_channels.keys())}")
            
            # Track duplicates for auto-numbering (gobo→gobo2, prism→prism2)
            type_counts: dict[str, int] = {}
            
            for ch_ref in mode_channels:
                # ch_ref can be a string (channel key) or a dict with 'insert' for template channels
                if isinstance(ch_ref, str):
                    ch_key = ch_ref
                elif isinstance(ch_ref, dict):
                    # Handle insert blocks (matrix/template channels)
                    ch_key = ch_ref.get('insert', ch_ref.get('name', 'Unknown'))
                    if ch_key == 'matrixChannels':
                        # Skip matrix channel inserts for now, complex to parse
                        continue
                else:
                    continue
                
                # Get channel definition
                ch_data = available_channels.get(ch_key, {})
                
                # OFL uses 'type' or can infer from 'capability'
                ch_type_raw = ch_data.get('type', 'Unknown')
                
                # Handle fine channels (they reference coarse channel)
                fine_channel_aliases = ch_data.get('fineChannelAliases', [])
                
                ch_type = self._map_channel_type(ch_type_raw, ch_key)
                
                # Auto-number duplicate gobo/prism channels
                type_counts[ch_type] = type_counts.get(ch_type, 0) + 1
                if ch_type == 'gobo' and type_counts[ch_type] == 2:
                    ch_type = 'gobo2'
                elif ch_type == 'prism' and type_counts[ch_type] == 2:
                    ch_type = 'prism2'
                
                # Parse OFL capabilities to extract gobo slots and effect values
                ch_capabilities = ch_data.get('capabilities', [])
                gobo_slots = []
                effect_values = []
                for cap in ch_capabilities:
                    cap_type = cap.get('type', '')
                    if cap_type in ('WheelSlot', 'WheelShake', 'WheelRotation'):
                        slot_number = cap.get('slotNumber', None)
                        if slot_number is not None and cap_type == 'WheelSlot':
                            dmx_start = cap.get('dmxRange', [0, 0])
                            val = dmx_start[0] if isinstance(dmx_start, list) else dmx_start
                            # Try to get slot name from wheel definition
                            slot_name = cap.get('comment', f'Slot {slot_number}')
                            gobo_slots.append({'name': slot_name, 'value': val})
                    elif cap_type in ('Effect', 'Prism', 'PrismRotation',
                                      'ShutterStrobe', 'Frost', 'Iris'):
                        dmx_start = cap.get('dmxRange', [0, 0])
                        val = dmx_start[0] if isinstance(dmx_start, list) else dmx_start
                        val_end = dmx_start[1] if isinstance(dmx_start, list) and len(dmx_start) > 1 else None
                        ev = {'name': cap.get('comment', cap_type), 'value': val}
                        if val_end is not None:
                            ev['value_end'] = val_end
                        effect_values.append(ev)
                
                channels.append(FixtureChannel(
                    name=ch_key,
                    type=ch_type,
                    default=ch_data.get('defaultValue', 0),
                    gobo_slots=gobo_slots,
                    effect_values=effect_values,
                ))
                
                # Add fine channels if present
                for fine_alias in fine_channel_aliases:
                    channels.append(FixtureChannel(
                        name=fine_alias,
                        type=ch_type + '_fine' if not ch_type.endswith('_fine') else ch_type,
                        default=0
                    ))
            
            print(f"[OFL Parse] Mode '{mode_name}' parsed {len(channels)} channels")
            if channels:
                modes.append(FixtureMode(name=mode_name, channels=channels))
        
        # If no modes defined, create a simple one
        if not modes:
            print(f"[OFL Parse] No modes found, creating default")
            modes.append(FixtureMode(name="Default", channels=[
                FixtureChannel(name="Dimmer", type="dimmer")
            ]))
        
        return FixtureProfile(
            manufacturer=manufacturer,
            name=name,
            category=categories[0] if categories else 'Other',
            modes=modes,
            ofl_key=key,
            is_custom=False
        )
    
    def _map_channel_type(self, ofl_type: str, channel_name: str) -> str:
        """Map OFL channel type to our internal type."""
        name_lower = ' ' + channel_name.lower() + ' '
        
        # Check generic channel names FIRST - these always map to 'generic' regardless of OFL type
        generic_keywords = ['control', 'reserved', 'unused', 'empty', 'spare', 'n/a', 'none', 'blank']
        for keyword in generic_keywords:
            if keyword in name_lower:
                print(f"[OFL] Channel '{channel_name}' matched generic keyword '{keyword}' -> generic")
                return 'generic'
        
        type_map = {
            'Intensity': 'dimmer',
            'ColorIntensity': self._guess_color_type(channel_name),
            'Pan': 'pan',
            'Tilt': 'tilt',
            'PanFine': 'pan_fine',
            'TiltFine': 'tilt_fine',
            'ColorWheel': 'color_wheel',
            'Gobo': 'gobo',
            'Prism': 'prism',
            'Focus': 'focus',
            'Zoom': 'zoom',
            'Iris': 'iris',
            'Frost': 'frost',
            'Strobe': 'strobe',
            'ShutterStrobe': 'strobe',
            'Speed': 'speed',
            'Effect': 'effect',
            'Maintenance': 'maintenance',
            'NoFunction': 'none',
        }
        
        # Then try the OFL type map
        if ofl_type in type_map:
            result = type_map[ofl_type]
            print(f"[OFL] Channel '{channel_name}' OFL type '{ofl_type}' -> {result}")
            return result
        
        # Fallback: guess from channel name
        result = self._guess_type_from_name(channel_name)
        print(f"[OFL] Channel '{channel_name}' guessed from name -> {result}")
        return result
    
    def _guess_type_from_name(self, channel_name: str) -> str:
        """Guess channel type from name using keywords."""
        name_lower = ' ' + channel_name.lower() + ' '
        
        # Check explicit generic keywords first (control, reserved, etc. -> Other)
        generic_keywords = ['control', 'reserved', 'unused', 'empty', 'spare', 'n/a', 'none', 'blank']
        for keyword in generic_keywords:
            if keyword in name_lower:
                return 'generic'
        
        # Check for fine channels
        if 'fine' in name_lower:
            if 'pan' in name_lower:
                return 'pan_fine'
            if 'tilt' in name_lower:
                return 'tilt_fine'
        
        # Keywords mapping (subset of CreateFixtureDialog.CHANNEL_TYPE_KEYWORDS)
        keyword_map = {
            'dimmer': ['dimmer', 'intensity', 'master', 'brightness'],
            'red': ['red', ' r '],
            'green': ['green', ' g '],
            'blue': ['blue', ' b '],
            'white': ['white', ' w ', 'cw ', ' ww'],
            'amber': ['amber'],
            'uv': [' uv ', 'ultraviolet'],
            'lime': ['lime'],
            'cyan': ['cyan'],
            'magenta': ['magenta'],
            'yellow': ['yellow'],
            'pan': [' pan ', 'pan '],
            'tilt': [' tilt ', 'tilt '],
            'gobo': ['gobo'],
            'color_wheel': ['color wheel', 'colour wheel', 'color 1', 'colour 1'],
            'prism': ['prism'],
            'focus': ['focus'],
            'zoom': ['zoom'],
            'iris': ['iris'],
            'frost': ['frost'],
            'strobe': ['strobe', 'shutter'],
            'speed': ['speed'],
            'effect': ['effect', 'macro', 'fx'],
            'fog': ['fog', 'haze', 'smoke'],
            'maintenance': ['reset', 'lamp', 'maintenance'],
        }
        
        # Priority types checked first (e.g., "pan tilt speed" -> speed)
        priority_types = ['speed', 'gobo', 'color_wheel', 'prism', 'frost', 'focus', 'zoom', 'strobe', 'effect', 'iris', 'fog', 'maintenance']
        
        # Check priority keywords first
        for type_id in priority_types:
            if type_id in keyword_map:
                for keyword in keyword_map[type_id]:
                    if keyword in name_lower:
                        return type_id
        
        # Then check remaining keywords
        for type_id, keywords in keyword_map.items():
            if type_id in priority_types:
                continue  # Already checked
            for keyword in keywords:
                if keyword in name_lower:
                    return type_id
        
        return 'generic'
    
    def _guess_color_type(self, channel_name: str) -> str:
        """Guess color type from channel name."""
        name_lower = channel_name.lower()
        if 'red' in name_lower:
            return 'red'
        elif 'green' in name_lower:
            return 'green'
        elif 'blue' in name_lower:
            return 'blue'
        elif 'white' in name_lower:
            return 'white'
        elif 'amber' in name_lower:
            return 'amber'
        elif 'uv' in name_lower:
            return 'uv'
        elif 'lime' in name_lower:
            return 'lime'
        elif 'cyan' in name_lower:
            return 'cyan'
        elif 'magenta' in name_lower:
            return 'magenta'
        elif 'yellow' in name_lower:
            return 'yellow'
        return 'color'
    
    def clear_cache(self):
        """Clear all cached fixture data."""
        import shutil
        if self.cache_dir.exists():
            shutil.rmtree(self.cache_dir)
            self.cache_dir.mkdir(parents=True, exist_ok=True)
        self._manufacturers_cache = None
        self._search_index = None


# Global client instance
_client: OFLClient | None = None

def get_ofl_client() -> OFLClient:
    """Get the global OFL client instance."""
    global _client
    if _client is None:
        _client = OFLClient()
    return _client
