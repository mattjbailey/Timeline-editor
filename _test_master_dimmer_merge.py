"""Smoke test: HTP merge applies group master dimmer and fixture-type cap."""
import sys, os, types
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

# Stub out heavy modules effect_engine doesn't strictly need for the merge path
import importlib

from lighting_designer.effect_engine import EffectEngine

# Build minimal fakes
class FakeChannel:
    def __init__(self, type_): self.type = type_

class FakeMode:
    def __init__(self, channels): self.channels = channels

class FakeProfile:
    def __init__(self, name, channels):
        self.name = name
        self._mode = FakeMode(channels)
    def get_mode(self, _): return self._mode

class FakeFixture:
    def __init__(self, id_, universe, address, profile):
        self.id = id_
        self.universe = universe
        self.address = address
        self.profile = profile
        self.mode_name = "default"
        self.mode = profile._mode
        self.label = id_

class FakeGroup:
    def __init__(self, id_, fixture_ids):
        self.id = id_
        self.fixture_ids = fixture_ids

class FakeProject:
    def __init__(self, fixtures, groups):
        self.fixtures = fixtures
        self.groups = groups
    def get_fixture_by_id(self, fid):
        for f in self.fixtures:
            if f.id == fid: return f
        return None

class FakeUniverse:
    def __init__(self): self.channels = {}
    def set_channel(self, ch, val): self.channels[ch] = val

class FakeArtNet:
    def __init__(self): self._uni = {1: FakeUniverse()}
    def get_universe(self, n): return self._uni.get(n)

prof = FakeProfile("Spot", [FakeChannel("dimmer"), FakeChannel("red"), FakeChannel("green"), FakeChannel("blue")])
fx1 = FakeFixture("F1", 1, 1, prof)
fx2 = FakeFixture("F2", 1, 5, prof)
grp = FakeGroup("G1", ["F1", "F2"])
project = FakeProject([fx1, fx2], [grp])

# Construct engine without calling __init__ (it expects an artnet/project)
eng = EffectEngine.__new__(EffectEngine)
# Minimum state used by _merge_and_output and helpers
eng.project = project
eng.artnet = FakeArtNet()
eng._active_effects = {}
eng._override_dmx_values = {}
eng._override_fixtures = {}
eng._group_intensities = {}
eng._fixture_group_cache = {}
eng._fixture_type_caps = {}
eng._channel_fixture_cache = {}
eng._check_overlay_channel = lambda u, c: False
eng._reassert_override_dmx = lambda: None

# Fake an active HTP effect that wrote dimmer=200 to F1+F2
class FakeEffectParams:
    layer_type = ""
class FakeActive:
    def __init__(self):
        self.preset_id = "p"
        self.dmx_buffer = {
            (1, 1): (200, "dimmer"),   # F1 dimmer
            (1, 5): (200, "dimmer"),   # F2 dimmer
            (1, 2): (255, "red"),      # F1 red
        }
        self.fader_level = 1.0
        self.fade_in_progress = 1.0
        self.fade_in_duration = 0.0
        self.fade_out_duration = 0.0
        self.effect_duration = 0.0
        self.start_time = 0.0
        self.effect = FakeEffectParams()
eng._active_effects = {"p": FakeActive()}

# Case 1: no faders set → output unchanged
eng._merge_and_output()
u = eng.artnet.get_universe(1)
assert u.channels[1] == 200, f"baseline F1 dim expected 200, got {u.channels[1]}"
assert u.channels[5] == 200, f"baseline F2 dim expected 200, got {u.channels[5]}"
assert u.channels[2] == 255, f"baseline F1 red expected 255, got {u.channels[2]}"
print("Case 1 OK: no caps → values unchanged")

# Case 2: group master at 50% → all fixtures in G1 scaled
eng.set_group_intensity("G1", 0.5)
u.channels.clear()
eng._merge_and_output()
assert u.channels[1] == 100, f"group 50% F1 dim expected 100, got {u.channels[1]}"
assert u.channels[5] == 100, f"group 50% F2 dim expected 100, got {u.channels[5]}"
assert u.channels[2] == 127, f"group 50% F1 red expected 127, got {u.channels[2]}"
print("Case 2 OK: group master 50% scales dimmer+RGB")

# Case 3: fixture-type cap at 25% on top (combined 0.5 * 0.25 = 0.125)
eng.set_fixture_type_cap("Spot", 0.25)
u.channels.clear()
eng._merge_and_output()
assert u.channels[1] == 25, f"combined caps F1 dim expected 25, got {u.channels[1]}"
print("Case 3 OK: fixture-type cap stacks with group master")

# Case 4: release group → only type cap applies
eng.set_group_intensity("G1", None)
u.channels.clear()
eng._merge_and_output()
assert u.channels[1] == 50, f"type-cap-only F1 dim expected 50, got {u.channels[1]}"
print("Case 4 OK: releasing group leaves only fixture-type cap")

print("\nPASS: HTP merge now honors group master dimmers + fixture-type caps")
