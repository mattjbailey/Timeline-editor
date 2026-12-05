"""Original spatial pixel looks, shared by live and layered playback."""

import math


PIXEL_SHOW_EFFECTS = {
    'pixel_show_shimmer': ('Silk Shimmer', '#72e6ff', 24, ['#12648c', '#72e6ff', '#ffffff']),
    'pixel_show_velvet': ('Velvet Waves', '#ff62ac', 18, ['#41105d', '#ff62ac', '#ffcfed']),
    'pixel_show_glitter': ('Prism Glitter', '#a0ffcf', 42, ['#00aaff', '#a0ffcf', '#ffffff']),
    'pixel_show_sparkler': ('Golden Sparkler', '#ffd66b', 36, ['#ff6100', '#ffd66b', '#ffffff']),
    'pixel_show_comet_lr': ('Comet Left to Right', '#00ddff', 30, ['#003b80', '#00ddff', '#ffffff']),
    'pixel_show_comet_rl': ('Comet Right to Left', '#ff407a', 30, ['#760030', '#ff407a', '#ffffff']),
    'pixel_show_twin_comets': ('Twin Comets', '#76ff80', 30, ['#00aaff', '#76ff80', '#ffffff']),
    'pixel_show_meteor': ('Meteor Trails', '#ff9448', 36, ['#b81500', '#ff9448', '#fff2b0']),
    'pixel_show_scanner': ('Pendulum Scanner', '#c8f8ff', 24, ['#005aaa', '#c8f8ff']),
    'pixel_show_diagonal': ('Diagonal Ribbons', '#ff70dd', 28, ['#e00060', '#ff70dd', '#00ddee']),
    'pixel_show_waterfall': ('Pixel Waterfall', '#4da6ff', 30, ['#001b60', '#4da6ff', '#b9faff']),
    'pixel_show_conveyor': ('Candy Conveyor', '#ff5050', 24, ['#ff163d', '#ffffff', '#00a8b8']),
    'pixel_show_center_burst': ('Center Out Burst', '#ffd54a', 30, ['#ff4a00', '#ffd54a', '#ffffff']),
    'pixel_show_edges_in': ('Edges In Collapse', '#a4dfff', 30, ['#1050dd', '#a4dfff', '#ffffff']),
    'pixel_show_ripple': ('Liquid Ripples', '#52ffca', 24, ['#004d74', '#52ffca', '#ffffff']),
    'pixel_show_shockwave': ('Double Shockwave', '#ff9cdd', 24, ['#d01050', '#ff9cdd', '#ffffff']),
    'pixel_show_starburst': ('Starburst Rays', '#fff070', 24, ['#ff4800', '#fff070', '#ffffff']),
    'pixel_show_pinwheel': ('Prism Pinwheel', '#72cfff', 18, ['#ff2866', '#ffdc50', '#00d8bc', '#72cfff']),
    'pixel_show_strobe_zipper': ('Strobe Zipper', '#ffffff', 60, ['#ffffff']),
    'pixel_show_strobe_checker': ('Strobe Checker', '#ffffff', 60, ['#ffffff']),
    'pixel_show_strobe_center': ('Strobe Center Fan', '#ffffff', 48, ['#ffffff']),
    'pixel_show_strobe_triplet': ('Strobe Triple Hit', '#ffffff', 48, ['#ffffff']),
    'pixel_show_strobe_random': ('Strobe Scatter', '#ffffff', 60, ['#ffffff']),
    'pixel_show_strobe_wipe': ('Strobe Rolling Wipe', '#ffffff', 48, ['#ffffff']),
}


def sample_pixel_show(effect_type: str, x: float, y: float, index: int,
                      phase: float) -> tuple[float, float]:
    phase %= 1.0
    pattern = effect_type.removeprefix('pixel_show_')
    radial = math.hypot(x - 0.5, y - 0.5) / math.sqrt(0.5)
    angle = math.atan2(y - 0.5, x - 0.5)
    seed = (math.sin(index * 127.1 + 311.7) * 43758.5453) % 1.0
    pulse = lambda value: max(0.0, math.cos(math.tau * value))
    band = lambda distance, width: max(0.0, 1.0 - abs(distance) / width)
    if pattern == 'shimmer':
        brightness = 0.12 + 0.88 * pulse(x - phase) ** 2 * (0.55 + 0.45 * pulse(seed + phase * 6))
    elif pattern == 'velvet':
        brightness = 0.08 + 0.92 * (0.5 + 0.5 * math.sin(math.tau * (x * 2 + y - phase))) ** 2
    elif pattern == 'glitter':
        brightness = 0.06 + 0.94 * pulse(seed + phase * 4) ** 24
    elif pattern == 'sparkler':
        brightness = pulse(seed - phase * 3) ** 12 * (0.25 + 0.75 * band(x - phase, 0.35))
    elif pattern in ('comet_lr', 'comet_rl'):
        position = x if pattern == 'comet_lr' else 1.0 - x
        lag = (phase * 1.4 - 0.2) - position
        brightness = math.exp(-lag * 12) if 0 <= lag < 0.4 else band(lag, 0.035)
    elif pattern == 'twin_comets':
        brightness = max(band(x - phase, 0.1), band(x - (1 - phase), 0.1))
    elif pattern == 'meteor':
        lag = (phase * 2 + y * 0.4 - x) % 1.0
        brightness = math.exp(-lag * 14)
    elif pattern == 'scanner':
        brightness = band(x - (0.5 - 0.5 * math.cos(math.tau * phase)), 0.12)
    elif pattern == 'diagonal':
        brightness = pulse((x + y) * 1.5 - phase * 2) ** 4
    elif pattern == 'waterfall':
        brightness = pulse(y * 2 - phase * 2 + seed * 0.25) ** 5
    elif pattern == 'conveyor':
        brightness = 0.15 + 0.85 * pulse(x * 4 - phase * 2) ** 2
    elif pattern == 'center_burst':
        brightness = band(abs(x - 0.5) * 2 - phase * 1.2, 0.16) * (1 - phase * 0.5)
    elif pattern == 'edges_in':
        brightness = band(abs(x - 0.5) * 2 - (1 - phase), 0.14)
    elif pattern == 'ripple':
        brightness = pulse(radial * 3 - phase * 2) ** 6 * (1 - radial * 0.45)
    elif pattern == 'shockwave':
        brightness = max(band(radial - phase * 1.5, 0.12),
                         band(radial - (phase * 1.5 - 0.3), 0.1) * 0.55)
    elif pattern == 'starburst':
        brightness = band(radial - phase * 1.5, 0.22) * pulse(angle / math.tau * 6 + phase) ** 2
    elif pattern == 'pinwheel':
        brightness = 0.08 + 0.92 * pulse(angle / math.tau * 4 - phase * 2 + radial) ** 4
    elif pattern == 'strobe_zipper':
        brightness = float((phase * 4 + x * 8) % 1 < 0.16)
    elif pattern == 'strobe_checker':
        cell = int(x * 8) + int(y * 4)
        brightness = float(cell % 2 == int(phase * 2) % 2 and (phase * 2) % 1 < 0.2)
    elif pattern == 'strobe_center':
        brightness = float(abs(abs(x - 0.5) * 2 - phase) < 0.16 and (phase * 4) % 1 < 0.25)
    elif pattern == 'strobe_triplet':
        brightness = float(any(start <= phase < start + 0.07 for start in (0.0, 0.18, 0.36)))
    elif pattern == 'strobe_random':
        brightness = float((phase * 4 + seed) % 1 < 0.14)
    elif pattern == 'strobe_wipe':
        brightness = float(x <= phase and (phase * 3 - y) % 1 < 0.2)
    else:
        raise ValueError(f'Unknown pixel show effect: {effect_type}')
    return max(0.0, min(1.0, brightness)), (x * 0.5 + radial * 0.25 + phase) % 1.0