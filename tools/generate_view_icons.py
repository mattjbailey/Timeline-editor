#!/usr/bin/env python3
"""Generate 50 light/stage-themed view icons (64x64 PNG) for the Views feature."""

import math
import os
from PIL import Image, ImageDraw

OUT_DIR = os.path.join(os.path.dirname(__file__), '..', 'assets', 'view_icons')
SIZE = 64
PAD = 4


def _new(bg='#1e1e2e'):
    img = Image.new('RGBA', (SIZE, SIZE), bg)
    return img, ImageDraw.Draw(img)


def _save(img, name):
    os.makedirs(OUT_DIR, exist_ok=True)
    img.save(os.path.join(OUT_DIR, f'{name}.png'))


# Helper: draw a simple spotlight cone
def _spotlight(draw, cx, cy, color, angle=30, length=28):
    rad = math.radians(angle)
    x1 = cx - math.tan(rad) * length
    x2 = cx + math.tan(rad) * length
    draw.polygon([(cx, cy), (x1, cy + length), (x2, cy + length)], fill=color)
    draw.ellipse([cx - 4, cy - 4, cx + 4, cy + 4], fill='#ffffff')


def _stage_floor(draw, y=48, color='#2a2a3e'):
    draw.rectangle([0, y, SIZE, SIZE], fill=color)


def _draw_star(draw, cx, cy, r, color, points=5):
    coords = []
    for i in range(points * 2):
        a = math.pi / 2 + i * math.pi / points
        rad = r if i % 2 == 0 else r * 0.4
        coords.append((cx + rad * math.cos(a), cy - rad * math.sin(a)))
    draw.polygon(coords, fill=color)


# ---- Icon generators ----

def icon_01_single_spot():
    img, d = _new()
    _stage_floor(d)
    _spotlight(d, 32, 6, '#ffdd4488')
    _save(img, 'single_spot')

def icon_02_dual_spot():
    img, d = _new()
    _stage_floor(d)
    _spotlight(d, 18, 4, '#ff884488')
    _spotlight(d, 46, 4, '#4488ff88')
    _save(img, 'dual_spot')

def icon_03_triple_spot():
    img, d = _new()
    _stage_floor(d)
    _spotlight(d, 12, 4, '#ff444488')
    _spotlight(d, 32, 4, '#44ff4488')
    _spotlight(d, 52, 4, '#4444ff88')
    _save(img, 'triple_spot')

def icon_04_wash():
    img, d = _new()
    _stage_floor(d)
    d.rectangle([4, 8, 60, 46], fill='#5544aa44')
    d.rectangle([8, 12, 56, 42], fill='#7766cc44')
    _save(img, 'wash')

def icon_05_flood():
    img, d = _new()
    _stage_floor(d)
    d.rectangle([2, 6, 62, 48], fill='#ffcc6644')
    _save(img, 'flood')

def icon_06_par_can():
    img, d = _new()
    d.ellipse([16, 8, 48, 40], fill='#333344')
    d.ellipse([20, 12, 44, 36], fill='#ffaa33')
    d.rectangle([24, 38, 40, 58], fill='#444455')
    _save(img, 'par_can')

def icon_07_moving_head():
    img, d = _new()
    d.rectangle([22, 40, 42, 58], fill='#333344')
    d.ellipse([18, 8, 46, 42], fill='#444466')
    d.ellipse([24, 14, 40, 36], fill='#4488ff')
    # beam
    d.polygon([(32, 10), (20, -2), (44, -2)], fill='#4488ff44')
    _save(img, 'moving_head')

def icon_08_strobe():
    img, d = _new()
    for i in range(4):
        y = 10 + i * 12
        d.rectangle([8, y, 56, y + 6], fill='#ffffff' if i % 2 == 0 else '#888888')
    _save(img, 'strobe')

def icon_09_laser():
    img, d = _new()
    _stage_floor(d)
    colors = ['#ff0000', '#00ff00', '#0000ff', '#ff00ff']
    for i, c in enumerate(colors):
        x_end = 8 + i * 16
        d.line([(32, 8), (x_end, 54)], fill=c, width=2)
    _save(img, 'laser')

def icon_10_gobo():
    img, d = _new()
    d.ellipse([8, 8, 56, 56], fill='#333344')
    d.ellipse([14, 14, 50, 50], fill='#ffaa33')
    # gobo pattern: star cutout
    _draw_star(d, 32, 32, 14, '#1e1e2e', 6)
    _save(img, 'gobo')

def icon_11_rainbow():
    img, d = _new()
    colors = ['#ff0000', '#ff8800', '#ffff00', '#00ff00', '#0088ff', '#8800ff']
    for i, c in enumerate(colors):
        y = 4 + i * 9
        d.rectangle([4, y, 60, y + 10], fill=c + '88')
    _save(img, 'rainbow')

def icon_12_color_wheel():
    img, d = _new()
    segments = ['#ff0000', '#ffaa00', '#ffff00', '#00ff00', '#0088ff', '#8800ff', '#ff00ff', '#ff4488']
    cx, cy, r = 32, 32, 24
    for i, c in enumerate(segments):
        a1 = i * 360 / len(segments)
        a2 = (i + 1) * 360 / len(segments)
        d.pieslice([cx - r, cy - r, cx + r, cy + r], a1, a2, fill=c)
    d.ellipse([cx - 6, cy - 6, cx + 6, cy + 6], fill='#1e1e2e')
    _save(img, 'color_wheel')

def icon_13_dimmer():
    img, d = _new()
    for i in range(8):
        v = int(30 + (225 * i / 7))
        x = 4 + i * 7
        d.rectangle([x, 12, x + 5, 52], fill=f'#{v:02x}{v:02x}{v:02x}')
    _save(img, 'dimmer')

def icon_14_blackout():
    img, d = _new('#0a0a0a')
    d.rectangle([8, 8, 56, 56], outline='#333333', width=2)
    d.line([(8, 8), (56, 56)], fill='#ff3333', width=2)
    d.line([(56, 8), (8, 56)], fill='#ff3333', width=2)
    _save(img, 'blackout')

def icon_15_sunrise():
    img, d = _new()
    _stage_floor(d, 40, '#2a2a1e')
    d.pieslice([-10, 20, 74, 60], 180, 360, fill='#ff882244')
    d.pieslice([4, 26, 60, 56], 180, 360, fill='#ffcc4466')
    d.ellipse([20, 30, 44, 48], fill='#ffdd44')
    _save(img, 'sunrise')

def icon_16_sunset():
    img, d = _new('#1e1020')
    _stage_floor(d, 42, '#1a1020')
    d.pieslice([-10, 22, 74, 62], 180, 360, fill='#cc440044')
    d.ellipse([20, 32, 44, 50], fill='#ff4400')
    _save(img, 'sunset')

def icon_17_moonlight():
    img, d = _new('#0a0a1e')
    d.ellipse([36, 4, 58, 26], fill='#ddddff')
    d.ellipse([40, 2, 60, 22], fill='#0a0a1e')  # crescent
    _stage_floor(d, 48, '#0a0a18')
    _save(img, 'moonlight')

def icon_18_fire():
    img, d = _new('#1e0a0a')
    _stage_floor(d, 48, '#2a1a0a')
    for i, (cx, h, c) in enumerate([(24, 30, '#ff4400'), (32, 36, '#ff8800'), (40, 28, '#ffaa00')]):
        d.ellipse([cx - 6, 50 - h, cx + 6, 52], fill=c)
    _save(img, 'fire')

def icon_19_ice():
    img, d = _new('#0a1a2e')
    _stage_floor(d, 48, '#0a1a28')
    pts = [(32, 8), (18, 24), (24, 24), (14, 40), (22, 40), (12, 56), (52, 56), (42, 40), (50, 40), (40, 24), (46, 24)]
    d.polygon(pts, fill='#88ccff44')
    _save(img, 'ice')

def icon_20_fog():
    img, d = _new('#1e1e2e')
    for i in range(5):
        y = 8 + i * 10
        alpha = '44' if i % 2 else '66'
        d.rounded_rectangle([4, y, 60, y + 8], radius=4, fill=f'#aaaaaa{alpha}')
    _save(img, 'fog')

def icon_21_grid():
    img, d = _new()
    for i in range(5):
        x = 4 + i * 14
        for j in range(5):
            y = 4 + j * 12
            d.ellipse([x, y, x + 8, y + 8], fill='#ffaa33')
    _save(img, 'grid')

def icon_22_circle():
    img, d = _new()
    d.ellipse([6, 6, 58, 58], outline='#4488ff', width=3)
    d.ellipse([18, 18, 46, 46], outline='#44ff88', width=2)
    d.ellipse([28, 28, 36, 36], fill='#ffffff')
    _save(img, 'circle')

def icon_23_star():
    img, d = _new()
    _draw_star(d, 32, 32, 26, '#ffdd44')
    _save(img, 'star')

def icon_24_diamond():
    img, d = _new()
    d.polygon([(32, 4), (58, 32), (32, 60), (6, 32)], fill='#44aaff')
    d.polygon([(32, 12), (50, 32), (32, 52), (14, 32)], fill='#1e1e2e')
    _save(img, 'diamond')

def icon_25_arrow_up():
    img, d = _new()
    d.polygon([(32, 6), (54, 36), (42, 36), (42, 58), (22, 58), (22, 36), (10, 36)], fill='#44ff88')
    _save(img, 'arrow_up')

def icon_26_arrow_right():
    img, d = _new()
    d.polygon([(58, 32), (28, 10), (28, 22), (6, 22), (6, 42), (28, 42), (28, 54)], fill='#ff8844')
    _save(img, 'arrow_right')

def icon_27_wave():
    img, d = _new()
    for y_off in range(3):
        y_base = 14 + y_off * 16
        pts = []
        for x in range(64):
            y = y_base + int(6 * math.sin(x * math.pi / 16 + y_off))
            pts.append((x, y))
        for i in range(len(pts) - 1):
            d.line([pts[i], pts[i + 1]], fill='#4488ff', width=2)
    _save(img, 'wave')

def icon_28_pulse():
    img, d = _new()
    pts = [(0, 32), (12, 32), (18, 8), (24, 56), (30, 20), (36, 44), (42, 32), (64, 32)]
    for i in range(len(pts) - 1):
        d.line([pts[i], pts[i + 1]], fill='#44ff44', width=2)
    _save(img, 'pulse')

def icon_29_bars():
    img, d = _new()
    colors = ['#ff4444', '#44ff44', '#4444ff', '#ffff44', '#ff44ff']
    for i, c in enumerate(colors):
        h = 20 + (i * 7) % 35
        x = 4 + i * 12
        d.rectangle([x, 58 - h, x + 8, 58], fill=c)
    _save(img, 'bars')

def icon_30_spectrum():
    img, d = _new()
    for x in range(64):
        hue = x / 64.0
        r = int(255 * max(0, min(1, abs(hue * 6 - 3) - 1)))
        g = int(255 * max(0, min(1, 2 - abs(hue * 6 - 2))))
        b = int(255 * max(0, min(1, 2 - abs(hue * 6 - 4))))
        h = 12 + int(20 * math.sin(x * math.pi / 16))
        d.line([(x, 56 - h), (x, 56)], fill=f'#{r:02x}{g:02x}{b:02x}')
    _save(img, 'spectrum')

def icon_31_truss():
    img, d = _new()
    d.rectangle([4, 8, 60, 14], fill='#666666')
    d.rectangle([4, 12, 6, 58], fill='#555555')
    d.rectangle([58, 12, 60, 58], fill='#555555')
    for i in range(4):
        x = 10 + i * 14
        d.ellipse([x, 16, x + 8, 24], fill='#ffaa33')
        d.line([(x + 4, 24), (x + 4, 38)], fill='#ffaa3388', width=4)
    _save(img, 'truss')

def icon_32_stage():
    img, d = _new()
    d.polygon([(4, 40), (16, 20), (48, 20), (60, 40)], fill='#3a2a1a')
    d.rectangle([4, 40, 60, 58], fill='#2a1a0a')
    d.rectangle([18, 22, 46, 38], fill='#1a1a2e')
    _save(img, 'stage')

def icon_33_dj_booth():
    img, d = _new()
    d.rectangle([8, 28, 56, 54], fill='#333344')
    d.rectangle([10, 30, 54, 52], fill='#222233')
    d.ellipse([14, 34, 30, 50], outline='#888888', width=2)
    d.ellipse([34, 34, 50, 50], outline='#888888', width=2)
    d.ellipse([20, 40, 24, 44], fill='#ff4444')
    d.ellipse([40, 40, 44, 44], fill='#ff4444')
    _save(img, 'dj_booth')

def icon_34_theater():
    img, d = _new()
    # Curtains
    d.rectangle([2, 2, 16, 58], fill='#882222')
    d.rectangle([48, 2, 62, 58], fill='#882222')
    d.rectangle([2, 2, 62, 10], fill='#882222')
    # Stage
    d.rectangle([16, 42, 48, 58], fill='#3a2a1a')
    _spotlight(d, 32, 12, '#ffdd4466')
    _save(img, 'theater')

def icon_35_concert():
    img, d = _new()
    _stage_floor(d, 44, '#1a1a1a')
    colors = ['#ff0000', '#00ff00', '#0000ff', '#ffff00']
    for i, c in enumerate(colors):
        x = 8 + i * 14
        d.line([(x, 2), (x + 6, 42)], fill=c, width=2)
        d.line([(x + 12, 2), (x + 6, 42)], fill=c, width=2)
    _save(img, 'concert')

def icon_36_club():
    img, d = _new('#0a0a1e')
    for i in range(8):
        angle = i * math.pi / 4
        x2 = 32 + int(28 * math.cos(angle))
        y2 = 32 + int(28 * math.sin(angle))
        c = ['#ff0088', '#0088ff', '#ff0088', '#0088ff'][i % 4]
        d.line([(32, 32), (x2, y2)], fill=c, width=2)
    d.ellipse([24, 24, 40, 40], fill='#ffffff44')
    _save(img, 'club')

def icon_37_mirror_ball():
    img, d = _new('#0a0a1e')
    d.ellipse([14, 10, 50, 46], fill='#888899')
    for i in range(6):
        for j in range(4):
            x = 18 + i * 5
            y = 14 + j * 8
            d.rectangle([x, y, x + 3, y + 4], fill='#ccccdd')
    d.line([(32, 2), (32, 10)], fill='#666666', width=2)
    _save(img, 'mirror_ball')

def icon_38_pixel_bar():
    img, d = _new()
    d.rectangle([4, 24, 60, 40], fill='#222233')
    colors = ['#ff0000', '#00ff00', '#0000ff', '#ff00ff', '#ffff00', '#00ffff', '#ff8800', '#88ff00']
    for i, c in enumerate(colors):
        x = 6 + i * 7
        d.rectangle([x, 26, x + 5, 38], fill=c)
    _save(img, 'pixel_bar')

def icon_39_led_strip():
    img, d = _new()
    for i in range(16):
        x = 2 + i * 4
        hue = i / 16.0
        r = int(255 * max(0, min(1, abs(hue * 6 - 3) - 1)))
        g = int(255 * max(0, min(1, 2 - abs(hue * 6 - 2))))
        b = int(255 * max(0, min(1, 2 - abs(hue * 6 - 4))))
        d.ellipse([x, 28, x + 3, 35], fill=f'#{r:02x}{g:02x}{b:02x}')
    _save(img, 'led_strip')

def icon_40_followspot():
    img, d = _new()
    _stage_floor(d, 48, '#1a1a1a')
    d.ellipse([16, 24, 48, 48], outline='#ffdd44', width=2)
    d.ellipse([22, 30, 42, 44], fill='#ffdd4444')
    d.line([(32, 2), (32, 24)], fill='#ffdd44', width=2)
    _save(img, 'followspot')

def icon_41_ambient():
    img, d = _new('#1a1a2e')
    # Soft gradient circles
    for r in range(28, 4, -4):
        v = int(40 + (28 - r) * 3)
        d.ellipse([32 - r, 32 - r, 32 + r, 32 + r], fill=f'#{v:02x}{v + 20:02x}{v + 40:02x}')
    _save(img, 'ambient')

def icon_42_uv():
    img, d = _new('#0a0a1e')
    d.rectangle([8, 20, 56, 44], fill='#220044')
    d.rectangle([10, 22, 54, 42], fill='#4400aa')
    for i in range(6):
        x = 14 + i * 7
        d.line([(x, 22), (x, 42)], fill='#8800ff', width=2)
    _save(img, 'uv')

def icon_43_candle():
    img, d = _new('#1e1a0a')
    d.rectangle([28, 34, 36, 56], fill='#ddddaa')
    d.ellipse([26, 14, 38, 36], fill='#ff8800')
    d.ellipse([28, 10, 36, 28], fill='#ffcc00')
    d.ellipse([30, 8, 34, 20], fill='#ffffff')
    _save(img, 'candle')

def icon_44_lightning():
    img, d = _new('#0a0a1e')
    d.polygon([(28, 4), (18, 28), (28, 28), (20, 60), (44, 24), (34, 24), (40, 4)], fill='#ffdd44')
    _save(img, 'lightning')

def icon_45_eye():
    img, d = _new()
    d.ellipse([4, 16, 60, 48], fill='#ffffff')
    d.ellipse([20, 20, 44, 44], fill='#4488ff')
    d.ellipse([28, 26, 36, 38], fill='#111111')
    d.ellipse([30, 28, 34, 32], fill='#ffffff44')
    # Eyelids
    d.pieslice([4, 6, 60, 48], 180, 360, fill='#1e1e2e')
    d.pieslice([4, 16, 60, 58], 0, 180, fill='#1e1e2e')
    _save(img, 'eye')

def icon_46_camera():
    img, d = _new()
    d.rectangle([8, 18, 56, 50], fill='#444455', outline='#666677', width=1)
    d.ellipse([22, 22, 42, 46], fill='#222233')
    d.ellipse([26, 26, 38, 42], fill='#4488ff')
    d.rectangle([36, 12, 48, 18], fill='#444455')
    _save(img, 'camera')

def icon_47_music_note():
    img, d = _new()
    d.ellipse([12, 38, 28, 52], fill='#ffaa33')
    d.rectangle([26, 10, 30, 44], fill='#ffaa33')
    d.ellipse([34, 34, 50, 48], fill='#ffaa33')
    d.rectangle([48, 6, 52, 40], fill='#ffaa33')
    d.rectangle([28, 6, 52, 12], fill='#ffaa33')
    _save(img, 'music_note')

def icon_48_clock():
    img, d = _new()
    d.ellipse([6, 6, 58, 58], outline='#888888', width=2)
    d.line([(32, 32), (32, 14)], fill='#ffffff', width=2)
    d.line([(32, 32), (46, 38)], fill='#ff4444', width=2)
    d.ellipse([30, 30, 34, 34], fill='#ffffff')
    _save(img, 'clock')

def icon_49_house():
    img, d = _new()
    d.polygon([(32, 6), (6, 30), (58, 30)], fill='#884422')
    d.rectangle([12, 30, 52, 56], fill='#664422')
    d.rectangle([26, 38, 38, 56], fill='#ffcc44')  # door/light
    _save(img, 'house')

def icon_50_default():
    img, d = _new()
    d.rounded_rectangle([6, 6, 58, 58], radius=8, outline='#4488ff', width=2)
    d.rounded_rectangle([10, 10, 30, 30], radius=2, fill='#335588')
    d.rounded_rectangle([34, 10, 54, 30], radius=2, fill='#335588')
    d.rounded_rectangle([10, 34, 30, 54], radius=2, fill='#335588')
    d.rounded_rectangle([34, 34, 54, 54], radius=2, fill='#335588')
    _save(img, 'default_view')

def icon_51_spotlight_array():
    img, d = _new()
    _stage_floor(d)
    for cx in (12, 22, 32, 42, 52):
        _spotlight(d, cx, 2, '#ffcc4466', angle=18, length=22)
    _save(img, 'spotlight_array')

def icon_52_chandelier():
    img, d = _new('#12121e')
    d.rectangle([30, 2, 34, 14], fill='#998866')  # chain
    d.ellipse([14, 14, 50, 36], outline='#ccaa66', width=2)  # ring
    for cx in (18, 26, 38, 46):
        d.rectangle([cx - 1, 28, cx + 1, 36], fill='#ccaa66')  # arms
        d.ellipse([cx - 3, 36, cx + 3, 46], fill='#ffdd88')  # bulbs
        d.ellipse([cx - 2, 38, cx + 2, 44], fill='#ffffcc')  # glow
    _save(img, 'chandelier')

def icon_53_fireworks():
    img, d = _new('#0a0a1e')
    # Burst 1 (center)
    for angle in range(0, 360, 30):
        rad = math.radians(angle)
        x2 = 30 + int(18 * math.cos(rad))
        y2 = 22 + int(18 * math.sin(rad))
        d.line([(30, 22), (x2, y2)], fill='#ff4488', width=1)
    d.ellipse([28, 20, 32, 24], fill='#ffffff')
    # Burst 2 (right)
    for angle in range(0, 360, 45):
        rad = math.radians(angle)
        x2 = 48 + int(10 * math.cos(rad))
        y2 = 36 + int(10 * math.sin(rad))
        d.line([(48, 36), (x2, y2)], fill='#44ddff', width=1)
    d.ellipse([46, 34, 50, 38], fill='#ffffff')
    _save(img, 'fireworks')

def icon_54_neon():
    img, d = _new('#0a0a12')
    # Neon sign outline
    d.rounded_rectangle([8, 14, 56, 50], radius=10, outline='#ff00ff', width=3)
    d.rounded_rectangle([14, 20, 50, 44], radius=6, outline='#00ffff', width=2)
    # Inner glow dot
    d.ellipse([28, 28, 36, 36], fill='#ff44ff66')
    _save(img, 'neon')

def icon_55_hurricane():
    img, d = _new('#0e0e1e')
    # Spiral arms
    for i in range(60):
        angle = i * 12
        rad = math.radians(angle)
        r = 4 + i * 0.4
        x = 32 + r * math.cos(rad)
        y = 32 + r * math.sin(rad)
        v = min(255, 100 + i * 2)
        d.ellipse([x - 1, y - 1, x + 1, y + 1], fill=f'#{v:02x}{v // 2:02x}ff')
    d.ellipse([29, 29, 35, 35], fill='#ffffff')
    _save(img, 'hurricane')

def icon_56_skull():
    img, d = _new('#1a0a0a')
    # Skull shape
    d.ellipse([14, 6, 50, 42], fill='#ddddcc')  # cranium
    d.rectangle([20, 34, 44, 50], fill='#ddddcc')  # jaw
    d.ellipse([20, 18, 30, 30], fill='#1a0a0a')  # left eye
    d.ellipse([34, 18, 44, 30], fill='#1a0a0a')  # right eye
    d.ellipse([29, 30, 35, 38], fill='#1a0a0a')  # nose
    # Teeth
    for x in (23, 28, 33, 38):
        d.rectangle([x, 42, x + 3, 48], fill='#ddddcc', outline='#1a0a0a')
    _save(img, 'skull')


ALL_GENERATORS = [
    icon_01_single_spot, icon_02_dual_spot, icon_03_triple_spot,
    icon_04_wash, icon_05_flood, icon_06_par_can,
    icon_07_moving_head, icon_08_strobe, icon_09_laser, icon_10_gobo,
    icon_11_rainbow, icon_12_color_wheel, icon_13_dimmer, icon_14_blackout,
    icon_15_sunrise, icon_16_sunset, icon_17_moonlight, icon_18_fire,
    icon_19_ice, icon_20_fog, icon_21_grid, icon_22_circle,
    icon_23_star, icon_24_diamond, icon_25_arrow_up, icon_26_arrow_right,
    icon_27_wave, icon_28_pulse, icon_29_bars, icon_30_spectrum,
    icon_31_truss, icon_32_stage, icon_33_dj_booth, icon_34_theater,
    icon_35_concert, icon_36_club, icon_37_mirror_ball, icon_38_pixel_bar,
    icon_39_led_strip, icon_40_followspot, icon_41_ambient, icon_42_uv,
    icon_43_candle, icon_44_lightning, icon_45_eye, icon_46_camera,
    icon_47_music_note, icon_48_clock, icon_49_house, icon_50_default,
    icon_51_spotlight_array, icon_52_chandelier, icon_53_fireworks,
    icon_54_neon, icon_55_hurricane, icon_56_skull,
]


if __name__ == '__main__':
    for gen in ALL_GENERATORS:
        gen()
    print(f"Generated {len(ALL_GENERATORS)} icons in {os.path.abspath(OUT_DIR)}")
