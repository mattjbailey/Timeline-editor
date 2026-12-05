"""Generate per-application .ico files for Lighting Design Suite.

Creates three icons with bold white letters on a purple gradient background:
  T — Timeline Editor
  L — Lighting Designer
  P — Timeline Player

Each .ico contains 256×256, 128×128, 64×64, 48×48, 32×32, and 16×16 sizes.
"""

from PIL import Image, ImageDraw, ImageFont
import os

ASSETS_DIR = os.path.join(os.path.dirname(__file__), '..', 'assets')
ICO_SIZES = [(256, 256), (128, 128), (64, 64), (48, 48), (32, 32), (16, 16)]

# Purple palette
BG_TOP = (88, 40, 160)       # rich purple
BG_BOTTOM = (55, 20, 110)    # darker purple
LETTER_COLOR = (255, 255, 255)
SHADOW_COLOR = (30, 10, 60)
ACCENT = (180, 120, 255)     # light purple accent ring


def _make_icon_image(letter: str, size: int) -> Image.Image:
    """Render a single square icon frame for *letter* at *size* px."""
    img = Image.new('RGBA', (size, size), (0, 0, 0, 0))
    draw = ImageDraw.Draw(img)

    # --- rounded-rect background with vertical gradient ---
    radius = max(size // 6, 2)
    for y in range(size):
        t = y / max(size - 1, 1)
        r = int(BG_TOP[0] * (1 - t) + BG_BOTTOM[0] * t)
        g = int(BG_TOP[1] * (1 - t) + BG_BOTTOM[1] * t)
        b = int(BG_TOP[2] * (1 - t) + BG_BOTTOM[2] * t)
        draw.line([(0, y), (size - 1, y)], fill=(r, g, b, 255))

    # Mask to rounded rect
    mask = Image.new('L', (size, size), 0)
    mask_draw = ImageDraw.Draw(mask)
    mask_draw.rounded_rectangle([0, 0, size - 1, size - 1], radius=radius, fill=255)
    img.putalpha(mask)

    # Subtle border highlight
    draw = ImageDraw.Draw(img)
    border_w = max(size // 40, 1)
    draw.rounded_rectangle(
        [border_w, border_w, size - 1 - border_w, size - 1 - border_w],
        radius=max(radius - border_w, 1),
        outline=(*ACCENT, 100),
        width=border_w,
    )

    # --- letter ---
    font_size = int(size * 0.62)
    font = None
    # Try to use a nice bold system font
    for font_name in [
        'C:/Windows/Fonts/segoeui.ttf',      # Segoe UI
        'C:/Windows/Fonts/segoeuib.ttf',     # Segoe UI Bold
        'C:/Windows/Fonts/arialbd.ttf',      # Arial Bold
        'C:/Windows/Fonts/arial.ttf',
    ]:
        if os.path.isfile(font_name):
            try:
                font = ImageFont.truetype(font_name, font_size)
                break
            except Exception:
                continue
    if font is None:
        font = ImageFont.load_default()

    # Measure text
    bbox = draw.textbbox((0, 0), letter, font=font)
    tw, th = bbox[2] - bbox[0], bbox[3] - bbox[1]
    tx = (size - tw) // 2 - bbox[0]
    ty = (size - th) // 2 - bbox[1] - int(size * 0.02)  # nudge up slightly

    # Drop shadow
    shadow_offset = max(size // 32, 1)
    draw.text((tx + shadow_offset, ty + shadow_offset), letter,
              fill=(*SHADOW_COLOR, 160), font=font)

    # Main letter
    draw.text((tx, ty), letter, fill=(*LETTER_COLOR, 255), font=font)

    return img


def generate_icon(letter: str, filename: str):
    """Generate a multi-size .ico file."""
    frames = [_make_icon_image(letter, s[0]) for s in ICO_SIZES]
    out_path = os.path.join(ASSETS_DIR, filename)
    # Save as .ico with all sizes
    frames[0].save(
        out_path,
        format='ICO',
        sizes=ICO_SIZES,
        append_images=frames[1:],
    )
    print(f"  ✓ {out_path} ({len(frames)} sizes)")


def main():
    os.makedirs(ASSETS_DIR, exist_ok=True)
    print("Generating Lighting Design Suite icons...")
    generate_icon('T', 'icon_timeline.ico')
    generate_icon('L', 'icon_lighting.ico')
    generate_icon('P', 'icon_player.ico')
    print("Done!")


if __name__ == '__main__':
    main()
