from pathlib import Path
from PIL import Image
import sys

ROOT = Path(__file__).resolve().parents[1]
ASSETS = ROOT / "assets"
SVG = ASSETS / "logo.svg"
PNG_DIR = ASSETS / "png"
ICO = ASSETS / "icon.ico"
ICNS = ASSETS / "icon.icns"

SIZES = [16, 32, 48, 64, 128, 256, 512]

def ensure_pngs():
    PNG_DIR.mkdir(parents=True, exist_ok=True)
    # Rasterize SVG to PNG using pillow (requires cairosvg for best quality)
    # Fallback: generate a simple solid-color PNG if cairosvg isn't available.
    try:
        import cairosvg
        for s in SIZES:
            out = PNG_DIR / f"icon_{s}.png"
            cairosvg.svg2png(url=str(SVG), write_to=str(out), output_width=s, output_height=s)
            print(f"Wrote {out}")
    except Exception:
        print("cairosvg not available; generating placeholder PNGs")
        for s in SIZES:
            img = Image.new("RGBA", (s, s), (106, 90, 205, 255))  # slateblue
            out = PNG_DIR / f"icon_{s}.png"
            img.save(out)
            print(f"Wrote {out}")

def build_ico():
    images = []
    for s in SIZES:
        p = PNG_DIR / f"icon_{s}.png"
        if p.exists():
            img = Image.open(p).convert("RGBA")
            images.append(img)
    if not images:
        raise RuntimeError("No PNGs found to build ICO")
    images[0].save(ICO, sizes=[(s, s) for s in SIZES])
    print(f"Wrote {ICO}")

def build_icns():
    try:
        from icns import IcnsFile
        icns = IcnsFile()
        for s in SIZES:
            p = PNG_DIR / f"icon_{s}.png"
            if p.exists():
                icns.add((s, s), p.read_bytes())
        ICNS.write_bytes(icns.export())
        print(f"Wrote {ICNS}")
    except Exception:
        print("icns package not available; skipping .icns generation")

if __name__ == "__main__":
    ensure_pngs()
    build_ico()
    build_icns()
    print("Done.")
