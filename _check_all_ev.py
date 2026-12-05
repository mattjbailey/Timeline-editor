import json, os, glob

profiles_dir = os.path.expanduser("~/.lighting_designer_profiles")
for fpath in sorted(glob.glob(os.path.join(profiles_dir, "*.json"))):
    data = json.load(open(fpath, encoding="utf-8"))
    fname = os.path.basename(fpath)
    for mode in data.get("modes", []):
        for ch in mode.get("channels", []):
            ev = ch.get("effect_values")
            if ev:
                ct = ch.get("type", "").lower()
                print(f"{fname} | mode={mode.get('name')} | ch={ch.get('name')} type={ct}")
                print(f"  effect_values: {ev}")
