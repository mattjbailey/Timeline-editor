import os
import json
import re
import datetime

def main():
    here = os.path.dirname(os.path.abspath(__file__))
    root_dir = os.path.dirname(here)

    now = datetime.datetime.now()
    now_utc = datetime.datetime.utcnow()

    # Version string based on compile date/time: YYYY.MM.DD.HHMM
    version = now.strftime("%Y.%m.%d.%H%M")
    # Filename-safe version using dashes instead of periods
    version_filename = now.strftime("%Y-%m-%d-%H%M")

    info = {
        'build_time': now_utc.isoformat() + 'Z',
        'version': version,
    }
    print(f'Build version: {version}')

    # Write build_info.json to all three app packages
    for pkg in ('timeline', 'player', 'lighting_designer'):
        pkg_dir = os.path.join(root_dir, pkg)
        os.makedirs(pkg_dir, exist_ok=True)
        target = os.path.join(pkg_dir, 'build_info.json')
        with open(target, 'w', encoding='utf-8') as f:
            json.dump(info, f, indent=2)
        print(f'Wrote {target}')

    # Update AppVersion and output filename in each installer script.
    # Each installer keeps its own OutputBaseFilename prefix (e.g.
    # "LightingDesignSuite-Setup" vs "LightingDesigner-Setup"); we only swap
    # the trailing version so stale copies in Downloads/Desktop are obvious.
    for iss_name in ('installer.iss', 'installer_lighting.iss',
                     'installer_timeline.iss', 'installer_player.iss'):
        iss_path = os.path.join(root_dir, iss_name)
        if not os.path.exists(iss_path):
            print(f'Warning: {iss_path} not found, skipping.')
            continue
        with open(iss_path, 'r', encoding='utf-8') as f:
            iss = f.read()
        iss_new = re.sub(r'(?m)^AppVersion=.*$', f'AppVersion={version}', iss)
        iss_new = re.sub(
            r'(?m)^(OutputBaseFilename=.*?)-\d{4}-\d{2}-\d{2}-\d{4}\s*$',
            lambda m: f'{m.group(1)}-{version_filename}',
            iss_new,
        )
        if iss_new != iss:
            with open(iss_path, 'w', encoding='utf-8') as f:
                f.write(iss_new)
            print(f'Updated installer metadata in {iss_path} to {version}')

if __name__ == '__main__':
    main()