"""Cold-build the prime forest package in the pinned formal-conjectures project."""
import argparse
import hashlib
import json
import os
import subprocess
import tempfile
from pathlib import Path


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--project', type=Path, help='prepared formal-conjectures Lake project')
    parser.add_argument('--jobs', type=int, default=4, help='Lean worker threads')
    options = parser.parse_args()
    reduction = Path('reductions/Erdos1052.erdos_1052.R1.lean')
    root = next((p for p in here.parents if (p / reduction).is_file()), None)
    if root is None:
        parser.error('run inside an open-math-agents checkout containing the official R1 reduction')
    project = (options.project or root / '.oma' / 'formal-conjectures').resolve()
    manifest = json.loads((here / 'manifest.json').read_text(encoding='utf-8'))
    version = subprocess.check_output(['lake', 'env', 'lean', '--version'], cwd=project, text=True)
    if 'version ' + manifest['lean'] + ',' not in version:
        raise RuntimeError('unexpected Lean toolchain: ' + version)
    with tempfile.TemporaryDirectory(prefix='erdos1052-forest-') as temp:
        build = Path(temp)
        env = os.environ.copy()
        existing = env.get('LEAN_PATH')
        env['LEAN_PATH'] = str(build) + (os.pathsep + existing if existing else '')
        for mod, expected in manifest['sha256'].items():
            if mod.startswith('OMAReductions/'):
                source = root / reduction
            elif mod in ('Seed23Repeat', 'Seed23Donor'):
                source = here.parent / (mod + '.lean')
            else:
                source = here / (mod + '.lean')
            raw = source.read_bytes()
            if hashlib.sha256(raw).hexdigest() != expected:
                raise RuntimeError(f'source checksum mismatch for {source}')
            copied = build / (mod + '.lean')
            copied.parent.mkdir(parents=True, exist_ok=True)
            copied.write_bytes(raw)
            cmd = ['lake', 'env', 'lean', '-j', str(options.jobs), '--root=' + str(build),
                   '-o', str(copied.with_suffix('.olean')), str(copied)]
            print(f'Checking {mod}', flush=True)
            subprocess.run(cmd, env=env, cwd=project, check=True)


if __name__ == '__main__':
    main()
