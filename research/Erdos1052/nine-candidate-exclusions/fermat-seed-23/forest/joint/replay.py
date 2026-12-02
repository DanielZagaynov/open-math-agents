"""Replay the two-root proof from pinned Lean source in a fresh directory."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--project', type=Path)
    parser.add_argument('--jobs', type=int, default=4)
    opts = parser.parse_args()
    ancestor = Path('reductions/Erdos1052.erdos_1052.R1.lean')
    root = next((p for p in here.parents if (p / ancestor).is_file()), None)
    if root is None:
        parser.error('no official Erdos1052 R1 reduction in this checkout')
    project = (opts.project or root / '.oma/formal-conjectures').resolve()
    manifest = json.loads((here / 'manifest.json').read_text(encoding='utf-8'))
    old = json.loads((here.parent / 'manifest.json').read_text(encoding='utf-8'))
    if manifest['lean'] != old['lean']:
        raise ValueError('mismatched Lean toolchains')
    version = subprocess.check_output(['lake','env','lean','--version'], cwd=project, text=True)
    if 'version ' + manifest['lean'] + ',' not in version:
        raise RuntimeError('unexpected Lean toolchain: ' + version)
    sources = {k: here.parent / (k+'.lean') for k in old['sha256']}
    sources['OMAReductions/R_Erdos1052_erdos_1052_R1'] = root / ancestor
    for k in ('Seed23Repeat','Seed23Donor'):
        sources[k] = here.parents[1] / (k+'.lean')
    sources.update({k: here / (k+'.lean') for k in manifest['sha256']})
    sums = {**old['sha256'], **manifest['sha256']}
    with tempfile.TemporaryDirectory(prefix='erdos1052-joint-') as temp:
        stage = Path(temp)
        env = os.environ.copy()
        env['LEAN_PATH'] = str(stage) + (os.pathsep + env['LEAN_PATH'] if env.get('LEAN_PATH') else '')
        for k, source in sources.items():
            raw = source.read_bytes()
            if hashlib.sha256(raw).hexdigest() != sums[k]:
                raise ValueError('unexpected source checksum: ' + str(source))
            copy = stage / (k+'.lean')
            copy.parent.mkdir(parents=True, exist_ok=True)
            copy.write_bytes(raw)
            print('Checking ' + k, flush=True)
            subprocess.run(['lake','env','lean','-j',str(opts.jobs),'--root='+str(stage),
                            '-o',str(copy.with_suffix('.olean')),str(copy)], cwd=project,env=env,check=True)


if __name__ == '__main__':
    main()
