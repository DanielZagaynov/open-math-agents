"""Check both general criteria and the direct witnesses in a pinned Lean project."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

PIN = '0df444a360eaa60ab8c11dca51a86af692955474'
THEOREMS = {
    'SignedSlice': 'SignedSlice.narrow_of_eisenstein_slice',
    'SignedCap': 'SignedCap.narrow_of_eisenstein_slice',
    'SignedSliceResidual': 'SignedSlice.Residual.narrow_of_mem',
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('project', type=Path, help='formal-conjectures checkout with Mathlib built')
    project = parser.parse_args().project.resolve()
    mathlib = project / '.lake/packages/mathlib'
    revision = subprocess.check_output(['git', '-C', str(mathlib), 'rev-parse', 'HEAD'], text=True).strip()
    if revision != PIN or (project/'lean-toolchain').read_text().strip() != 'leanprover/lean4:v4.33.1':
        raise SystemExit('Expected Lean 4.33.1 with Mathlib ' + PIN)
    files = Path(__file__).resolve().parent
    with TemporaryDirectory(prefix='a395008-slices-') as directory:
        build = Path(directory)
        env = os.environ.copy()
        env['LEAN_PATH'] = str(build)
        for name, theorem in THEOREMS.items():
            source = build / (name + '.lean')
            shutil.copyfile(files / source.name, source)
            command = ['lake', 'env', 'lean', '-j', '2', '--root=' + str(build),
                       '-o', str(source.with_suffix('.olean')), str(source)]
            result = subprocess.run(command, cwd=project, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True, encoding='utf8')
            print(result.stdout, end='', flush=True)
            result.check_returncode()
            axioms = 'propext, Quot.sound' if name=='SignedSliceResidual' else 'propext, Classical.choice, Quot.sound'
            report = f"'{theorem}' depends on axioms: [{axioms}]"
            if report not in result.stdout or 'sorryAx' in result.stdout:
                raise RuntimeError('Unexpected axiom audit for ' + theorem)


if __name__ == '__main__':
    main()
