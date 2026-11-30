"""Replay the Erdős 1052 exponent-596 obstruction in the pinned formal-conjectures checkout."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
ROOT_FILE = Path("reductions/Erdos1052.erdos_1052.R1.lean")
ROOT_SHA256 = "d32512613466869404a92c13482c3df7e30637e52f843218c38d5f8631c901d0"
AXIOMS = "[propext, Classical.choice, Quot.sound]"
HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formal_conjectures", type=Path, help="Built formal-conjectures checkout")
    project = parser.parse_args().formal_conjectures.resolve()
    rev = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True, cwd=project).strip()
    if rev != PIN:
        raise ValueError(f"Expected formal-conjectures {PIN}, found {rev}")
    root = next(path for path in HERE.parents if (path / ROOT_FILE).is_file())
    reduction = root / ROOT_FILE
    if hashlib.sha256(reduction.read_bytes()).hexdigest() != ROOT_SHA256:
        raise ValueError("Unexpected registered root reduction")
    def lake(*args):
        return subprocess.check_output(["lake", "env", *args], cwd=project, text=True).strip()

    lean = Path(lake("lean", "--print-prefix")) / "bin" / "lean"
    modules = [
        ("OMAReductions/R_Erdos1052_erdos_1052_R1", reduction, []),
        ("SeedPrime596", HERE / "SeedPrime596.lean", ["seed_prime"]),
        ("TwoRepeats596", HERE / "TwoRepeats596.lean",
         ["disjoint_square_obstructions", "two_repeated_odd_primes"]),
    ]
    with tempfile.TemporaryDirectory(prefix="erdos1052-596-") as name:
        stage = Path(name)
        env = dict(os.environ, LEAN_PATH=name + os.pathsep + lake("printenv", "LEAN_PATH"))
        for stem, source, checks in modules:
            path = stage / (stem + ".lean")
            path.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(source, path)
            proc = subprocess.run([str(lean), "-j", "2", "--root=" + name, "-o",
                                   str(path.with_suffix(".olean")), str(path)],
                                  cwd=project, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True)
            print(proc.stdout, end="", flush=True)
            proc.check_returncode()
            warnings = [line for line in proc.stdout.splitlines() if 'warning:' in line]
            if source==reduction:
                warnings=[line for line in warnings if 'This file has no module docstring' not in line]
            if "sorryAx" in proc.stdout or "error:" in proc.stdout or warnings:
                raise ValueError(f"Unexpected diagnostic for {stem}")
            for theorem in checks:
                msg = f"'Erdos1052Seed596.{theorem}' depends on axioms: {AXIOMS}"
                if msg not in proc.stdout:
                    raise ValueError("Missing standard-axiom report for " + theorem)


if __name__ == "__main__":
    main()
