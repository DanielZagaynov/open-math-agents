"""Replay the A280443 result with the project's prebuilt formal-conjectures checkout."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
repo = next(parent for parent in here.parents if (parent / "proofs/oeis-a280443.R1.H1.lean").is_file())
fc = Path(sys.argv[1]).resolve() if len(sys.argv) == 2 else repo / ".oma/formal-conjectures"
if not (fc / "lean-toolchain").is_file():
    raise SystemExit("Pass the directory of the project's prebuilt formal-conjectures checkout.")

def lake(*args):
    return subprocess.check_output(["lake", "env", *args], cwd=fc, text=True).strip()

lean = Path(lake("lean", "--print-prefix")) / "bin/lean"
project_env = lake("python3", "-c", "import os; print(os.environ['LEAN_PATH'])")
with tempfile.TemporaryDirectory(prefix="a280443-") as scratch:
    folder = Path(scratch)
    env = dict(os.environ, LEAN_PATH=str(folder) + os.pathsep + project_env)
    modules = [
        ("OMAStatements/S_oeis_a280443", repo / "statements/oeis-a280443.lean"),
        ("OMAReductions/R_oeis_a280443_R1", repo / "reductions/oeis-a280443.R1.lean"),
        ("A280443H1", repo / "proofs/oeis-a280443.R1.H1.lean"),
        ("Corollaries", here / "Corollaries.lean"),
        ("Parity", here / "Parity.lean"),
        ("GaussBound", here / "GaussBound.lean"),
        ("Endpoint", here / "Endpoint.lean"),
        ("BernoulliCoprime", here / "BernoulliCoprime.lean"),
    ]
    for module, file in modules:
        src = folder / (module + ".lean")
        src.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(file, src)
        print("Checking", module, flush=True)
        subprocess.run([lean, "--root=" + str(folder), "-o", src.with_suffix(".olean"), src],
                       cwd=fc, env=env, check=True)
