"""Replay the exponent certificates with the math project's pinned Lean checkout."""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import shutil
import subprocess

parser = ArgumentParser(description=__doc__)
parser.add_argument("project", type=Path, help="Pinned formal-conjectures checkout with compiled Mathlib")
parser.add_argument("oma", type=Path, help="Official open-math-agents repository")
args = parser.parse_args()
project = args.project.resolve()
files = Path(__file__).resolve().parent
parent = args.oma.resolve() / "reductions/Erdos1052.erdos_1052.R1.lean"
order = [
    "PriorBounds", "CaseLifts", "WitnessLifts", "LastCase", "Constants",
    "PockPrimes", "PockOrders", "Obstruction", "CompleteBounds", "FullExponents", "FurtherExponents",
]

with TemporaryDirectory(prefix="erdos1052-exponents-") as tmp:
    scratch = Path(tmp)
    dependency = scratch / "OMAReductions/R_Erdos1052_erdos_1052_R1.lean"
    dependency.parent.mkdir()
    shutil.copyfile(parent, dependency)
    sources = [dependency]
    for name in order:
        dest = scratch / (name + ".lean")
        shutil.copyfile(files / dest.name, dest)
        sources.append(dest)
    env = dict(os.environ)
    env["LEAN_PATH"] = str(scratch) + (os.pathsep + env["LEAN_PATH"] if env.get("LEAN_PATH") else "")
    for source in sources:
        print("Checking", source.stem, flush=True)
        subprocess.run(["lake", "env", "lean", "--root=" + str(scratch),
                        "-o", str(source.with_suffix(".olean")), str(source)],
                       check=True, cwd=project, env=env)
