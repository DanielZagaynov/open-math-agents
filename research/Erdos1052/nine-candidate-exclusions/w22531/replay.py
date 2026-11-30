"""Compile the 22531 certificates in a fresh directory against the pinned project."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("project", type=Path, help="prebuilt formal-conjectures checkout")
project = parser.parse_args().project.resolve()


def lake(*args):
    return subprocess.check_output(["lake", "env", *args], cwd=project, text=True).strip()


lean = Path(lake("lean", "--print-prefix")) / "bin" / "lean"
project_path = lake("printenv", "LEAN_PATH")
sources = [(name, here.parent / (name + ".lean")) for name in ("NumericalBounds", "FiniteClosure", "PrimePrefix")]
sources.extend((name, here / (name + ".lean")) for name in (
    "Candidate22531Data", "Numerics22531", "FiniteAbundance", "Sieve", "FermatCutoff"))
parent = "reductions/Erdos1052.erdos_1052.R1.lean"
repo = next(root for root in here.parents if (root / parent).is_file())
sources.extend([("OMAReductions/R_Erdos1052_erdos_1052_R1", repo / parent),
                ("SeedCutoff", here / "SeedCutoff.lean"),
                ("OutsideFactors", here / "OutsideFactors.lean"),
                ("FinalIdentity", here / "FinalIdentity.lean")])
sources.extend((name, here / (name + ".lean")) for name in (
    'RankinSmooth',
    'ExceptionalSlice',
    'Prefix22531',
    'BranchInputs22531',
    'SmoothCutoff22531',
    'Predecessors',
    'BranchTail22531',
    'ActualTail22531',
    'NineCandidate22531',
    'Exclusion22531',
))
with tempfile.TemporaryDirectory(prefix="erdos1052-22531-") as scratch:
    root = Path(scratch)
    env = dict(os.environ, LEAN_PATH=str(root) + os.pathsep + project_path)
    for module, source in sources:
        file = root / (module + ".lean")
        file.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, file)
        print("Checking", file.stem, flush=True)
        subprocess.run([lean, "--root=" + str(root), "-o", file.with_suffix(".olean"), file],
                       cwd=project, env=env, check=True)
