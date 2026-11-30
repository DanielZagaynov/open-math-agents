"""Replay the four Lean theorems against the accepted definitions and pinned Mathlib."""
from pathlib import Path
import argparse
import hashlib
import os
import re
import shutil
import subprocess
import tempfile

args = argparse.ArgumentParser()
args.add_argument("formal_conjectures", type=Path)
args.add_argument("open_math_agents", type=Path)
ns = args.parse_args()
fc = ns.formal_conjectures.resolve()
stmt = ns.open_math_agents / "statements" / "oeis-a356756.lean"
raw = stmt.read_bytes()
pin = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
if subprocess.check_output(["git", "-C", fc, "rev-parse", "HEAD"], text=True).strip() != pin:
    raise SystemExit("The formal-conjectures checkout must be at " + pin)
blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
if blob != "e8627da80b549e20a97a415b7fe55eadee788872":
    raise SystemExit("Unexpected A356756 statement source")
with tempfile.TemporaryDirectory() as temp_dir:
    stage = Path(temp_dir)
    source = stage / "OMAStatements/S_oeis_a356756.lean"
    source.parent.mkdir()
    source.write_bytes(raw)
    target = stage / "QuadraticSieve.lean"
    shutil.copyfile(Path(__file__).with_name(target.name), target)
    env = os.environ.copy()
    dep_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=fc, text=True).strip()
    env["LEAN_PATH"] = str(stage) + os.pathsep + dep_path
    for module in (source, target):
        result = subprocess.run(
            ["lean", "-j2", "-DautoImplicit=false", "--root=" + str(stage),
             "-o", str(module.with_suffix(".olean")), str(module)],
            cwd=fc, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
    names = ["block_bound", "parameter_density", "candidate_passes", "sieve_density"]
    for name in names:
        report = re.search(r"'A356756\." + name + r"' depends on axioms: \[([^\]]*)\]", result.stdout)
        if report is None or set(report[1].split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
            raise SystemExit("Unexpected axiom report for " + name)
    if "warning:" in result.stdout:
        raise SystemExit("Unexpected warning in the proof source")
