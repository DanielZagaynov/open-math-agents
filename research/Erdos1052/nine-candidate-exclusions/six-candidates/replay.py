"""Check all three Erdős 1052 branch exclusions in a fresh Lean module directory."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from specialize import modules, prepare, title

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def check_file(path, expected):
    if digest(path) != expected:
        raise ValueError(f"Source digest differs: {path}")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="Prebuilt pinned formal-conjectures checkout")
    project = parser.parse_args().project.resolve()
    here = Path(__file__).resolve().parent
    template = here.parent / "w22531"
    parent = Path("reductions/Erdos1052.erdos_1052.R1.lean")
    repo = next(path for path in here.parents if (path/parent).is_file())
    hashes = json.loads((here/"source-hashes.json").read_text(encoding="utf-8"))
    for rel, expected in hashes["templates"].items():
        check_file(repo/rel, expected)
    check_file(here/"SixCandidates.lean", hashes["conclusion"])
    def lake(*args):
        return subprocess.check_output(["lake","env",*args],cwd=project,text=True).strip()
    lean = Path(lake("lean","--print-prefix")) / "bin/lean"
    project_path = lake("printenv","LEAN_PATH")
    base = [(module,here.parent/(module+".lean")) for module in
            ("NumericalBounds","FiniteClosure","PrimePrefix")]
    base.extend((module,template/(module+".lean")) for module in
                ("Candidate22531Data","Numerics22531","FiniteAbundance","Sieve","FermatCutoff"))
    base.append(("OMAReductions/R_Erdos1052_erdos_1052_R1",repo/parent))
    base.extend((module,template/(module+".lean")) for module in (
        "SeedCutoff","OutsideFactors","FinalIdentity","RankinSmooth","ExceptionalSlice",
        "Prefix22531","BranchInputs22531","SmoothCutoff22531","Predecessors",
        "BranchTail22531","ActualTail22531","NineCandidate22531","Exclusion22531"))
    with tempfile.TemporaryDirectory(prefix="erdos1052-six-") as scratch:
        root = Path(scratch)
        env = dict(os.environ, LEAN_PATH=str(root)+os.pathsep+project_path)
        sources = []
        for name, source in base:
            path = root/(name+".lean")
            path.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(source,path)
            sources.append(path)
        for w in (21031,16519):
            prepare(w,template,root)
            for name in modules:
                path = root/(title(name,w)+".lean")
                check_file(path,hashes["generated"][path.name])
                sources.append(path)
        final = root/"SixCandidates.lean"
        shutil.copyfile(here/final.name,final)
        for path in [*sources,final]:
            print("Checking",path.stem,flush=True)
            subprocess.run([lean,"--root="+str(root),"-o",path.with_suffix(".olean"),path],
                           cwd=project,env=env,check=True)

if __name__ == "__main__":
    main()
