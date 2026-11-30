"""Rebuild and kernel-check the eleven forced-successor conclusions in a fresh directory."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
from shutil import copyfile
import subprocess as sp
from tempfile import TemporaryDirectory
from time import monotonic

from closure_source import BASES, make

HERE = Path(__file__).resolve().parent
REDUCTION = "OMAReductions/R_Erdos1052_erdos_1052_R1"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="Pinned formal-conjectures checkout with Mathlib built")
    parser.add_argument("--jobs", type=int, default=2, choices=range(1,7))
    args = parser.parse_args()
    project = args.project.resolve()
    root = HERE.parent
    templates = root/"w22531"
    parent = Path("reductions/Erdos1052.erdos_1052.R1.lean")
    repo = next(path for path in HERE.parents if (path/parent).is_file())
    manifest = json.loads((HERE/"source-hashes.json").read_text(encoding="utf8"))
    for file, expected in manifest["templates"].items():
        if digest(repo/file) != expected:
            raise ValueError("Unexpected template content "+file)
    for file, expected in manifest["inputs"].items():
        if digest(HERE/file) != expected:
            raise ValueError("Unexpected proof input "+file)
    toolchain = (project/"lean-toolchain").read_text().strip()
    if toolchain != manifest["lean_toolchain"]:
        raise ValueError("Checkout uses "+toolchain)
    def lake(*cmd):
        return sp.check_output(["lake","env",*cmd], cwd=project, text=True).strip()
    lean = Path(lake("lean","--print-prefix"))/"bin/lean"
    project_path = lake("printenv","LEAN_PATH")
    print(lake("lean","--version"),flush=True)
    with TemporaryDirectory(prefix="erdos1052-forced-") as tmp:
        dest = Path(tmp)
        inputs = {
            "NumericalBounds":root/"NumericalBounds.lean", "PrimePrefix":root/"PrimePrefix.lean",
            "FiniteClosure":root/"FiniteClosure.lean", "Sieve":templates/"Sieve.lean",
            "FermatCutoff":templates/"FermatCutoff.lean", "SeedCutoff":templates/"SeedCutoff.lean",
            REDUCTION:repo/parent,
        }
        for module in ("ForcingNumerics","ForcedProduct","ForcedSuccessors"):
            inputs[module] = HERE/(module+".lean")
        for module,path in inputs.items():
            out=dest/(module+".lean")
            out.parent.mkdir(exist_ok=True,parents=True)
            copyfile(path,out)
        make(templates,dest)
        for file, expected in manifest["generated"].items():
            if digest(dest/file) != expected:
                raise ValueError("Generated theorem differs "+file)
        env = os.environ | {"LEAN_PATH":str(dest)+os.pathsep+project_path}
        def check(module):
            src = dest/(module+".lean")
            cmd = [lean,"-j","2","--root="+str(dest),"-o",str(src.with_suffix(".olean")),str(src)]
            started = monotonic()
            result = sp.run(cmd,cwd=project,env=env,capture_output=True,text=True)
            print(module,round(monotonic()-started,2),"seconds",flush=True)
            print(result.stdout+result.stderr,end="",flush=True)
            result.check_returncode()
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            def wave(*modules):
                list(pool.map(check, modules))
            wave("NumericalBounds","PrimePrefix","ForcingNumerics",REDUCTION,"Sieve")
            wave("FiniteClosure","ForcedProduct","FermatCutoff")
            wave("SeedCutoff",*(f"Closure{w}" for w in BASES))
            wave(*(f"Analytic{w}" for w in BASES))
            wave("ForcedSuccessors")


if __name__=="__main__":
    main()
