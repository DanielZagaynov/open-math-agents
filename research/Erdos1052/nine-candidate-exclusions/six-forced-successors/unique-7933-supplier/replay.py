"""Rebuild the five-case supplier proof, optionally verifying pinned precompiled imports."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
from shutil import copyfile
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PRIOR = HERE.parent
sys.path.insert(0,str(PRIOR))
from closure_source import BASES, make


def require(path, digest):
    if sha256(path.read_bytes()).hexdigest()!=digest:
        raise ValueError("Different proof input "+str(path))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project",type=Path,help="Pinned formal-conjectures checkout with Mathlib built")
    parser.add_argument("--jobs",type=int,default=2,choices=range(1,7))
    parser.add_argument("--cache",type=Path,action="append",default=[],
                        help="Verified module cache; repeat in Lean import search order")
    args=parser.parse_args()
    project=args.project.resolve()
    manifest=json.loads((HERE/"source-hashes.json").read_text(encoding="utf8"))
    require(HERE/"Supplier7933.lean",manifest["theorem_sha256"])
    require(HERE/"LastSupplier15391.lean",manifest["last_supplier_sha256"])
    require(PRIOR/"source-hashes.json",manifest["prior_manifest_sha256"])
    old=json.loads((PRIOR/"source-hashes.json").read_text(encoding="utf8"))
    if (project/"lean-toolchain").read_text().strip()!=old["lean_toolchain"]:
        raise ValueError("Unexpected Lean version")
    templates=PRIOR.parent/"w22531"
    parent=Path("reductions/Erdos1052.erdos_1052.R1.lean")
    repo=next(p for p in PRIOR.parents if (p/parent).is_file())
    for fn,h in old["templates"].items():
        require(repo/fn,h)
    for fn,h in old["inputs"].items():
        require(PRIOR/fn,h)
    caches=[p.resolve() for p in args.cache]
    def lake(*cmd):
        return sp.check_output(["lake","env",*cmd],cwd=project,text=True).strip()
    lean=Path(lake("lean","--print-prefix"))/"bin/lean"
    with TemporaryDirectory(prefix="erdos1052-supplier-") as scratch:
        dest=Path(scratch)
        env=os.environ|{"LEAN_PATH":os.pathsep.join([str(dest),*map(str,caches),lake("printenv","LEAN_PATH")])}
        def check(module):
            f=dest/(module+".lean")
            print("Checking",module,flush=True)
            sp.run([lean,"-j","2","--root="+str(dest),"-o",f.with_suffix(".olean"),f],
                   cwd=project,env=env,check=True)
        if caches:
            for name,hashes in manifest["checked_direct_imports"].items():
                folder=next((p for p in caches if (p/(name+".olean")).is_file()),None)
                if folder is None:
                    raise ValueError("Missing imported module "+name)
                for suffix,digest in hashes.items():
                    require(folder/(name+"."+suffix),digest)
        else:
            reduction="OMAReductions/R_Erdos1052_erdos_1052_R1"
            inputs={reduction:repo/parent}
            for name in ("NumericalBounds","FiniteClosure","PrimePrefix"):
                inputs[name]=PRIOR.parent/(name+".lean")
            for name in ("Sieve","FermatCutoff","SeedCutoff"):
                inputs[name]=templates/(name+".lean")
            for name in ("ForcingNumerics","ForcedProduct"):
                inputs[name]=PRIOR/(name+".lean")
            for name,path in inputs.items():
                f=dest/(name+".lean")
                f.parent.mkdir(parents=True,exist_ok=True)
                copyfile(path,f)
            make(templates,dest)
            for name,digest in old["generated"].items():
                require(dest/name,digest)
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                def wave(*mods):
                    list(pool.map(check,mods))
                wave("NumericalBounds","PrimePrefix","ForcingNumerics",reduction,"Sieve")
                wave("FiniteClosure","ForcedProduct","FermatCutoff")
                wave("SeedCutoff",*(f"Closure{w}" for w in BASES))
                wave(*(f"Analytic{w}" for w in BASES))
        copyfile(HERE/"Supplier7933.lean",dest/"Supplier7933.lean")
        check("Supplier7933")
        copyfile(HERE/"LastSupplier15391.lean",dest/"LastSupplier15391.lean")
        check("LastSupplier15391")


if __name__=="__main__":
    main()
