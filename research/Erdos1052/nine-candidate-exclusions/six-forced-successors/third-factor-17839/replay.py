"""Compile the third-factor theorem from the six-branch supplement and its pinned inputs."""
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

HERE=Path(__file__).resolve().parent
PREVIOUS=HERE.parent
sys.path.insert(0,str(PREVIOUS))
from closure_source import make


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def require(path,expected):
    if digest(path)!=expected:
        raise ValueError("Unexpected input "+str(path))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project",type=Path,help="Pinned formal-conjectures checkout with Mathlib built")
    parser.add_argument("--cache",type=Path,action="append",default=[],
                        help="Optional previously checked module directory; repeat in Lean search order")
    args=parser.parse_args()
    project=args.project.resolve()
    manifest=json.loads((HERE/"source-hashes.json").read_text(encoding="utf8"))
    require(PREVIOUS/"source-hashes.json",manifest["prior_manifest_sha256"])
    require(HERE/"ThirdFactor17839.lean",manifest["theorem_sha256"])
    prior=json.loads((PREVIOUS/"source-hashes.json").read_text(encoding="utf8"))
    if (project/"lean-toolchain").read_text().strip()!=prior["lean_toolchain"]:
        raise ValueError("Different Lean toolchain")
    template=PREVIOUS.parent/"w22531"
    parent=Path("reductions/Erdos1052.erdos_1052.R1.lean")
    repo=next(p for p in PREVIOUS.parents if (p/parent).is_file())
    for p,h in prior["templates"].items():
        require(repo/p,h)
    for p,h in prior["inputs"].items():
        require(PREVIOUS/p,h)
    def lake(*cmd):
        return sp.check_output(["lake","env",*cmd],cwd=project,text=True).strip()
    lean=Path(lake("lean","--print-prefix"))/"bin/lean"
    paths=[p.resolve() for p in args.cache]
    with TemporaryDirectory(prefix="erdos1052-third-") as raw:
        dest=Path(raw)
        env=os.environ|{"LEAN_PATH":os.pathsep.join([str(dest),*map(str,paths),lake("printenv","LEAN_PATH")])}
        def check(name):
            source=dest/(name+".lean")
            print("Checking",name,flush=True)
            sp.run([lean,"-j","2","--root="+str(dest),"-o",source.with_suffix(".olean"),source],
                   cwd=project,env=env,check=True)
        if paths:
            for module,hashes in manifest["checked_direct_imports"].items():
                directory=next((p for p in paths if (p/(module+".olean")).is_file()),None)
                if directory is None:raise ValueError("Missing imported module "+module)
                for suffix,expected in hashes.items():
                    require(directory/(module+"."+suffix),expected)
        else:
            reduction="OMAReductions/R_Erdos1052_erdos_1052_R1"
            sources={reduction:repo/parent}
            for nm in ("PrimePrefix","NumericalBounds","FiniteClosure"):
                sources[nm]=PREVIOUS.parent/(nm+".lean")
            for nm in ("ForcingNumerics","ForcedProduct"):
                sources[nm]=PREVIOUS/(nm+".lean")
            for nm in ("Sieve","SeedCutoff","FermatCutoff"):
                sources[nm]=template/(nm+".lean")
            for name,path in sources.items():
                target=dest/(name+".lean")
                target.parent.mkdir(parents=True,exist_ok=True)
                copyfile(path,target)
            make(template,dest)
            for name in ("Closure17839.lean","Analytic17839.lean"):
                require(dest/name,prior["generated"][name])
            with ThreadPoolExecutor(max_workers=2) as pool:
                def wave(*names):
                    list(pool.map(check,names))
                wave("NumericalBounds","PrimePrefix","ForcingNumerics",reduction,"Sieve")
                wave("FiniteClosure","ForcedProduct","FermatCutoff")
                wave("SeedCutoff","Closure17839")
                wave("Analytic17839")
        copyfile(HERE/"ThirdFactor17839.lean",dest/"ThirdFactor17839.lean")
        check("ThirdFactor17839")


if __name__=="__main__":
    main()
