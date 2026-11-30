"""Build the source-of-63463 theorem from the pinned Lean sources in this checkout."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
from shutil import copyfile
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SUPPLIERS = HERE.parent
FORCED = SUPPLIERS.parent
FORM = FORCED.parent
ROOT_REDUCTION = "OMAReductions/R_Erdos1052_erdos_1052_R1"
FC_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"


def require(path, expected):
    observed = sha256(path.read_bytes()).hexdigest()
    if observed != expected:
        raise ValueError(f"Unexpected SHA256 for {path}: {observed}")


class Replay:
    def __init__(self, project, stage, jobs):
        self.project, self.stage, self.jobs = project.resolve(), stage.resolve(), jobs
        self.meta = json.loads((HERE / "source-hashes.json").read_bytes())
        if subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=self.project, text=True).strip() != FC_COMMIT:
            raise ValueError("Unexpected formal-conjectures revision")
        if (self.project / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.33.1":
            raise ValueError("Unexpected Lean toolchain")
        def lake(*args):
            return subprocess.check_output(["lake", "env", *args], cwd=self.project, text=True).strip()
        self.lean = Path(lake("lean", "--print-prefix")) / "bin/lean"
        self.env = dict(os.environ, LEAN_PATH=str(self.stage) + os.pathsep + lake("printenv", "LEAN_PATH"))

    def copy(self, module, src):
        dest = self.stage / (module + ".lean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        copyfile(src, dest)

    def check(self, module):
        source = self.stage / (module + ".lean")
        print("Checking", module, flush=True)
        strict = ["-DautoImplicit=false"] if module in self.meta["modules"] else []
        result = subprocess.run([self.lean, "-j2", *strict, "--root=" + str(self.stage),
                                 "-o", source.with_suffix(".olean"), source],
                                cwd=self.project, env=self.env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        if "sorryAx" in result.stdout or "error:" in result.stdout:
            raise ValueError("Unexpected proof output for " + module)
        if module in self.meta["modules"]:
            if "warning:" in result.stdout:
                raise ValueError("Unexpected warning in " + module)
            for name in self.meta["modules"][module]["reports"]:
                if f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in result.stdout:
                    raise ValueError("Missing standard axiom report for " + name)

    def wave(self, *modules):
        with ThreadPoolExecutor(max_workers=self.jobs) as pool:
            list(pool.map(self.check, modules))

    def base(self):
        """Validate and rebuild the previously published mathematical inputs."""
        root_file = Path("reductions/Erdos1052.erdos_1052.R1.lean")
        repo = next(p for p in HERE.parents if (p / root_file).is_file())
        for name, digest in self.meta["prior_files"].items():
            require(repo / name, digest)
        meta = json.loads((FORCED / "source-hashes.json").read_bytes())
        for name, digest in meta["templates"].items():
            require(repo / name, digest)
        for name, digest in meta["inputs"].items():
            require(FORCED / name, digest)
        sys.path.insert(0, str(FORCED))
        from closure_source import BASES, make
        self.copy(ROOT_REDUCTION, repo / root_file)
        for loc, names in [(FORM, ("NumericalBounds", "FiniteClosure", "PrimePrefix")),
                           (FORM / "w22531", ("Sieve", "FermatCutoff", "SeedCutoff")),
                           (FORCED, ("ForcingNumerics", "ForcedProduct", "ForcedSuccessors")),
                           (SUPPLIERS, ("Supplier7933", "LastSupplier15391"))]:
            for name in names:
                self.copy(name, loc / (name + ".lean"))
        make(FORM / "w22531", self.stage)
        for name, digest in meta["generated"].items():
            require(self.stage / name, digest)
        self.wave("NumericalBounds", "PrimePrefix", "ForcingNumerics", ROOT_REDUCTION, "Sieve")
        self.wave("FiniteClosure", "ForcedProduct", "FermatCutoff")
        self.wave("SeedCutoff", *(f"Closure{w}" for w in BASES))
        self.wave(*(f"Analytic{w}" for w in BASES))
        self.wave("Supplier7933", "ForcedSuccessors")
        self.wave("LastSupplier15391")

    def extra(self):
        """Check the new modules in the manifest's dependency order."""
        for module, spec in self.meta["modules"].items():
            source = HERE / (module + ".lean")
            require(source, spec["sha256"])
            self.copy(module, source)
            self.check(module)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="Built, pinned formal-conjectures checkout")
    parser.add_argument("--jobs", type=int, default=2, choices=range(1, 7))
    args = parser.parse_args()
    with TemporaryDirectory(prefix="erdos1052-source-") as directory:
        run = Replay(args.project, Path(directory), args.jobs)
        run.base()
        run.extra()


if __name__ == "__main__":
    main()
