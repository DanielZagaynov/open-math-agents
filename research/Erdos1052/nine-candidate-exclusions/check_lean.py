"""Run the four proof files with the Lean and Mathlib of a supplied Lake checkout."""
import argparse
from pathlib import Path
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("project", type=Path, help="Left to Solve's pinned formal-conjectures checkout")
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    project = args.project.resolve()
    files = ["NumericalBounds.lean", "FiniteClosure.lean", "PrimePrefix.lean", "QuarterBounds.lean"]
    sources = [here.joinpath(name).read_text(encoding="utf8") for name in files]
    # Assemble the local modules as one temporary source so Mathlib is loaded
    # once and no generated Lean objects need to be written to the checkout.
    lines = ["import Mathlib", ""]
    for name, src in zip(files, sources):
        lines.append(f"-- {name}")
        for line in src.splitlines():
            if line.startswith("import "):
                if line not in ("import Mathlib", "import NumericalBounds"):
                    raise ValueError(f"Unexpected import in {name}: {line}")
            else:
                lines.append(line)
        lines.append("")
    for namespace, names in (
        ("UnitaryPerfectPrimePrefix", ("nonempty_subsets_bound", "prod_bound", "progression_bound",
          "parity_progression_bound", "odd_dyadic", "even_dyadic", "exceptional_weight",
          "product_weight_bound", "bootstrap")),
        ("UnitaryPerfectQuarterBounds", ("quarter_dyadic_constant", "cutoff", "integer_root_majorant",
          "reciprocal_shift", "sqrt_reciprocal")),
    ):
        lines.extend(f"#print axioms {namespace}.{name}" for name in names)
    with tempfile.TemporaryDirectory() as tmp:
        aggregate = Path(tmp, "Erdos1052NineCandidateChecks.lean")
        aggregate.write_text("\n".join(lines), encoding="utf8")
        subprocess.run(["lake", "env", "lean", "--version"], cwd=project, check=True)
        subprocess.run(["lake", "env", "lean", str(aggregate)], cwd=project, check=True)


if __name__ == "__main__":
    main()
