"""Specialize the checked 22531 analytic argument, reusing the two earlier closure certificates."""
from pathlib import Path
from math import isqrt
import re

modules = [
    "RankinSmooth", "ExceptionalSlice", "OutsideFactors", "Prefix22531",
    "FinalIdentity", "Predecessors", "BranchInputs22531", "SmoothCutoff22531",
    "BranchTail22531", "ActualTail22531", "NineCandidate22531", "Exclusion22531",
]

def title(name, w):
    return name.replace("22531", str(w)) if "22531" in name else name + str(w)

def prepare(w, template, out):
    out.mkdir(parents=True, exist_ok=True)
    for name in modules:
        source = (template / (name + ".lean")).read_text(encoding="utf-8")
        source = source.replace("import Candidate22531Data", "import NumericalBounds")
        source = source.replace("import Numerics22531", "import FiniteClosure")
        source = source.replace("import FiniteAbundance\n", "")
        for m in modules:
            source = re.sub(r'^import ' + m + r'$', 'import ' + title(m,w), source, flags=re.M)
        for namespace in ("UnitaryPerfectRankin", "UnitaryPerfectExceptionalSlice", "UnitaryPerfectPredecessors"):
            source = source.replace(namespace, namespace + str(w))
        source = source.replace("false_of_unitaryPerfect_tail", "false_of_unitaryPerfect_tail_" + str(w))
        source = source.replace("22531", str(w))
        source = source.replace(f"root {w}=12",f"root {w}={isqrt(isqrt(w))}")
        if name == "FinalIdentity":
            # The corrected product over *all* nodes is already below the target.
            # Therefore we need no incompatibility between pairs of nodes.
            source = source.replace(
                f"    ordinaryAbundance{w} pos.ne' hz3 support bal",
                f"""    by
      have full : (∏ p ∈ b{w}.toFinset, W p) * (1+190/10^9) < 4196191/4194304 :=
        by decide +kernel
      have coverP : P ⊆ b{w}.toFinset := Finset.inter_subset_right
      have leP := Finset.prod_le_prod_of_subset_of_one_le (f := W) coverP
        (fun p _ => zero_le_one.trans (w_one p)) (fun p _ _ => w_one p)
      exact (mul_le_mul_of_nonneg_right leP (by norm_num : 0≤(1+190/10^9:ℚ))).trans_lt full""")
            source = source.replace(f":= exactBounds{w}.2",":= by decide +kernel")
            source = source.replace("(hz3 : z%3=2)","(_hz3 : z%3=2)")
        if name == "SmoothCutoff22531":
            # These certificates are already in the generic FiniteClosure module.
            source = source.replace(
                f"have covered' : covered {w} b{w} divisors{w}=true := by decide +kernel",
                f"have covered' := covered_{w}")
        (out / (title(name,w)+".lean")).write_text(source, encoding="utf-8", newline="\n")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="Directory for the 24 generated Lean modules")
    args = parser.parse_args()
    template = Path(__file__).resolve().parents[1] / "w22531"
    for w in (21031,16519):
        prepare(w, template, args.directory)
