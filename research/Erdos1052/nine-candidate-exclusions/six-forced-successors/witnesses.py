"""Generate finite certificates and specialize the eight analytic templates."""
from math import isqrt
import re

TEMPLATES = ("RankinSmooth","ExceptionalSlice","OutsideFactors","Prefix22531","Predecessors",
             "BranchInputs22531","BranchTail22531","ActualTail22531")


def lit(vals):
    return '['+',\n    '.join(', '.join(str(v) for v in vals[i:i+12]) for i in range(0,len(vals),12))+']'

def gauntlet(w,nodes,ds):
    ys=[3967**i*w**j for i in range(4) for j in range(4) if 2*(3967**i*w**j)<=10**12+1]
    for p in [223]+[p for p in nodes if p not in {3,5,7,19,31,607,8191}]:
        ys += [y*p for y in ys if 2*y*p<=10**12+1]
    out=['namespace UnitaryPerfectCandidateBounds\n']; chunks=[];certs=[]
    for idx, start in enumerate(range(0,len(ys),24)):
        part=ys[start:start+24]; cs=[]
        for y in part:
            for i in range(41):
                q=2**(i+1)*y-1
                if 2224<=q<=10**12 and q%3==1 and q not in {w,3967}:
                    cs.append(0 if q in nodes else next(d for d in ds if 1<d<q and q%d==0))
        name=f'oddGroup{w}_{idx}';chunks.append(name+'.parts');certs.append(name+'.checked')
        out += [f'set_option maxRecDepth 8192 in\nprivate def {name} : CertifiedSuccessors {w} b{w} where\n  parts := '+lit(part)+'\n  divisors := '+lit(cs)+'\n  checked := by decide +kernel\n']
    chunkset='['+', '.join(chunks)+']'; h=f'oddGroupsCover{w}'
    out += [f'set_option maxRecDepth 12000 in\nprivate theorem {h} : oddParts {w} b{w} = {chunkset}.flatten := by decide +kernel\n']
    out += [f'theorem eligiblePrime{w} {{q y i : ℕ}} (hy : y ∈ oddParts {w} b{w}) (hi : i < 41)\n    (expr : q=2^(i+1)*y-1) (hp : q.Prime) (lo : 2224≤q) (hi\' : q≤cutoff) (hm : q%3=1)\n    (hw : q≠{w}) (hr : q≠3967) : q ∈ b{w} := by\n  rw [{h}] at hy\n  obtain ⟨group,hg,hy⟩ := List.mem_flatten.mp hy\n  have member := validSuccessors_mem hy hi expr lo hi\' hm hw hr\n  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg\n  rcases hg with '+(' | '.join(['eq']*len(chunks)))+' <;> subst group\n'+''.join('  · exact checkPrimeWitnesses_sound _ _ _ '+cert+' member hp\n' for cert in certs)]
    out+=['end UnitaryPerfectCandidateBounds\n']
    return '\n'.join(out)

def smooth_certificate(w, template):
    source = (template / "SmoothCutoff22531.lean").read_text(encoding="utf8")
    source = source[source.index("set_option maxRecDepth 15000"):]
    source = source.replace("22531", str(w))
    source = re.sub(r"^  have covered'[^\n]*\n", "", source, flags=re.M)
    old = f"covered_sound {w} b{w} divisors{w} covered' y mem i (by omega) q expr"
    assert old in source
    source = source.replace(old, f"eligiblePrime{w} mem (by omega) expr")
    source = source.replace("=allowed", f"=allowed b{w}").replace("∈allowed)", f"∈allowed b{w})")
    source = source.replace("⊆allowed)", f"⊆allowed b{w})")
    source = source.replace("  have := available_mod p hp\n  omega",
        f"  have allpos : ∀ x ∈ available b{w}, 0 < x := by decide +kernel\n"
        "  exact allpos p (List.mem_toFinset.mp (allowed_eq ▸ hp))")
    source = source.replace(f"UnitaryPerfectTail{w}", f"Erdos1052ForcedSmooth{w}")
    return (f"open Finset UnitaryPerfectCandidateBounds Erdos1052ForcedNumerics\n\n"
            f"namespace Erdos1052ForcedSmooth{w}\n\n" + source)


def analytic_certificate(w, template, output):
    public = f"""namespace UnitaryPerfectTail{w}

open Erdos1052Outside{w} UnitaryPerfectCandidateBounds

/-- The reciprocal bound in the exact outside set of the final omission test. -/
theorem outside_tail_for_nine {{n z : ℕ}} {{S : Finset ℕ}} (h : Erdos1052.IsUnitaryPerfect n)
    (hz : 2097153 ≤ z) (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hset : S = {{3967,z,{w}}})
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (h223 : 223∣n) (h607 : 607∣n) (h8191 : 8191∣n) (h16381 : 16381∣n) (h19423 : 19423∣n)
    (hodd : n.factorization 3967 % 2 = 1)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<2224 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (hz10 : 10000000 ≤ z) (hz3 : z%3=2) :
    (∑ p∈Erdos1052ForcedProduct.outside Erdos1052ForcedNumerics.L{w} n z {w},1/(p:ℚ)) ≤ 210/10^9 := by
  have B := branch_of_nine h hz hS hset h3 h5 h7 h19 h31 h223 h607 h8191 h16381 h19423 hodd
  have ht := outside_tail B hz10 hz3 small
  rw [outside_eq_outside{w}] at ht
  exact ht

end UnitaryPerfectTail{w}

#print axioms UnitaryPerfectTail{w}.outside_tail
#print axioms UnitaryPerfectTail{w}.outside_tail_for_nine
"""
    header = f"""import Closure{w}
import ForcedProduct

/-! Outside-prime reciprocal estimate for repeated prime {w} in the nine-candidate branch. -/

namespace UnitaryPerfectCandidateBounds
def outside{w} (n z : ℕ) : Finset ℕ := Erdos1052ForcedProduct.outside b{w} n z {w}
end UnitaryPerfectCandidateBounds
"""
    pieces = [header]
    for name in TEMPLATES:
        source = (template/(name+".lean")).read_text(encoding="utf8")
        source = re.sub(r"^(?:import |#print axioms )[^\n]*\n", "", source, flags=re.M)
        for ns in ("UnitaryPerfectRankin","UnitaryPerfectExceptionalSlice","UnitaryPerfectPredecessors"):
            source = source.replace(ns,ns+str(w))
        source = source.replace("22531",str(w)).replace(f"root {w}=12",f"root {w}={isqrt(isqrt(w))}")
        source = re.sub(r"\b185\b","210",source)
        if name == "BranchTail22531":
            assert source.count("exact smooth_cutoff ") == 1
            source = source.replace("exact smooth_cutoff ", f"exact Erdos1052ForcedSmooth{w}.smooth_cutoff ")
        source = source.replace("/-!", "/-")
        pieces.append(f"section\n/- {name} -/\n"+source.strip()+"\nend")
    result = output/f"Analytic{w}.lean"
    result.write_text("\n\n".join([*pieces,public]),encoding="utf8",newline="\n")
