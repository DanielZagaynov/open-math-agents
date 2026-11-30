"""Construct finite divisibility certificates for each branch using its exact list."""
from math import isqrt
from pathlib import Path
import re

BASES = (15391,15619,16651,17029,17839,18121)
DRAINED = {3,5,7,19,31,607,8191}
CUTOFF = 10**12


def trial_primes():
    limit = isqrt(CUTOFF)
    sieve = bytearray([1]) * (limit+1)
    sieve[:2] = bytes(2)
    for d in range(2,isqrt(limit)+1):
        if sieve[d]:
            sieve[d*d::d] = bytes((limit-d*d)//d+1)
    return [p for p in range(limit+1) if sieve[p]]


def concrete_closure(w, nodes, template, output):
    from witnesses import gauntlet, smooth_certificate

    if nodes != sorted(set(nodes)):
        raise ValueError("Invalid finite list for w="+str(w))
    ys = [3967**i*w**j for i in range(4) for j in range(4)
          if 2*3967**i*w**j <= CUTOFF+1]
    for p in [223]+[q for q in nodes if q not in DRAINED]:
        ys += [y*p for y in ys if 2*y*p <= CUTOFF+1]
    eligible = {q for y in ys for i in range(41)
                if 2224 <= (q := 2**(i+1)*y-1) <= CUTOFF and q%3 == 1 and q not in {3967,w}}
    ps = trial_primes()
    divisors = sorted({next(p for p in ps if q%p == 0 and p<q) for q in eligible-set(nodes)})
    alias = (f"namespace UnitaryPerfectCandidateBounds\n"
             f"abbrev b{w} := Erdos1052ForcedNumerics.L{w}\nend UnitaryPerfectCandidateBounds\n")
    kernel = (Path(__file__).resolve().parent/"FastCheck.lean").read_text(encoding="utf8")
    source = ("import FiniteClosure\nimport ForcingNumerics\n\n" + alias + "\n" +kernel+"\n"
              +gauntlet(w,nodes,divisors)+"\n"
              +f"#print axioms UnitaryPerfectCandidateBounds.eligiblePrime{w}\n\n"
              +smooth_certificate(w,template))
    (output/f"Closure{w}.lean").write_text(source,encoding="utf8",newline="\n")


def make(template, output):
    from witnesses import analytic_certificate

    text = (Path(__file__).resolve().parent/"ForcingNumerics.lean").read_text(encoding="utf8")
    for w in BASES:
        match = re.search(r"^def L"+str(w)+r" : List ℕ :=\s*\[([^\]]+)\]",text,re.M)
        nodes = [int(p) for p in match[1].split(",")]
        concrete_closure(w,nodes,template,output)
        analytic_certificate(w,template,output)
