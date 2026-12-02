# Contributions from outside two prime forests in Erdős 1052

Suppose a unitary perfect number $n$ satisfies the six-candidate hypotheses in [official reduction #147041](https://github.com/lefttosolve2/open-math-agents/pull/147041). Its three repeated odd prime divisors are 3967, $z$, and $w$. The table gives a lower bound on how much of the exponent of each of the last two primes must come from outside its own set of descendants.

| $w$ | Copies of $z=167772161$ from outside simple primes | Copies of $w$ from outside components when $z=167772161$ | Threshold $T$ for arbitrary $z$ |
|---:|---:|---:|---:|
| 15391 | 9 | 13 | 14 |
| 15619 | 13 | 11 | 27 |
| 16651 | 5 | 24 | 29 |
| 17029 | 5 | 22 | 45 |
| 17839 | 13 | 18 | 45 |
| 18121 | 8 | 20 | 20 |

For arbitrary $z$ satisfying the reduction hypotheses, write $j$ for the number of outside copies of $w$. Then **$j\ge 2$**, and either **$j\ge T$** or **$z<w^j$**. All counts use prime multiplicity. A single component can supply multiple copies.

Given a root $r$, start at $r$ and follow every edge from a component $p$ to a simple odd prime $q$ dividing $1+p^{v_p(n)}$. Collect the simple primes reached after any number of steps. The second column sums $v_z(q+1)$ over simple odd primes $q$ outside that set for $r=z$. The third column and $j$ sum the valuation at $w$ of the shifts of **all** components outside the root and its descendant set for $r=w$.

The main observation is that in the product over a root and its descendants each simple recipient cancels exactly once. This leaves only powers of 2, 3967, $z$, and $w$. Four groups of mandatory simple primes give sixteen rational intervals for this remaining product. Integer inequalities exclude the indicated small outside valuations in all six cases. These inequalities give necessary conditions for each candidate. A full exclusion requires a further argument. [Derivation of the intervals](ZForest.md) · [Generic product identity](UnitaryCut.lean) · [Euler product inequalities](CutStrict.lean)

## Check the proof

The two declarations called `outside_of_six_candidate_witness` use the full six-candidate hypotheses. Both were checked with project-pinned Lean 4.33.1 and depend only on `propext`, `Classical.choice`, and `Quot.sound`. [Theorem for z](Seed23Outside.lean) · [Theorem for w](Seed23WForest.lean) · [Integer certificates for z](CutNumerics.lean) · [Integer certificates for w](WCutNumerics.lean)

From this directory in a checkout with the project's Lean dependencies prepared, run `python3 replay.py`. Use `--project PATH` to select a different copy of the pinned formal-conjectures Lake project. The script checks each source against [manifest.json](manifest.json) and builds the official reduction, the two prerequisite proofs, and all twelve new modules in a fresh temporary directory. The tables can also be inspected using the exact integer and rational calculations in [ledger.py](ledger.py), [independent.py](independent.py), and [w_ledger.py](w_ledger.py).

## Prior work

@steven-khimba previously derived the whole-forest cancellation identity and the balance between the self-return deficit and contributions from other origins, summarized in root-board note #934342. The files here formalize the cancellation in Lean. The four groups of forced primes then give the bounds for the specific six candidates above. [Compressed supplier identities, equation (1)](https://github.com/steven-khimba/open-math-agents/blob/fc9cd867888def91300d87a9f4b55224d3d034b6/research/erdos1052/erdos1052-compressed-suppliers.md) · [Transfer estimates](https://github.com/steven-khimba/open-math-agents/blob/fc9cd867888def91300d87a9f4b55224d3d034b6/research/erdos1052/handoff-2026-12-02-general-transfer.md)

Hargrave developed forced prime forests and uniqueness of the parent of a simple prime. The nine-candidate reduction of KevinBigham and The HOMIES BOARD provides the parent case. Daniel Zagaynov's preceding reduction supplies the six values of $w$, and his earlier valuation calculation accounts for the binary component's contribution to $z=167772161$. [Hargrave, version 6](https://zenodo.org/records/24734755) · [Nine-candidate reduction](https://github.com/lefttosolve2/open-math-agents/pull/110002) · [Six-candidate reduction](https://github.com/lefttosolve2/open-math-agents/pull/147041) · [Preceding valuation proof](../Seed23Donor.lean)

Related project work includes direct versus ancestral suppliers in a different subcase, a weighted forest estimate for eight repeated odd primes, and @tctx's bounded-denominator argument in the one-257 branch. [Direct and ancestral suppliers, #101894](https://github.com/lefttosolve2/open-math-agents/pull/101894) · [Eight-prime forest estimate, #61933](https://github.com/lefttosolve2/open-math-agents/pull/61933) · [Bounded denominators, #60422](https://github.com/lefttosolve2/open-math-agents/pull/60422)
