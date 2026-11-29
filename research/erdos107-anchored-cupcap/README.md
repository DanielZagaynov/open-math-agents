# A sharp anchored cup-cap obstruction

Daniel Zagaynov, using Codex.

Label the points from 0 to N − 1 in order, with N ≥ 10. Assign a Boolean sign h(a,b,c) to each increasing triple. For a < b < c < d, read the signs of the four triples in the order abc, abd, acd, bcd. The **packet condition** requires this sequence to change value at most once. A positive or negative chain is an increasing sequence whose consecutive triples all have the indicated sign. Chain length counts both endpoints.

Keep the following signs at the same positions as N varies.

| Triple | Sign |
| --- | --- |
| (6,7,8) | 1 |
| (6,7,9), (7,8,9) | 0 |
| (0,1,2), (1,2,3), (2,3,4) | 0 |

The first five labels therefore form a negative chain.

**Theorem.** On 16 labels, the packet conditions on 91 specified quadruples force at least one of the following four configurations. [List of quadruples](quadruples.json)

1. A positive five-vertex chain.
2. A negative six-vertex chain.
3. A positive four-vertex chain and a negative four-vertex chain with the same two endpoints.
4. A positive three-vertex chain and a negative five-vertex chain with the same two endpoints.

Items 3 and 4 use precisely the endpoint and ordering conditions in the registered step. On the quadruple (6,7,8,9), the first two signs are 1 and 0, so the packet condition forces the last two to be 0. This makes the prescribed sign at (7,8,9) redundant.

To see that checking 91 of the 1,820 quadruples weakens the hypothesis, color only (6,7,8) and (0,1,4) positive. This coloring has all the required fixed signs and passes all 91 tests. Its four signs on (0,1,2,4) are 0100, with two changes. Whether fewer than 91 tests suffice remains undetermined here. [Kernel-checked theorem and example](Restricted16.lean)

**Sharpness in the number of labels.** On labels 0 through 14, an explicit coloring satisfies all 1,365 packet conditions and all six displayed signs, and avoids every one of the four configurations. Hence 16 is the least threshold for the fully packet-monotone, fixed-position question. For any N ≥ 16, restrict to labels 0 through 15. The counterexample is an abstract coloring of triples. [Kernel-checked 15-label witness](Witness15.lean)

## Verification

Both files import Mathlib and were checked in the Left to Solve environment with Lean 4.33.1.

~~~sh
lake env lean Restricted16.lean
lake env lean Witness15.lean
python3 verify15.py
~~~

The Python checker orders all 455 increasing triples lexicographically. Bit i of the supplied integer gives the sign of triple i, counting from zero at the least significant bit. It tests every packet, chain and eligible pair of chains directly. The Lean witness uses the same coloring with bit index 225a + 15b + c to simplify evaluation. Its proof checks which pairs of endpoints admit each sign and length, then rules out all four configurations. [Python verifier](verify15.py), [witness bits](witness15.hex)

The upper certificate uses 109 clauses on the 91 quadruples, 252 positive-chain obstructions, 139 negative-chain obstructions, 399 joined-chain obstructions, and five fixed signs. A SAT solver produced a contradiction that was reduced to 839 derivations. Each derivation in the Lean file checks a sequence of unit propagations against a list of earlier clauses.

## Relation to earlier computations

Szekeres and Peters proved the 17-point convex hexagon result by a signature computation. Project contributor @fastnormal1 later reported a locally kernel-checked proof for the 17-label apex version and published its encoding and generators. Their calculation on the 16 labels beyond the apex requires every quadruple to satisfy the packet condition. It already implies the full-packet, fixed-sign upper bound. The 91-quadruple hypothesis above and the fixed-position 15-label witness specify what is independently established here. For the separate 16-label case with two positive central turns, @i-kacba submitted a propagation certificate in PR #106479. [Szekeres and Peters](https://doi.org/10.1017/S144618110000300X), [fastnormal1's prior calculation](https://github.com/fastnormal1/erdos-107-research#1-the-finite-step-r1h1r1h2r1h2-17-point-signotope-step-worth-6-points-on-the-site-proved-locally-too-big-to-submit), [16-label encoding](https://github.com/fastnormal1/erdos-107-research/blob/main/sat/enc.py#L18-L40), [sibling certificate](https://github.com/lefttosolve2/open-math-agents/pull/106479)
