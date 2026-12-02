# Valuation flow across the exceptional root's whole tree

Let $z=167772161$ in the six-candidate case. Join a component $x$ to each
simple odd prime $q$ dividing its shift $1+x^{v_x(n)}$. Stop whenever a
repeated or binary component is reached. Write $D$ for the simple odd
vertices reachable from $z$. Then the following lower bounds hold on the
total $z$-adic valuation supplied by ordinary vertices **outside** $D$.

| $w$ | 15391 | 15619 | 16651 | 17029 | 17839 | 18121 |
|---|---:|---:|---:|---:|---:|---:|
| valuation outside $D$ | 9 | 13 | 5 | 5 | 13 | 8 |

These counts allow one supplier to contribute several copies. The distinction
from the earlier parity result is that a prime may lie in $D$ many steps below
the seed without dividing the seed's shift itself. A source outside $D$
traces upwards to the binary root, 3967, or $w$. Indeed every simple odd
vertex has a unique source by its valuation one in the unitary product.
At any simple-to-simple step, the odd recipient $q$ divides $p+1$ and
therefore $q\le(p+1)/2<p$. Thus the unique reverse path terminates.

## Cancellation and the four groups

Put $e=v_z(n)$, $V=\{z\}\cup D$. For $t=2,3967,w,z$ sum $v_t(1+x^{v_x(n)})$
over $x\in V$, naming the four results $B,c,d,h$. Every simple vertex reached
from the cut occurs in exactly one of its shifts and every such vertex lies
in $D$. Cancelling those simple primes from the product gives the exact equation

$$R=(1+z^{-e})\prod_{q\in D}(1+q^{-1})
 =\frac{2^B3967^cw^d}{z^{e-h}}.$$

This identity and the equivalence of membership of a simple recipient and
its unique supplier are proved by the pinned Lean modules
[RootedCut.lean](RootedCut.lean) and [UnitaryCut.lean](UnitaryCut.lean).
The pre-existing incoming valuation theorem places one copy at the binary
component and all $e-1$ others at the successors of simple primes.
Thus the desired outside valuation is $e-h-1$.

The following four disjoint sets are made of mandatory simple primes, with
all members of each set having the same membership status in $D$:

1. $3,5,19,607,19423$ since $5+1=2\cdot3$, $19+1=4\cdot5$,
   $607+1=32\cdot19$, $19423+1=32\cdot607$.
2. $7,223$ since $223+1=32\cdot7$.
3. $8191,16381$ since $16381+1=2\cdot8191$.
4. $7933$ alone. Its shift is $2\cdot3967$, so selecting this group
   entails $c\ge1$.

The mandatory simple prime 31 is always outside $D$. Its unique source is
3967, since $31\mid3968$ and $v_{3967}(n)$ is odd. Let $H$ consist of 31
and all four groups, and let $I$ be the union of the groups selected by
$D$. Write $g(A)=\prod_{p\in A}(1+1/p)$. The global Euler product is 2,
so

$$g(I)<R<\frac{2g(I)}{g(H)}.$$

For the lower strict inequality use the positive contribution of $z$.
For the upper strict inequality use the binary component, which belongs
neither to $V$ nor to the omitted mandatory simple primes. Additionally
$B\ge1+\sum_{p\in I}v_2(p+1)$ because the shift at $z$ is even.
These inputs need no small-prime cutoff or the later six-case closure estimates.

## Exact finite check

For each mask specifying $I$ and each proposed value $j=e-h$, the integer
$2^B3967^cw^d$ must be strictly between $z^j g(I)$ and
$2z^j g(I)/g(H)$. The constraints above make the search finite.
`ledger.py` scans the two odd exponents and locates the sole binary exponent
which can enter $(z^j,2z^j)$. Use its `extra=False` rows for the table.
`independent.py` scans binary exponents and powers of 3967 and locates
the admissible powers of $w$ by integer binary search. Both programs use
integer inequalities or rational arithmetic. In each row both exclude all
smaller positive $j$ and find a surviving tuple at the stated first $j$.
A surviving tuple satisfies these constraints and need not arise from an
actual number. The uniform bound on the binary exponent is still open.

[CutNumerics.lean](CutNumerics.lean) independently checks the exclusions
in Lean by modular-free integer arithmetic. [CutGroups.lean](CutGroups.lean)
proves the group memberships. [CutAccounting.lean](CutAccounting.lean)
connects their exact rational weights to the numerical intervals.
[Seed23Forest.lean](Seed23Forest.lean) applies the results directly to
the six-candidate witness. [Seed23Outside.lean](Seed23Outside.lean)
returns the lower bound on the sum over the actual outside simple primes.

## Prior work

@steven-khimba gives this whole-forest cancellation as equation (1) for a
general repeated origin. His transfer accounting also identifies the deficit
as the sum of incoming contributions from other origins. The modules here
formalize the identity in Lean and apply the four mandatory groups to this
six-candidate case. [Compressed supplier identities](https://github.com/steven-khimba/open-math-agents/blob/fc9cd867888def91300d87a9f4b55224d3d034b6/research/erdos1052/erdos1052-compressed-suppliers.md)
· [Return and transfer estimates](https://github.com/steven-khimba/open-math-agents/blob/fc9cd867888def91300d87a9f4b55224d3d034b6/research/erdos1052/handoff-2026-12-02-general-transfer.md)

Hargrave's forced prime forests and simple-parent uniqueness are used in
the definition of this cut. His peeling theorems bound the Euler weight of
sets of ancestors. The present table uses the entire descendant set of a
specified root and the number of copies supplied from outside that set.
[Hargrave, version 6](https://zenodo.org/records/24734755)

The unitary product and the six-case hypotheses are from the project,
including KevinBigham and The HOMIES BOARD's nine-candidate reduction.
The count of ordinary copies uses Daniel's previous 167772161 result.
[Nine-candidate reduction](https://github.com/lefttosolve2/open-math-agents/pull/110002)
· [Six-candidate reduction](https://github.com/lefttosolve2/open-math-agents/pull/147041)
· [Incoming valuation proof](https://github.com/DanielZagaynov/open-math-agents/blob/6bf976172ec145f37dc1b6f2b59c7f59e8d0d1d0/research/Erdos1052/nine-candidate-exclusions/fermat-seed-23/Seed23Donor.lean)
