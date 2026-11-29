# The prime 13 in the squarefree support

For an exact unitary-perfect balance with odd powerful core $3^7 139^2$, let $a$ be the exponent of 2 and let $S$ be the remaining squarefree prime support. Suppose $a\ge20$. Then $13\in S$ in each of three cases: $a$ is odd, $a\equiv4\pmod8$, or $a\equiv8\pmod{16}$. The Lean declaration `Erdos1052Core139.support_thirteen` has precisely these hypotheses and the original unitary-divisor-product equation. The auxiliary declaration `Core139.forces_thirteen` uses the equation after the known eight-prime cancellation. Both are in `Core139Thirteen.lean`.

Let $P=S\setminus\{5,19,23,137,151,547,4831,9661\}$. The known normalization gives

$$
(2^a+1)2^{21}\prod_{p\in P}(p+1)=2^{a+1}D\prod_{p\in P}p,
\qquad D=1{,}565{,}001=3^4 139^2 .
$$

Since $a\ge20$, the product of $(p+1)/p$ over $P$ is at least $D/1{,}048{,}577$. An odd prime outside $D$ dividing the left side must lie in $P$. Thus $17\mid2^a+1$ forces $17\in P$, and $257\mid2^a+1$ forces $257,43,11\in P$ through $257+1=6\cdot43$ and $43+1=4\cdot11$. Dividing out the entire known chain and its paid binary seed removes one or two factors of 3 from the right side.

| Exponent class | Binary seed | Primes removed from $P$ | Remaining odd factor | Required ratio on the remainder | Include/exclude splits | Terminal bounds |
|---|---:|---|---:|---:|---:|---:|
| odd | 3 | none | $3^3 139^2$ | $1565001/1048577$ | 49 | 50 |
| 4 modulo 8 | 17 | 17 | $3^2 139^2$ | $173889/123362$ | 58 | 59 |
| 8 modulo 16 | 257 | 257, 43, 11 | $3^2 139^2$ | $44689473/33554464$ | 25 | 26 |

Each tree assumes $13\notin P$. An internal node selects the least possible remaining prime and checks both its inclusion and its exclusion. Each terminal inequality uses the finite-support forest bound and its infinite Mersenne tail, so all larger primes are covered. The highest finite interval endpoint is 860. Arbitrary support cardinality is allowed.

The core normalization and eight-prime cancellation come from [Jakub Krčmář’s R9 reduction](https://github.com/lefttosolve2/open-math-agents/pull/47417) and the fixed-core support partition due to @ubuwaits. [Krčmář’s R10](https://github.com/lefttosolve2/open-math-agents/pull/49206) and [its height-two and height-three refinement](https://github.com/lefttosolve2/open-math-agents/pull/69354) restrict the shape of the exponent. This proof uses the same forest and Mersenne estimates as [the 7-and-11 certificate](https://github.com/DanielZagaynov/open-math-agents/commit/412789f0fd582078c14a1bf4fb1d197f4ac9e53f). The deduction of 13 uses the extra binary seed in each residue class and does not take 7 or 11 membership as an assumption.

The static gate was run using the upstream `tools/lint.py` on a temporary local step interface with the exact displayed theorem. This auxiliary statement has no independent registered project ID.

Lean 4.33.1 checked the entire source and both public declarations without diagnostics. Their only axioms are `propext`, `Classical.choice` and `Quot.sound`. The source digest and the two audit reports are recorded in `verification.json`.
