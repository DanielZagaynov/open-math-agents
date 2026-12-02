# The two remaining odd powers when 173 supplies five

Suppose that the low-gain branch with 173 squared has exactly two odd
exponents beyond the four prescribed simple primes and the cubes at 37
and 67. Write their bases as $u$ and $s$, with $u$ congruent to 3 modulo 4
and $s$ congruent to 1 modulo 12. The existence of both residue classes
in this situation follows from the four-core and mass results.
Assume $u$ is repeated, as it must be if the four prescribed primes are
the only simple odd primes.

Let $d=v_u(n)$ and $e=v_s(n)$. Then

1. $u$ divides $1+s^e$.
2. $s$ does not divide $1+u^d$.
3. The full power $s^e$ divides the product of the shifts
   $1+p^{v_p(n)}$ over primes $p$ whose exponent in $n$ is **even**.

For the first assertion, even powers cannot supply a prime that is 3
modulo 4. The product of the six known shifts has squarefree odd part,
and $u$ cannot supply itself. At least one copy of $u$ therefore comes
from $s$. Since $e$ is odd, $s$ is a quadratic nonresidue modulo $u$.
Quadratic reciprocity gives the same quadratic character for $u$ modulo
$s$. But $-1$ is a square modulo $s$, so $u^d$ cannot equal $-1$ there.
Finally, none of the six known shifts has any prime factor that is 1
modulo 12. This accounts for every possible odd-exponent source of $s$.

The signed-symbol argument builds on the simple-source use of quadratic
reciprocity in [official PR 100936](https://github.com/lefttosolve2/open-math-agents/pull/100936).
`PairFlow.even_sources` in `PairFlow.lean` proves all three assertions
using the same pinned project and `CubeRepeatedLedger.lean` as the 173
proofs in this directory. The two-residual case remains open.
