# A simple source outside the exceptional shift

In the six-candidate case with exceptional prime $z=167772161$, put
$e=v_z(n)$ and $M=(1+z^e)/2$. At least one simple odd prime $p$ dividing
$n$ has all the following properties.

- $v_z(p+1)$ is odd.
- $v_2(p+1)$ is even and positive, so $p$ is 3 modulo 4.
- $p$ does not divide $M$ or any shift arising from an even exponent.

Indeed, the incoming theorem gives a total of $e-1$ copies of $z$
over all simple odd shifts, an odd number. Choose a simple prime $p$
giving an odd contribution. Then $p+1$ is a multiple of $2z$,
so $p>z$. All such simple primes are 1 modulo 3. The factor 5
has already been supplied by the separate component $19+1$,
and its exponent in $n$ is one. Consequently 5 does not divide $p+1$.
Every prime of $p+1$ divides $2n$, and the only remaining ones
that are 2 modulo 3 are 2 and $z$. Comparing the factorization
of $p+1$ to its residue 2 modulo 3 gives

$$v_2(p+1)+v_z(p+1)\equiv1\pmod 2.$$

Thus $p$ is 3 modulo 4. Such a prime cannot divide one plus a square.
In particular a two-way transfer entirely through the factors of $M$
cannot account for the odd total. The component supplying $p$ must
come from 3967 or another simple odd prime. In the latter case its
base is at least $2p-1$. A new source higher in this chain can be
1 modulo 4, so this argument alone gives no infinite descent.

`Seed23External.external_supplier` proves the existence of the simple
prime, its residue 3 modulo 4, its odd contribution, and its exclusion
from $M$ in Lean. The possible sources in the last paragraph follow from
the usual square-residue obstruction modulo a prime that is 3 modulo 4.
