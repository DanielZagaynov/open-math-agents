# The simple prime sources of 167772161

In the six-candidate branch let the exceptional Fermat divisor be
$z=167772161$. Let $T$ denote the sum of $v_z(p+1)$ over the simple odd
prime divisors $p$ of $n$. The checked result gives

$$T+1=v_z(n),\qquad T\ge127.$$

Thus $T$ is one below a positive multiple of 128. A simple prime may supply
more than one copy. The result does not count 127 distinct primes.

Daniel's prior binary-index lemma (PR 141674) and the explicit failure of
the base-two Wieferich congruence give a single copy from the binary shift.
The component at 3967 supplies none: 3967 is a quadratic nonresidue modulo
$z$, $-1$ is a residue and its exponent is odd. The seed never supplies itself.

For each of the six choices of $w$, the congruence
$w^{z-1}\not\equiv1\pmod{z^2}$ is verified by modular squaring.
Suppose $z\mid w^e+1$ with $4\mid e$. If $z\mid e$, replace $e$ by $e/z$.
Fermat's theorem preserves the divisibility, the smaller exponent is still
a multiple of four, and the smaller shift divides the original one.
At the resulting exponent, coprime to $z$, the general Wieferich criterion
of @cubejod shows that $z^2$ does not divide the shift. Now
$(w^e+1)/(2z)$ is odd, is prime to 5 and is 2 modulo 3. One of its prime
divisors is 2 modulo 3 and different from $2,5,z$, contradicting the unique
exceptional prime in the branch. Consequently the $w$ shift supplies zero.
The unitary divisor product proves the equality for $T$.

The final theorem specializes directly to the six-candidate witness in
[the official reduction](https://github.com/lefttosolve2/open-math-agents/pull/147041).
The minimum of 127 uses the [checked seed exponent](https://github.com/DanielZagaynov/open-math-agents/blob/3e4dd037349ab31cde4d39636c3689d90a0a55ae/research/Erdos1052/nine-candidate-exclusions/fermat-seed-23/Seed23Repeat.lean).
The other inputs and authors are credited in the source. To replay the proof
use the pinned project, compile the canonical first reduction and
`Seed23Repeat.lean`, then compile `Seed23Donor.lean`.

## Further lower bound by finite enumeration

An additional mathematical consequence concerns a simple prime $p$ that
supplies $z$. Such a prime satisfies $p+1\ge 8896z$. The following short
argument has an independent integer check. It is not part of the Lean theorem.

Assume $p+1<8896z$. Then $v_z(p+1)=1$ because $z>8896$.
The other factors of $p+1$ divide $2n$. The known simple prime 5 is already
supplied by $19+1$. Also $p\equiv1\pmod 3$, since $p$ is larger than $z$
and all other odd primes in the 2 modulo 3 class are 5 and $z$.
It follows by reduction modulo 3 that $v_2(p+1)$ is even. In particular
$p+1=4zk$ with $k<2224$. Every odd prime divisor of $k$ divides $n$.
By the branch's small-prime list the only possibilities are
3, 5, 7, 19, 31, 223 and 607. The respective sources
$5+1,19+1,223+1,607+1,3967^{v_{3967}(n)}+1,19423+1$
already use the single copies of 3, 5, 7, 19, 31 and 607.
For 31 use $31\mid3967+1$ with the exponent odd.
Thus only 223 survives. It is simple, so
$k=4^a223^b$ for $b\in\{0,1\}$. There are eight such $k<2224$.
For each, $4zk-1$ is composite, contrary to primality.
Run `bounds.py` to verify all eight proper factors.
