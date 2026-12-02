# How large a simple supplier must be

In the six-candidate branch with exceptional prime 167772161, every simple
prime divisor $p$ that supplies this prime satisfies

$$p+1\ge1{,}492{,}501{,}144{,}256.$$

[Seed23DonorFloor.lean](Seed23DonorFloor.lean) proves the inequality from
the public six-candidate hypotheses. The proof writes $p+1=167772161m$.
Below the stated cutoff, $m<8896$. Every odd prime factor of $m$ below
2224 must occur on the branch's small-prime list. Of these, only 223
can appear, since the other six primes already have suppliers. If an odd
prime $r\ge2224$ divides $m$, then $m=2r$ and $r$ is 1 modulo 3.
This would make $p$ divisible by 3. Therefore $m=2^i223^j$ with
$i<14$ and $j<2$. For every size-eligible pair, the Lean kernel checks
a proper divisor of $167772161m-1$.

At least one simple supplier has odd multiplicity at 167772161. Its
successor has even positive 2-adic valuation and the supplier itself is
3 modulo 4. [Seed23External.lean](Seed23External.lean) gives the Lean proof.
The argument and its implications for further suppliers are also explained
in [parity-escape.md](parity-escape.md).

The earlier incoming and outgoing results are in [README.md](README.md).
All these results apply to a conditional branch of Erdős #1052.
