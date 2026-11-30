# Exponents of the six remaining primes in an Erdős 1052 branch

Suppose a unitary-perfect number $n$ satisfies the hypotheses of the six-prime step H2 in PR #147041. If $w$ is the repeated prime in its witness, then **512 divides the exponent of $w$ in $n$**. For four of the six values of $w$, the branch forces a larger divisor. The uniform upper bound on the exponent of 2 requested by H2 remains open. [Formal statement of H2](https://github.com/lefttosolve2/open-math-agents/pull/147041)

| Repeated prime $w$ | Earlier divisor of its exponent | Divisor proved here | Verification |
|---:|---:|---:|---|
| 15391 | 256 | 512 | Lean kernel |
| 15619 | 256 | 512 | Lean kernel |
| 16651 | 512 | 2048 | Lean kernel |
| 17029 | 64 | 16384 | Lean kernel |
| 17839 | 32 | 2048 | Lean kernel |
| 18121 | 512 | 16384 | Lean kernel |

KevinBigham and The HOMIES BOARD established the earlier divisors. `PriorBounds.lean` carries their numerical certificates and verifies that their argument applies to the H2 witnesses. Daniel Zagaynov, with OpenAI Codex, proved the increases in the third column. The theorems `all_six` and `common_512` give the individual divisors and their common consequence. [Earlier proof and contributor credits](https://github.com/lefttosolve2/open-math-agents/pull/110002) · [Final Lean theorems](FullExponents.lean)

## Two sharper divisibility bounds

For the same witnesses, **131072 divides the exponent of 17029** and **4194304 divides the exponent of 18121**. The theorem `Erdos1052FurtherLifts.two_exponents` derives both directly from the complete nine-candidate hypotheses restricted to the six-prime branch. Daniel Zagaynov with OpenAI Codex extended the two 16384 divisors established above. [Lean proof](FurtherExponents.lean)

At the first new level, `17006593` divides `17029^16384 + 1` and its successor is divisible by `11`. For `18121`, the corresponding factor is `3735553`, whose successor is divisible by `113`. Both suppliers would occur with exponent one. The branch excludes `11` and `113`, ruling out an odd multiple of 16384 in each case. Further levels use the same successor argument or two coprime factors that are both 2 modulo 3. Repeated modular squaring certifies the factors and the coprimality of their complements at every level.

## Why the exponents must be larger

Write $v$ for the exponent of $w$. If $v$ is an odd multiple of $d$, then $w^d+1$ divides $w^v+1$. Unitary perfection forces every odd prime factor of the latter into $n$. Apart from 5, at most one odd prime factor of $n$ can be 2 modulo 3 in this branch. Two coprime odd factors of $w^d+1$ that are each 2 modulo 3 and coprime to 5 contradict that constraint. A second obstruction uses a prime forced to occur with exponent one. Every odd prime dividing its successor must then also divide $n$.

For instance, if the exponent of 15619 were an odd multiple of 256, then 999207862273 would divide $n$ to the first power. Its successor is divisible by 2143, which the branch excludes. The Lean proofs check the required divisibilities. FactorDB lists factors used in several of the calculations. [17029 at exponent 64](https://factordb.com/index.php?id=1100000001635902193) · [15619 at exponent 256](https://factordb.com/index.php?id=1100000001642009881) · [16651 at exponent 512](https://factordb.com/index.php?id=1100000001651506637) · [17839 at exponent 32](https://factordb.com/index.php?id=1100000001634970424)

## The 1,072-digit prime in the 15391 case

For $w=15391$, let $P=(15391^{256}+1)/2$. If the exponent of $w$ were an odd multiple of 256, primality of $P$ would force $P$ into $n$. The ensuing chain of forced divisors passes through 23810517733 and 11905258867 and ends at the forbidden prime 1321. This excludes that multiple and gives the divisor 512. [Forced divisors](LastCase.lean) · [FactorDB entry for $P$](https://factordb.com/index.php?id=1100000001747537866)

Lean proves that $P$ is prime. Let $F$ be the specified 338-digit divisor of $P-1$. For every prime divisor $q$ of $P$, modular witnesses exhibit elements of each of 30 specified prime-power orders modulo $q$. Consequently their least common multiple $F$ divides $q-1$. A prime divisor can therefore be written $q=1+Fx$. [Constants](Constants.lean) · [Primality of the factors of $F$](PockPrimes.lean) · [Order certificates](PockOrders.lean)

If $P$ were composite, its least prime divisor would satisfy $q^2\le P$. Three explicit integer polynomials exclude all corresponding values of $x$, using ten subintervals. For each subinterval, the construction forces a power of $q$ to divide the polynomial value, while an absolute-value bound makes that value smaller than the same power. The value would have to vanish, which a small modular calculation excludes. [Polynomial certificates](Obstruction.lean) · [Primality theorem](FullExponents.lean)

## Reproduce the checks

Run these commands from this directory. The Lean replay uses a fresh directory and recompiles the parent reduction and every local module. It requires the project's pinned Lean 4.33.1 environment with its Mathlib cache. The polynomial verifier uses only the Python standard library.

```sh
python3 replay.py /path/to/formal-conjectures /path/to/open-math-agents
python3 verify_bands.py
```

An independent PARI/GP check verifies a 135-step elliptic-curve primality certificate for the same $P$. This check is optional for the Lean proof.

```sh
gp -fq -s 256M verify-15391.gp
```

The SHA-256 digest of the ECPP certificate is `df5bff2293a70e77b6c73afeb0a3ffc1dd3bfb8fed66c8dc5f845c34e7bc5e86`.
