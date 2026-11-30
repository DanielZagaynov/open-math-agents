# Exponents of the six remaining primes in an Erdős 1052 branch

Suppose a unitary-perfect number (n) satisfies the six-prime alternative in step H2 of PR #147041. The following integers must divide the exponent of (w) in (n). Each entry is a divisibility condition on a hypothetical solution. The full conjecture remains open. [Six-prime reduction](https://github.com/lefttosolve2/open-math-agents/pull/147041)

| Repeated prime (w) | Earlier divisor | Divisor proved here | Verification |
|---:|---:|---:|---|
| 15391 | 256 | 512 | Lean and a PARI primality certificate |
| 15619 | 256 | 512 | Lean |
| 16651 | 512 | 2048 | Lean |
| 17029 | 64 | 16384 | Lean |
| 17839 | 32 | 2048 | Lean |
| 18121 | 512 | 16384 | Lean |

KevinBigham and The HOMIES BOARD established the earlier divisors. `PriorBounds.lean` quotes their numerical certificates with attribution and verifies that their argument applies to the witnesses in this branch. Daniel Zagaynov, with OpenAI Codex, proves the increases in the table. [Earlier proof and contributor credits](https://github.com/lefttosolve2/open-math-agents/pull/110002)

## Why the exponents must be larger

Write (v) for the exponent of (w). If (v) is an odd multiple of (d), then (w^d+1) divides (w^v+1). Unitary perfection forces every odd prime factor of the latter into (n). In this branch exactly one eligible prime factor of (n) can be 2 modulo 3. Two coprime odd factors of (w^d+1), both congruent to 2 modulo 3 and both coprime to 5, contradict that constraint. A second obstruction uses a prime forced to occur with exponent one. Every odd prime dividing its successor must then also divide (n).

For instance, if the exponent of 15619 were an odd multiple of 256, then (999207862273) would divide (n) to the first power. Its successor is divisible by 2143, which the branch excludes. Applying the obstructions until the first unresolved power gives the divisors above. FactorDB records integer factors used for several calculations. The accompanying proofs verify their exact divisibility. [17029 at exponent 64](https://factordb.com/index.php?id=1100000001635902193) · [15619 at exponent 256](https://factordb.com/index.php?id=1100000001642009881) · [16651 at exponent 512](https://factordb.com/index.php?id=1100000001651506637) · [17839 at exponent 32](https://factordb.com/index.php?id=1100000001634970424)

## Reproduce the checks

`WitnessLifts.lean` proves the last five increases directly from the branch hypotheses. For 15391 the same file recovers the starting divisor 256. `LastCase.lean` proves the increase to 512 given the primality of (P=(15391^{256}+1)/2). A 135-step ECPP certificate verifies that premise independently. The check pins the first entry in the certificate to the exact 1,072-digit integer. The forced-successor chain from (P) passes through 23810517733 and 11905258867 and ends at the forbidden prime 1321. [FactorDB entry for (P)](https://factordb.com/index.php?id=1100000001747537866)

Run the following from this directory with the project's pinned Lean 4.33.1 environment and PARI/GP.

```sh
python3 replay.py /path/to/formal-conjectures /path/to/open-math-agents
gp -fq -s 256M verify-15391.gp
```

The SHA-256 digest of the ECPP certificate is `df5bff2293a70e77b6c73afeb0a3ffc1dd3bfb8fed66c8dc5f845c34e7bc5e86`.
