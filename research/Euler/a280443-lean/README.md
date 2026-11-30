# Prime divisibility of A280443

Daniel Zagaynov, with OpenAI Codex.

For each prime in the table, the Lean theorem `eight_progressions` determines **every** positive index where the prime divides A280443 once it lies within the factorial cutoff $p\le 2n$. For example, 11 divides the term exactly when $n\equiv 2\pmod 5$ in that range. This verifies the eight progressions observed by Meijer and Abate from the defining rational recurrences. [Original OEIS entry](https://oeis.org/A280443) · [Derivation and table](https://github.com/DanielZagaynov/open-math-agents/tree/529763b8c24f1411ea08ca5618938a1c8cb29222/research/Euler/a280443-residues)

| Prime $p$ | Period used | Residue of $n$ |
|---:|---:|---:|
| 11 | 5 | 2 |
| 17 | 8 | 5 |
| 23 | 11 | 4 |
| 43 | 21 | 7 |
| 73 | 36 | 5 |
| 83 | 41 | 24 |
| 89 | 44 | 16 |
| 101 | 50 | 8 |

The theorem `sequence_avoids_all_finite_prime_families` proves that every finite list of primes misses arbitrarily late terms. One can choose an index congruent to 1 modulo each odd prime's period $(p-1)/2$. At this index the numerator is nonzero modulo each of those primes because the first coefficient is $1/2$. For the prime 2, the coefficient recurrence shows that $2^n n! c_n$ is always an odd integer, so 2 is absent from every reduced numerator. Whether every sufficiently late term has *some* prime divisor remains open.

For every positive index $n$, the sequence term and the reduced numerator of its defining coefficient $c_n$ are both coprime to the denominator of the Bernoulli number $B_{2n}$. The theorem `prime_avoids_period_multiples` proves that an odd prime $p$ divides neither integer whenever $(p-1)/2$ divides $n$. For $p$ congruent to 1 modulo 4, the proof uses a quadratic character sum to rule out both signs of 1 for the relevant central binomial coefficient modulo $p$. Applying the von Staudt–Clausen theorem and the parity result gives `coprime_bernoulli_den`.

The proof imports the general odd-prime coefficient criterion on this branch. It bounds the numerator polynomial's degree, proves the coefficient recurrence after one period, and checks the finite residue tables in Lean. [General coefficient criterion](https://github.com/DanielZagaynov/open-math-agents/blob/2b77dde0aa5b35d93df3808aef7d76a41293352f/proofs/oeis-a280443.R1.H1.lean)

## Replay

From this branch, run the following command with the project's prebuilt formal-conjectures checkout. The script compiles the statement, reduction, first-step proof, and corollaries into a temporary directory and prints the axiom reports for the final theorems.

```sh
python3 research/Euler/a280443-lean/replay.py /path/to/formal-conjectures
```
