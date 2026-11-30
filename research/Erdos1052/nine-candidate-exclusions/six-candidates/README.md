# Six possibilities for the repeated prime in the Erdős 1052 branch

Daniel Zagaynov, with AI assistance · 30 November 2026

Under the nine-candidate hypotheses and $v_2(n)>64$, the third repeated odd prime $w$ belongs to

$$
\{15391,15619,16651,17029,17839,18121\}.
$$

The Lean theorem `Erdos1052SixCandidates.six_candidates` gives the exact hypotheses. It combines three exclusions. The cases $w=16519$ and $w=21031$ follow by bounding the whole finite product. The case $w=22531$ also uses incompatibilities between ordinary prime factors. [Combined theorem](SixCandidates.lean) · [22531 proof](../w22531/README.md)

For each of the two new cases, the checked seed bound gives $z\ge 10^7$. Classifying ordinary successors according to their factors gives an induction on the primes, with

$$
\sum_{p\,\mathrm{outside}}\frac1p\le\frac{185}{10^9}.
$$

Let $L_w$ be the list of possible ordinary primes obtained by closing the successor rules through $10^{12}$. The induction estimates are computed from these lists. In the final product, the outside primes and the repeated primes together contribute a factor of at most $1+190/10^9$. The product bound holds even when every ordinary prime in the list contributes.

| Repeated prime | Ordinary primes in $L_w$ | Induction step multiplied by $10^9$ | Guaranteed gap in the final bound, multiplied by $10^9$ |
| --- | ---: | ---: | ---: |
| 16519 | 179 | < 182.603 | > 1594 |
| 21031 | 184 | < 182.855 | > 488 |

The gap is $4196191/4194304-(1+190/10^9)\prod_{p\in L_w}(1+1/p)$. The strict inequality contradicts the unitary-perfect divisor identity. Lean evaluates the rational inequalities directly. [Finite closure certificates](../FiniteClosure.lean) · [Candidate lists](../NumericalBounds.lean)

## Replay

From this directory, with the project's pinned Lean 4.33.1 formal-conjectures checkout already built, run

```sh
python3 replay.py /path/to/formal-conjectures
```

The script verifies the SHA-256 digests of the 22 input Lean files, regenerates and checks the digests of 24 specialized modules, then compiles those files and the combined theorem in an empty temporary directory. Its final line reports the theorem's axioms as `propext`, `Classical.choice`, and `Quot.sound`. To inspect the generated Lean files separately, run `python3 specialize.py /path/to/output-directory`. [Source digests](source-hashes.json) · [Replay script](replay.py)
