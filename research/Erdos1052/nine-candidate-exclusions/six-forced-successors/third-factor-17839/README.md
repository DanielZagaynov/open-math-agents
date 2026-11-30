# A third forced prime divisor when the repeated prime is 17,839

Daniel Zagaynov, with OpenAI Codex.

**Under the three-repeated-prime hypotheses of the six-candidate branch, $w=17839$ forces $142711=8w-1$ to divide $n$.** The preceding theorem forced $35677=2w-1$ and $71353=4w-3$ in the same case. The formal statement is `Erdos1052ExtraFactor.forced_142711`. [Theorem and hypotheses](ThirdFactor17839.lean) · [Earlier six-case result](https://github.com/DanielZagaynov/open-math-agents/tree/5ebbce1f9c5dc77b6294dc39571e2be9cf6fe870/research/Erdos1052/nine-candidate-exclusions/six-forced-successors)

Suppose $142711$ were absent. Each listed prime $p>17839$ congruent to 1 modulo 3 occurs with exponent one if it divides $n$. The unitary-perfect identity then gives $p+1\mid2n$. Consequently, if an odd prime $q\mid p+1$ is absent from $n$, then $p$ is absent too. Iterating this implication rules out 25 entries of the 180-prime list, including $142711$ itself. The previous bound on the outside-prime sum controls every factor outside that list. Even using every remaining entry, the resulting rational product falls below $4196191/4194304$ by more than $2812/10^9$. [Checked propagation and rational comparison](ThirdFactor17839.lean)

The proof uses @adammcarter’s unitary-perfect product reduction and the nine-candidate hypotheses of KevinBigham and the HOMIES BOARD. Dolcruz used the same three successor expressions for an existentially chosen prime in a branch with eight repeated odd primes. Reduction #112735 uses $8s-1$ as a node of a factor tree. This theorem proves the numerical divisibility implication in the specified three-prime branch. [Eight-prime reduction](https://github.com/lefttosolve2/open-math-agents/pull/61933) · [Factor-tree reduction](https://github.com/lefttosolve2/open-math-agents/pull/112735)

## Replay

From this directory, run the following command with Python 3.10 or later and a checked-out formal-conjectures project built with the pinned Lean 4.33.1 toolchain and Mathlib.

```sh
python3 replay.py /path/to/formal-conjectures
```

The replay verifies the previous signed package's source hashes, builds the dependencies for the 17,839 branch in a fresh directory, and checks the new theorem. A replay using cached modules checks the digests of both directly imported sources and their compiled Lean objects before compiling the addition. The two printed theorem reports use `propext`, `Classical.choice` and `Quot.sound`. [Replay script](replay.py) · [Source and binary hashes](source-hashes.json)
