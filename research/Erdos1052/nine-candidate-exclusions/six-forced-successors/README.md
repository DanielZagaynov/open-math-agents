# Forced prime divisors in six cases of Erdős problem 1052

Daniel Zagaynov, with OpenAI Codex.

Suppose a unitary-perfect integer $n$ satisfies the hypotheses of the three-repeated-odd-prime branch stated in the Lean theorem. Write the repeated odd primes as $3967,z,w$ with $w$ among the six candidates below. Then **$2w-1$ divides $n$ in all six cases**. In five cases **$4w-3$ also divides $n$**. These eleven divisibility conclusions restrict the possible prime support of $n$. The full problem and the requested upper bound for the exponent of $2$ remain open. [Lean theorem and complete hypotheses](ForcedSuccessors.lean) · [Official six-candidate reduction](https://github.com/lefttosolve2/open-math-agents/pull/147041)

| $w$ | Forced divisor $2w-1$ | Additional forced divisor $4w-3$ |
| ---: | ---: | ---: |
| 15391 | 30781 | |
| 15619 | 31237 | 62473 |
| 16651 | 33301 | 66601 |
| 17029 | 34057 | 68113 |
| 17839 | 35677 | 71353 |
| 18121 | 36241 | 72481 |

## Proof

For each $w$, the proof computes a finite list $L_w$ covering the admissible prime successors below $10^{12}$ whose predecessors use only the listed ordinary primes and the powers of $3967$ and $w$. Across the six cases there are 3,058 possible odd parts and 10,164 eligible successors. Each entry is checked for membership in $L_w$ or has an explicit proper divisor certificate. [Finite verifier](FastCheck.lean) · [Certificate generator](closure_source.py)

Let $Q$ consist of the prime divisors outside $L_w$, the seven small odd primes, and $\{2,3967,w,z\}$. Splitting prime successors by their factorizations and inducting on their size gives $\sum_{p\in Q}1/p\le 210/10^9$. Combining this with the corrections for the repeated factors bounds the remaining multiplicative contribution by $1+215/10^9$. If a proposed divisor $s$ were absent, the unitary-perfect identity would require at least $4196191/4194304$ from this correction times $\prod_{q\in L_w\setminus\{s\}}(1+1/q)$. The checked rational product is strictly smaller in each of the eleven cases. [Exact rational inequalities](ForcingNumerics.lean) · [Product implication](ForcedProduct.lean)

The unitary divisor product reduction is due to @adammcarter. The nine-candidate hypotheses and earlier binary-seed analysis come from KevinBigham and the HOMIES BOARD. Their related work also screens possibilities using primality of $2w-1$. The three-class reciprocal estimate specializes the earlier 22531 argument by Daniel Zagaynov with OpenAI Codex. Dolcruz's reduction #61933 previously used the shapes $2s-1$, $4s-3$, and $8s-1$ in a branch with eight repeated odd primes and an existentially chosen $s$. The theorem here applies to the specified $w$ for a support containing three repeated odd primes. [Root reduction](../../../../reductions/Erdos1052.erdos_1052.R1.lean) · [Nine-candidate work](https://github.com/lefttosolve2/open-math-agents/pull/92981) · [Earlier primality screen](https://github.com/lefttosolve2/open-math-agents/pull/103880) · [Previous reciprocal estimate](../w22531/BranchTail22531.lean) · [Eight-prime result](https://github.com/lefttosolve2/open-math-agents/pull/61933)

## Replay

From this directory, run the following command with Python 3.10 or later and a built checkout of the project's pinned formal-conjectures repository with Lean 4.33.1 and its Mathlib dependencies.

```sh
python3 replay.py /path/to/formal-conjectures --jobs 2
```

The replay uses the shared proofs stored in this research branch. It checks their digests, generates all twelve branch modules, verifies their SHA-256 hashes and then compiles the supplied and generated Lean code in a new temporary directory. The final output names `Erdos1052ForcedSuccessors.forced_successors` and reports the axioms `propext`, `Classical.choice` and `Quot.sound`. [Replay script](replay.py) · [Source hashes](source-hashes.json)
