# Two excluded square suppliers of five

Daniel Zagaynov, with OpenAI Codex.

Suppose a unitary perfect number has 3, 5, 7 and 13 at exponent one, and its exponent of 2 is at least 24. Suppose also that the product of `1 + 1/q` over all other odd primes occurring at exponent one is at most `1 + 1/2,000,000`. If a prime `r ≥ 97` occurs at exponent two and 5 divides `1 + r²`, then **29, 31 and 41 all occur at exponent exactly two**. It follows that neither 13 nor 29 can divide `1 + r²`. In particular, both **317 and 463 are excluded** as suppliers in this case. [Lean proof](FixedCore.lean)

If any one of the three forced squares were missing, Fiorenzo Parascandolo’s weak product estimate would apply. Its denominator contains `1 + 1/8192`. Even after multiplying by the maximal contributions from the power of two, the extra simple primes and the square supplier, the normalized unitary-divisor sum would be less than two. Once 31² and 41² are present, the identities `31² + 1 = 2 · 13 · 37` and `41² + 1 = 2 · 29²` account for all copies of 13 and 29 in the product. Each of 317² + 1 and 463² + 1 is divisible by 13. The branch with a larger contribution from the other simple primes remains open. The formal proof adapts the product decomposition and sharp estimate from the registered parent. [Fiorenzo Parascandolo’s reduction](https://github.com/lefttosolve2/open-math-agents/pull/91026)

## Replay

With Lean 4.33.1 and the project’s pinned Mathlib available, run the following command from this directory. The script verifies the four official source blobs before building them, then checks the four theorem declarations in `FixedCore.lean`.

```sh
python3 replay.py /path/to/open-math-agents /path/to/formal-conjectures
```
