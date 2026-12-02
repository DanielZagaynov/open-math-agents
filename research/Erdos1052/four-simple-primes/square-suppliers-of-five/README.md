# Possible square suppliers of five in Erdős 1052

Daniel Zagaynov, with OpenAI Codex.

Let `n` be a unitary perfect number in which 3, 5, 7 and 13 each have exponent one and 2 has exponent at least 24. Suppose the product of `1 + 1/q` over the other odd primes occurring at exponent one is at most `1 + 1/2,000,000`. Then some prime `r` occurs at exponent two, supplies 5 through `1 + r²`, and belongs to the following list of **13** primes. [Lean theorem and exact hypotheses](Suppliers13.lean)

```text
17 23 37 53 67 97 103 113 127 137 163 167 173
```

If 197 occurred at exponent two, valuation balance would force a loss of at least 23,564,000 units in the normalized product. An independent upper bound puts the loss strictly below that number. Each unit is one trillionth. Splitting on prime-power conditions at 37, 17, and 53 gives four cases. In each case, an integer-weighted sum of valuation inequalities gives the required lower bound. [Lean proof](Close197.lean) · [Analytic upper bound](Cost197.lean) · [Exact integer certificate](dual197-certificate.json)

Under the same hypotheses, at least **eight distinct odd primes** have squares dividing `n`. The proof first forces 11² and a repeated divisor of its successor. A bound of seven repeated odd primes leaves too few additional factors for the normalized unitary divisor sum to reach 2 in each remaining case. [Lean theorem](Eight.lean) · [Product estimates](EightCases.lean) · [Preliminary bound](Seven.lean)

The upper bound on the supplier is 222. Square factors in the tail of the Euler product can occupy only four residue classes modulo 30. A separate comparison at 17 and 37 accounts for prime powers whose successors have already supplied all the available copies of these primes. Combining these bounds eliminates eleven further entries from the intermediate list of 25. [Residue-class bound](SieveTail.lean) · [Euler product estimate](RefinedEnvelope.lean) · [Proof of the cutoff](SaturationRefined.lean) · [Intermediate list of 25](LowGain.lean)

The official reduction supplied an initial list of 38. Three disjoint groups of prime powers each force a loss in the Euler product. Their combined effect bounds the supplier by 393 and excludes seven entries. Six further bases at or below 393 fail the valuation tests below. [Proof of the cutoff](Triple.lean) · [Initial reduction #150900](https://github.com/lefttosolve2/open-math-agents/pull/150900) · [Fiorenzo Parascandolo's Euler-product estimate](https://github.com/lefttosolve2/open-math-agents/pull/91026)

| Condition on the supplier | Powers forced in n | Consequence |
| --- | --- | --- |
| r ≥ 32 | If 13 divides the successor of r², the favorable power 31² must be absent | The resulting loss exceeds the available margin, excluding 47, 73 and 83. [Proof](Early13.lean) |
| r ≥ 97 | 29², 31², 41² | Neither 13 nor 29 divides 1 + r². This excludes 317 and 463. [Proof](FixedCore.lean) |
| r ≥ 293 | 17⁴, 89², 149², 251² | The successors of the last three powers already supply four copies of 17. This excludes 353, 463 and 523. [Proof](NoSeventeen.lean) |
| r ≥ 330 | 401² and 419² in addition to 41² | The two successors already supply both copies of 41. This excludes 337. [Proof](FortyOne.lean) |
| r ≥ 390 | 37³, 179² and 401² in addition to 31² | The successors of 31², 179² and 401² supply all three copies of 37. This excludes 487. [Proof](ThirtySeven.lean) |

The case where the other simple primes contribute more than the threshold remains open. The main Erdős problem asks whether there are finitely many unitary perfect numbers.

## Replay

With Lean 4.33.1 and the project's pinned Mathlib available, run this from the directory containing the proof files. The script verifies the Git blobs of the four official reductions, rebuilds them, and compiles all research modules, including the classification and the bound on the number of repeated odd primes.

```sh
python3 replay.py /path/to/open-math-agents /path/to/formal-conjectures
```

The finite valuation certificate also has an independent Python replay using exact arithmetic.

```sh
python3 replay_197_certificate.py
```
