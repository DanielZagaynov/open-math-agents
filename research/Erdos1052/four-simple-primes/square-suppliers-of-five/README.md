# Possible square suppliers of five in Erdős 1052

Daniel Zagaynov, with OpenAI Codex.

Let `n` be a unitary perfect number in which 3, 5, 7 and 13 each have exponent one and 2 has exponent at least 24. Suppose the product of `1 + 1/q` over the other odd primes occurring at exponent one is at most `1 + 1/2,000,000`. Then some prime `r` occurs at exponent two, supplies 5 through `1 + r²`, and belongs to the following list of **13** primes. [Lean theorem and exact hypotheses](Suppliers13.lean)

```text
17 23 37 53 67 97 103 113 127 137 163 167 173
```

If 197 occurred at exponent two, valuation balance would force a loss of at least 23,564,000 units in the normalized product. An independent upper bound puts the loss strictly below that number. Each unit is one trillionth. Splitting on prime-power conditions at 37, 17, and 53 gives four cases. In each case, an integer-weighted sum of valuation inequalities gives the required lower bound. [Lean proof](Close197.lean) · [Analytic upper bound](Cost197.lean) · [Exact integer certificate](dual197-certificate.json)

Under the same hypotheses, at least **twelve distinct odd primes** have squares dividing `n`. For a supplier of 37 or larger, six forced repeated primes leave at most five further factors if the total is at most eleven. Bounding those five factors makes the normalized divisor sum strictly less than 2. For the suppliers 23 and 17 the proof also tracks the prime factors forced by each selected prime power. The remaining choices contradict the divisor sum, the available exponent of a prime, or the assumed count of repeated odd primes. [Twelve-repeat theorem](Twelve.lean) · [Suppliers other than 17](Supplier23Twelve.lean) · [Case analysis at 17](SeventeenPositiveTree.lean) · [Earlier eight-repeat theorem](Eight.lean)

If the square supplier is **173**, then **37 and 67 each occur to exponent exactly three**. The two forced cubes and the four simple core primes leave at least one more prime of odd exponent. When 3, 5, 7 and 13 are the only simple odd primes, this forces a third repeated odd prime of odd exponent. If the only remaining odd-exponent prime is a simple prime t, then 67,383,737,135,846 divides t + 1. The proof uses four exact valuation bounds and the full unitary divisor identity. [Theorem](CubeClose173.lean) · [Global parity argument](GlobalTwoSquares.lean) · [Required divisor](CubeSingleDonor.lean)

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

For an independent arithmetic check of the repeat-count decision tree, run the following command in Python with SymPy installed. It writes the per-supplier counts and verifies each branch using exact fractions.

```sh
python3 independent_repeat_audit.py repeat-search-11-17-197-p1000.json repeat-audit.json
```

Run `python3 audit_cubes.py` for the independent rational and integer verification of the four inequalities at 37 and 67.

If 173 supplies five and just one further odd-exponent component remains after the four core primes and the cubes at 37 and 67, every prime congruent to three modulo four satisfies an exact valuation identity. When the remaining component is repeated, its base is five modulo eight and its shift is divisible by an explicit 36-digit integer. [Proofs, numerical checks and finite local constructions](Repeated173.md)

**The singleton case at 173 is now excluded.** Besides 37 and 67, there are at least two further odd-exponent primes, one congruent to seven modulo twelve. When the simple odd primes are exactly the core, at least four repeated odd primes have odd exponent. All four-core solutions at binary exponent at least 24 also have an exterior odd-exponent source congruent to one modulo twelve. [Lean theorems and derivation](FourCoreExterior.md)

In the 173-square case, the further odd-exponent primes must include both residues one and seven modulo twelve. Eight forced inert squares impose an explicit lower bound on the product from split sources other than 37. [Complete case exclusion and bounds](Mass173.md)
