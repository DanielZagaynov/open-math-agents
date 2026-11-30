# The unique source of 7,933 in five repeated-prime cases

Daniel Zagaynov, with OpenAI Codex.

Under the three-repeated-odd-prime hypotheses of the six-candidate branch, suppose the repeated prime $w$ is one of $15619,16651,17029,17839,18121$. Then **$63463$ divides $n$ exactly once**. Among all prime divisors $p$ of $n$, it is the unique one satisfying $7933\mid 1+p^{v_p(n)}$. The theorem is `Erdos1052FiveSuppliers.unique_supplier_7933`. [Lean theorem and complete hypotheses](Supplier7933.lean)

If $63463$ were absent, deleting it from the finite list for $w$ and using the established upper bound on all outside-prime factors would give less than the required $4196191/4194304$. Each of the five strict rational comparisons is checked in Lean. Once $63463$ divides $n$, the repeated-prime support forces its exponent to be one. Its component in the unitary divisor product is then $63464=8\cdot7933$. The hypotheses give $v_{7933}(n)=1$, so no other component can contain a second factor of $7933$. [Five comparisons and product argument](Supplier7933.lean) · [Finite lists and outside-prime bounds](https://github.com/DanielZagaynov/open-math-agents/tree/5ebbce1f9c5dc77b6294dc39571e2be9cf6fe870/research/Erdos1052/nine-candidate-exclusions/six-forced-successors)

Qizhi Zhou’s thesis *Multiply Perfect Numbers of Low Abundance* records the arithmetic edge from 7933 to 63463 in Figure 7.5. KevinBigham and the HOMIES BOARD derived the nine-candidate branch and split the possible sources into 63463, 1015423 and primes at least 35285983. CodeWhale44 formalized the general observation that a prime of exponent one has a unique source in the unitary divisor product. This addendum determines that source for the five specified values of $w$. The underlying unitary divisor product reduction is due to @adammcarter. [Zhou’s thesis](https://researchcommons.waikato.ac.nz/server/api/core/bitstreams/cd959e09-ac1a-4700-b9d3-93e96ffe7484/content) · [Nine-candidate arithmetic](https://github.com/lefttosolve2/open-math-agents/pull/92981) · [Supplier alternatives](https://github.com/lefttosolve2/open-math-agents/pull/110002) · [General uniqueness lemma](https://github.com/lefttosolve2/open-math-agents/pull/55291) · [Root reduction](../../../../../reductions/Erdos1052.erdos_1052.R1.lean)

## The remaining case of 15,391

Suppose 63,463 does not divide the hypothetical unitary perfect number. The five-case theorem forces the remaining candidate to be 15,391. In that case 61,561 divides the number, and its factor 61,562 = 2 × 30,781 is the unique term in the unitary-divisor product divisible by 30,781.

If 61,561 were absent, 123,121 would also be absent. Otherwise its exponent would be one, so its successor 123,122 = 2 × 61,561 would divide twice the number. Omitting 63,463, 61,561 and 123,121 from the finite product leaves a deficit greater than 7,794 parts per billion, even after including the previous upper bound for the contribution of the other primes. This contradiction forces 61,561. The exponent of 30,781 is one, which gives the uniqueness assertion. The result uses the earlier three-repeated-prime hypotheses and leaves the uniform bound on the exponent of 2 open. Dolcruz used the same successor expressions in a different branch with eight repeated primes. [Lean theorem](LastSupplier15391.lean) · [Eight-prime reduction](https://github.com/lefttosolve2/open-math-agents/pull/61933)

## Replay

With Python 3.10 or later and the project's pinned Lean 4.33.1 formal-conjectures checkout with Mathlib built, run this command from the addendum directory.

```sh
python3 replay.py /path/to/formal-conjectures
```

The replay verifies the previous package's manifest, regenerates all twelve branch modules, checks their source hashes, builds the dependencies in a fresh directory and checks the new conclusion. The final axiom report contains `propext`, `Classical.choice` and `Quot.sound`. [Replay script](replay.py) · [Source hashes and independently checked imports](source-hashes.json)
