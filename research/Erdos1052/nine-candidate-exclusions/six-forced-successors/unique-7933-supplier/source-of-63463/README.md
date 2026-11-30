# Which prime supplies 63,463 in the six-candidate branch?

Daniel Zagaynov, with OpenAI Codex.

Let $n$ satisfy the six-candidate hypotheses for Erdős problem 1052. For five of the six values of the repeated prime $w$, there is a prime $p$ dividing $n$ exactly once for which $63{,}463\mid p+1$. Every such source satisfies $p\ge 2{,}161{,}422{,}853$. For $w=15{,}391$, the same conclusion holds if $63{,}463\mid n$. The precise hypotheses and the existence conclusion are given by `Erdos1052LargeDonor.source_menu`. [Theorem and complete hypotheses](LargeDonorWitness.lean)

If $p<10^{12}$, the proof restricts $p$ to the following values. A row gives necessary conditions for a hypothetical unitary perfect number. Whether the six-candidate branch admits a uniform bound on the exponent of 2 remains open.

| $w$ | Possible $p$ below one trillion |
|---:|---|
| 15,391 | 16,112,367,217 · 28,983,805,951 · 31,254,765,943 · 31,255,146,721 · 62,509,404,961 · 125,017,540,663 · 463,740,895,231 |
| 15,619 | 16,112,367,217 · 28,983,805,951 · 463,740,895,231 |
| 16,651 | 16,112,367,217 · 28,983,805,951 · 463,740,895,231 |
| 17,029 | 2,161,422,853 · 16,112,367,217 · 28,983,805,951 · 463,740,895,231 · 553,324,250,623 |
| 17,839 | 16,112,367,217 · 28,983,805,951 · 36,226,203,511 · 72,454,945,543 · 463,740,895,231 |
| 18,121 | 16,112,367,217 · 28,983,805,951 · 294,401,303,071 · 294,403,206,961 · 463,740,895,231 |

## Proof

The unitary divisor product is $2n$. When $63{,}463\mid n$, some term $1+p^{v_p(n)}$ must supply it. Since $-1$ is a quadratic nonresidue modulo $63{,}463$, the source has odd exponent. The bases 2 and 3,967 are squares modulo 63,463. The other two possible repeated odd primes have even exponent under the six-case hypotheses. Thus the source is a prime occurring exactly once. [Existence](LargeDonorExists.lean) · [Parity for the six choices of $w$](LargeDonorParity.lean)

To locate $p$, take any prime source outside the earlier finite list. The successor decomposition and the threshold on its factors imply that either $p+1\ge10^{12}$, the exceptional prime $z$ divides $p+1$, or a smaller outside prime divides $p+1$. Descent gives a lower bound of $9{,}999{,}999$ for each outside prime. In the latter two cases $p+1$ contains both 63,463 and a distinct odd prime of at least that size, as well as 2. This puts $p$ above the cutoff. In the first case the divisibility by 63,463 excludes the boundary $p+1=10^{12}$. Evaluating divisibility on the finite lists therefore covers all sources below one trillion. [Descent](LargeDonorMinimum.lean) · [Successor argument](LargeDonorCore.lean) · [Six finite lists](LargeDonorCases.lean)

The forced divisor $4w-3$ already supplies the simple prime $2w-1$ in the three cases concerned. A second ordinary source would force $(2w-1)^2\mid 2n$. This removes $15{,}859{,}149{,}847$ for $w=15{,}619$, $16{,}907{,}050{,}903$ for $w=16{,}651$, and $4{,}322{,}718{,}781$ for $w=17{,}029$. [Three exclusions](LargeDonorConflicts.lean) · [Forced divisors](../../ForcedSuccessors.lean)

For $w=17{,}839$, the prime $144{,}909{,}383{,}383$ cannot divide $n$. Its successor would force $285{,}421\mid n$. Five pairs of ordinary prime divisors would each supply the same simple prime twice, so each pair has at most one member in the support. The finite product over the support then falls outside the interval required by the unitary divisor identity and the bound on the remaining factors. This removes one more entry from the $17{,}839$ row of the original source theorem. [Fourth exclusion and its hypotheses](LargeDonorFourth.lean) · [Five supplier conflicts](LargeDonorFourthCore.lean) · [Finite product certificate](LargeDonorFiniteGap.lean) · [Product interval](LargeDonorBounds.lean)

## Earlier work

The unitary product formula used here comes from @adammcarter's root reduction. KevinBigham and the HOMIES BOARD supplied the nine-candidate hypotheses and analyzed the possible sources of 7,933. Daniel Zagaynov's preceding result forces 63,463 in five of the six cases and gives a separate conclusion for 15,391 when 63,463 is absent. [Root reduction](../../../../../../reductions/Erdos1052.erdos_1052.R1.lean) · [Nine candidates](https://github.com/lefttosolve2/open-math-agents/pull/92981) · [Sources of 7,933](https://github.com/lefttosolve2/open-math-agents/pull/110002) · [Previous five-case and sixth-case theorems](../README.md)

In the branch with $v_{3967}(n)=1$, KevinBigham and the HOMIES BOARD previously proved $p\ge28{,}304{,}497$ under explicit local conditions on $p+1$, in the lemma `child_lb_63463`. The present bounds and finite lists use the hypotheses of the branch with repeated prime 3,967. Individual entries can occur in other branches. CodeWhale44 formalized the uniqueness of a source for a prime of exponent one, the argument used in the three exclusions. [Earlier bound and hypotheses](https://github.com/lefttosolve2/open-math-agents/blob/a770ad381608293c65309ee66f263885e6ff624f/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1.lean#L1943) · [Uniqueness argument](https://github.com/lefttosolve2/open-math-agents/pull/55291)

## Replay

From this directory in the research-branch checkout, run the following command with Python 3 and a built formal-conjectures checkout at revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53` using Lean 4.33.1.

```sh
python3 replay.py /path/to/formal-conjectures --jobs 3
```

The script checks source digests, regenerates twelve modules for the six finite lists and their successor bounds, and compiles the proof in a fresh temporary directory. It checks all sixteen axiom reports in the eleven proof modules, including both the source theorem and the fourth exclusion. Each report contains only `propext`, `Classical.choice`, and `Quot.sound`. [Replay](replay.py) · [Source manifest](source-hashes.json)
