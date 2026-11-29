# A Lean proof of Fibonacci digit-deletion finiteness

The two theorems in **FibonacciDigitDeletion.lean** prove the decimal finiteness conjectures for OEIS A077371 and A077373. The first concerns Fibonacci numbers that remain Fibonacci after deleting their outer digits. The second imposes the additional condition that the two outer digits form a Fibonacci number. The proof leaves the maximum possible term undetermined. [A077371](https://oeis.org/A077371) · [A077373](https://oeis.org/A077373)

**FibCore.lean** proves Binet's identity in a quadratic algebra, bounds the norms of the four Fibonacci monomials and the possible constant, and reconstructs the original integer from its digit length. **FibUnitApplication.lean** constructs \(\mathbb Q(\sqrt5)\) as the quadratic algebra defined by \(X^2-X-1\), builds a finitely generated multiplicative group containing every marked term, and treats the four- and five-coordinate normalized equations. **FibonacciDigitDeletion.lean** supplies the number-field finiteness theorem and proves both conclusions.

The number-field input is Ralf Stephan's formalization of the several-variable unit equation, including the case with vanishing subsums. The checked development uses commit **2fc7bea12d398fbc8ea758ecb8516efe8e3ef33d** of his Apache-2.0 repository, Lean **v4.35.0-rc3** and the Mathlib revision pinned there, **5e0c4e5239cb0a2d86d68a884bf52cfd963fce22**. [Formalized unit-equation corollary](https://github.com/rwst/Subspace-Theorems/blob/2fc7bea12d398fbc8ea758ecb8516efe8e3ef33d/DiophantineApproximation/UnitEquationSeveral.lean#L496-L507)

Daniel Zagaynov's written proof treats every fixed integer base. His LeftToSolve pull request gives the decimal reduction for the project's Lean v4.33.1 environment. The native proof here supplies its two remaining hypotheses. Amarnath Murthy posed the decimal conjectures. Manfred Scheucher suggested finiteness in every base, and luciusacarr contributed the two LeftToSolve statements. [All-base mathematical proof](https://github.com/DanielZagaynov/open-math-agents/tree/b1503fce00cee779098ebb27a6ee71c0b674abd4/research/Fibonacci/digit-interiors) · [Decimal reduction, PR 111450](https://github.com/lefttosolve2/open-math-agents/pull/111450)

## Reproduction

With Git, sha256sum and elan available, run the replay script from this directory in a checkout of the research branch. Pass the path to a fresh checkout of Stephan's repository at the stated commit. The script reads both problem declarations from the research branch's Git history. A second argument can supply another local Open Math Agents checkout containing the catalogue commit.

~~~sh
git clone https://github.com/rwst/Subspace-Theorems.git subspace-theorems
git -C subspace-theorems checkout 2fc7bea12d398fbc8ea758ecb8516efe8e3ef33d
bash replay.sh subspace-theorems
~~~

The script compiles all three modules and checks the results against the two original LeftToSolve declarations at the pinned catalogue commit. Replaying those declarations produces warnings for their original placeholder bodies. The guards use their types, and the axiom audits for both conclusions and both guards print precisely **propext**, **Classical.choice**, and **Quot.sound**. The manifest records the source hashes and the declaration check output. The LeftToSolve project pins Lean v4.33.1 and its single-file checker restricts dependency imports.
