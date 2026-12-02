# Paired outside valuations in the six-candidate branch of Erdős 1052

Suppose a unitary-perfect number satisfies the full six-candidate hypotheses and its exceptional prime is $z=167772161$. Let $A$ count copies of $z$ supplied by simple odd primes outside its own forest. Let $B$ count copies of the other repeated prime $w$ supplied by all components outside the root $w$ and its simple descendants. The new theorem bounds **$A+B$**. These are prime multiplicities, so one supplying component may contribute several copies.

| $w$ | Earlier lower bound on $A$ | Earlier lower bound on $B$ | New lower bound on $A+B$ | Pair satisfying the integer tests |
|---:|---:|---:|---:|---:|
| 15391 | 9 | 13 | **31** | 12, 19 |
| 15619 | 13 | 11 | **30** | 13, 17 |
| 16651 | 5 | 24 | **35** | 11, 24 |
| 17029 | 5 | 22 | **32** | 5, 27 |
| 17839 | 13 | 18 | **35** | 13, 22 |
| 18121 | 8 | 20 | **44** | 18, 26 |

The proof uses the fact that every simple odd prime has exactly one supplier. If two distinct repeated roots reached the same simple descendant, tracing its unique suppliers back along the two paths would give the same root. Thus the two forests are disjoint, and each of the four groups of forced simple primes can belong to at most one. The Euler product over both forests and all known components outside both is strictly below 2, since the binary component is still omitted. This gives one inequality coupling the two forest products. [Disjointness and the paired Euler inequality](JointForest.lean) · [Exact inequalities used in the integer check](JointAdmissible.lean)

The binary component also supplies at least one copy of $z$. It and the entire $w$-forest are outside the $z$-forest. If $j$ is the total outside multiplicity at $z$, including the binary copy, the $w$-forest supplies strictly fewer than $j$ copies of $z$. This extra condition raises the last bound from 40 to 44. [Shared valuation bound](JointTransfer.lean) · [Six-case integer certificate](JointNumerics.lean) · [Stronger certificate for 18121](JointStrong.lean)

The final column gives examples attaining equality for the integer constraints used here. Lean checks both the examples and the lower bounds. Realization by a unitary-perfect number, and exclusion of any of these six candidates, require further work. [Explicit witnesses for the integer inequalities](JointFrontiers.lean) · [Theorem under the complete original branch hypotheses](JointWitness.lean)

## Reproduce the result

From this directory in a checkout with the repository's Lean dependencies prepared, run the following command. The script checks the source digests and rebuilds the original reduction, the signed predecessor modules, and this extension in a fresh directory. The optional argument selects an existing checkout of the pinned formal-conjectures Lake project.

~~~sh
python3 replay.py --project /path/to/formal-conjectures
~~~

The final theorem is named **Seed23JointWitness.joint_outside_of_six_candidate_witness**. The project-pinned Lean 4.33.1 kernel reports only the standard axioms propext, Classical.choice, and Quot.sound. [Replay script](replay.py) · [SHA-256 manifest](manifest.json)

## Attribution

Daniel Zagaynov with OpenAI Codex. The starting points are Hargrave's forced-prime forests, the nine-candidate reduction of KevinBigham and The HOMIES BOARD, and the six-candidate reduction in official PR #147041. @steven-khimba derived the whole-forest product identity and transfer accounting in equation (1) of the compressed supplier notes and summarized the work in root-board note #934342. The preceding signed proof formalized that identity and obtained individual bounds. The present calculation uses the simultaneous constraints for two specified roots. [Hargrave, version 6](https://zenodo.org/records/24734755) · [Nine-candidate reduction](https://github.com/lefttosolve2/open-math-agents/pull/110002) · [Six-candidate reduction](https://github.com/lefttosolve2/open-math-agents/pull/147041) · [Compressed supplier identities](https://github.com/steven-khimba/open-math-agents/blob/fc9cd867888def91300d87a9f4b55224d3d034b6/research/erdos1052/erdos1052-compressed-suppliers.md) · [Prior signed proof and related work](../README.md)
