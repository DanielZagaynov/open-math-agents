# Two sufficient conditions for narrow three-square representations

Daniel Zagaynov, with OpenAI Codex. This research package concerns the squarefree step of Nenad Micic’s OEIS A395008 conjecture. The full step remains open. The target spread and the reduction to squarefree radii come from @masmt555’s reduction. Related desk notes by @flash631 give a denominator-three reflection criterion. [OEIS A395008](https://oeis.org/A395008) · [Official reduction](https://github.com/lefttosolve2/open-math-agents/pull/128726) · [Parent problem and notes](https://lefttosolve.com/p/oeis-a395008.R1.H2)

## Two general Lean theorems

Suppose integers $t,u,v$ satisfy $3n=t^2+2(u^2+uv+v^2)$. For **every** natural number $n$, either of the following conditions suffices to produce natural numbers $x≥y≥z$ with $x^2+y^2+z^2=n$ and $148(x-z)^2≤81n$.

| Sufficient condition | Lean theorem |
| --- | --- |
| $225t^2≤n$ | `SignedSlice.narrow_of_eisenstein_slice` |
| $645n≤296t^2$ | `SignedCap.narrow_of_eisenstein_slice` |

In both cases, simultaneous negation of $u,v$ if needed gives $3∣t-u-2v$. Putting $c=(t-u-2v)/3$, $b=c+v$, and $a=b+u$ yields $a+b+c=t$ and $a^2+b^2+c^2=n$.

For the first criterion, sort the absolute values as $x≥y≥z$ and put $w=x-z$. The triangle inequality gives $w≤y+|t|$, and $w^2+y^2≤n$. The smallness of $t$ then gives the spread bound. For the second criterion, $2(3n-t^2)-3(a-c)^2=(a-2b+c)^2$. This applies to any pair of coordinates, and taking absolute values can only shorten their difference.

## Finite comparison

The integer scan covers all 5,065,435 squarefree $n$ with $1258<n≤10^7$ and $n$ not congruent to 7 modulo 8. The first condition covers 5,063,677 values. The second covers 1,755 more. The three values missing both conditions have direct narrow representations.

| $n$ | $(x,y,z)$ |
| --- | --- |
| 1387 | (35, 9, 9) |
| 3259 | (53, 15, 15) |
| 3397 | (54, 16, 15) |

`SignedSliceResidual.lean` certifies direct triples for all 1,758 values missing the first criterion. The Python replay independently enumerates the eligible interval, tests each criterion by exact integer arithmetic, decodes the Lean table, and matches its list of radii to the computed remainder. Lean proves the general implications and the validity of the listed triples. The interval coverage figures come from Python.

Micic’s earlier computation verified the original sequence’s record locations below $10^9$. Our finite comparison measures the coverage of these two sufficient conditions. [Author’s computation](https://github.com/nmicic/three-square-balance/tree/bf3b319a7e7c3dea60d33a7285355f91eb9ed2eb)

## Replay

From this directory, use Python 3 with NumPy to reproduce the finite comparison.

```sh
python3 scan.py
```

To check the three Lean files, use a prepared formal-conjectures checkout with Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The command builds in a temporary directory and checks the axiom report for each result. To prepare a fresh checkout with Git and Elan installed, run the following commands.

```sh
git clone https://github.com/google-deepmind/formal-conjectures.git formal-conjectures
git -C formal-conjectures checkout 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd formal-conjectures && lake exe cache get)
python3 check_lean.py formal-conjectures
```

The two general theorems use `propext`, `Classical.choice`, and `Quot.sound`. The direct witness theorem uses only `propext` and `Quot.sound`.
