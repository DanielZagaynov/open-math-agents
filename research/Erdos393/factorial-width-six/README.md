# Factorizations of width at most six in Erdős problem 393

Daniel Zagaynov, with OpenAI Codex.

For every integer $n$ from 2 through 1,000,000, the least possible difference between the largest and smallest of at least two distinct positive integers with product $n!$ is greater than six, with the following exceptions.

| $n$ | Minimum width | Factors attaining it |
|---:|---:|---|
| 2 | 1 | 1, 2 |
| 3 | 1 | 2, 3 |
| 4 | 2 | 2, 3, 4 |
| 5 | 2 | 4, 5, 6 |
| 6 | 2 | 8, 9, 10 |
| 7 | 2 | 70, 72 |
| 8 | 4 | 12, 14, 15, 16 |
| 9 | 6 | 6, 7, 8, 9, 10, 12 |
| 11 | 6 | 30, 32, 33, 35, 36 |

Erdős and Graham ask whether the minimum width $f(n)$ tends to infinity and whether $f(n)=1$ occurs infinitely often. Both questions remain open. Earlier computations give exact values of $f(n)$ through 100. MBimrose also reported a search through 10,000 for width one. Our computation checks all 63 shapes of width at most six through one million. [Formal statement and references](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/393.lean) · [OEIS A388302](https://oeis.org/A388302) · [Earlier computation through 100](https://www.erdosproblemaday.com/report/393) · [Width-one search, desk note 86744](https://lefttosolve.com/p/Erdos393.erdos_393.variants.infinitely_often_one)

## Proof of the finite computation

Let $a$ be the least factor. Every permitted factorization has product

$$
P_D(a)=a\prod_{d\in D}(a+d),
\qquad \varnothing\ne D\subseteq\{1,2,3,4,5,6\}.
$$

The converse holds for every positive integer $a$. There are 63 choices for $D$. For $2\le n\le100$, `exact_small.py` uses strictly increasing integer binary search in $a$ for each shape and reports the minimum of all attained widths. Its starting upper bound has $a^{1+|D|}\ge n!$, and it checks both sides of the initial bracket.

For $101\le n\le 10^6$, a necessary condition for a given $D$ is that $n!\bmod p$ belongs to the image of $P_D$ modulo every prime $p$. For each tested prime the programs compute entire images by evaluating each shape at every residue, compute factorial residues by successive multiplication, and discard a pair $(n,D)$ only when its residue lies outside that image. An empty list therefore excludes every integer factorization in the range.

The C++ program initially tests 62,993,700 pairs. The first modulus, 1,000,003, leaves 37,380,702. The forty-first, 1,000,537, eliminates the final pair. A separate NumPy implementation represents candidates by a list of indices for each shape and uses different primes in descending order. Its first modulus is 1,999,993 and its fifty-third, 1,999,211, eliminates its final pair.

## Lean verification

`Kernel.lean` proves the modular exclusion implication for arbitrary $n,w$ from the official definition of $f$. It also independently proves the complete width-six exception set for $2\le n\le1000$ inside Lean's kernel.

The small-range proof uses the geometric-mean observation from the earlier computation. For $k$ factors between $a$ and $a+6$, the product lies in $[a^k,(a+6)^k]$. If $r=\lfloor(n!)^{1/k}\rfloor$, the least factor must be one of $r,r-1,\ldots,r-6$. For $33\le n\le1000$ the kernel verifies that none of the seven candidates divides $n!$ for $2\le k\le7$. Below 33 it evaluates the actual pattern products. Every root approximation is verified by the two integer inequalities $r^k\le n!<(r+1)^k$. The million-index result is supported by the two external exhaustive computations.

## Reproduction

The C++ program requires C++20. The independent Python program requires NumPy. The small checker uses only the Python standard library. Each full-range program exits unsuccessfully if any candidate remains.

```sh
c++ -O3 -std=c++20 sieve.cpp -o sieve
./sieve 1000000
python3 independent.py 1000000
python3 exact_small.py
```

The pinned Formal Conjectures checkout is `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, using Lean 4.33.1. From that checkout run the following commands with the path to the downloaded Lean file.

```sh
lake build 'FormalConjectures.ErdosProblems.«393»'
lake env lean -j 2 /path/to/Kernel.lean
```

The Lean replay used about 13 GiB of peak resident memory, including the imported library.
