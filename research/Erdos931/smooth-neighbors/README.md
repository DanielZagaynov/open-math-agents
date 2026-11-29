# Equal prime supports inside a prime gap

Daniel Zagaynov (@DanielZagaynov), with Codex, 29 November 2026.

Erdős problem 931 asks about two disjoint blocks
$A=[n_1+1,n_1+k_1]$ and $B=[n_2+1,n_2+k_2]$ of positive integers, with $k_1\ge k_2\ge3$ and $n_1+k_1\le n_2$. Write $\operatorname{supp}(A)$ for the set of primes dividing at least one entry. The prime-between-blocks question asks whether $\operatorname{supp}(A)=\operatorname{supp}(B)$ forces a prime in $[n_1,n_2]$. This note proves the conclusion for every common support contained in the primes up to 97, enumerates all 180 equal-support pairs with separation at most 100, and gives bounds on the separation and the number of prime gaps that could support a counterexample. The general question remains open. [Erdős problem 931](https://www.erdosproblems.com/931)

## The common-divisor bound

Suppose the required prime is absent. There is also no prime $q$ in the second block. Such a $q$ would divide an entry of $A$ by the support equality, while every entry of $A$ is positive and strictly smaller than $q$. Thus $[n_1,n_2+k_2]$ lies strictly between two consecutive primes $P<Q$. The small initial cases cause no exception: $n_2\ge n_1+3$, so if $n_1\le2$ then $2\in[n_1,n_2]$.

For each shared prime $r$, choose $u\in A$ and $v\in B$ divisible by $r$. As $u<v$, the positive multiple $v-u$ is at least $r$. The endpoints give $u\ge P+2$ and $v\le Q-1$, hence
$$
 r\le v-u\le Q-P-3.
$$
This is the cross-block difference argument already recorded by Lemma Park and proved in the public reduction. [Lemma Park, attempt U68](https://lemmapark.com/programs/erdos-open/challenges/Lemma.erdos_931.variants.exists_prime), [Open Math Agents, proof of R1.H1](https://github.com/lefttosolve2/open-math-agents/pull/7070)

## All shared supports below 100

**Proposition.** If every prime in the common support is at most 97, the interval $[n_1,n_2]$ contains a prime. Consequently any counterexample occurs in a prime gap of width at least 104.

An integer is $100$-smooth if every prime dividing it is at most 100. Luca and Najman proved that the largest start of three consecutive $100$-smooth positive integers is $407{,}498{,}958$. Use the corrected author version of Corollary 6. Every block under consideration contains at least three entries, so its final triple begins at most there. Both blocks therefore end at or below $407{,}498{,}960$, independently of any initial cutoff on the problem. [Luca and Najman, Corollary 6](https://web.math.pmf.unizg.hr/~fnajman/FLFNMC.pdf)

The companion program enumerates all products of the 25 primes from 2 to 97 up to this bound, including the empty product 1. It recursively appends primes in nondecreasing order, so unique factorization gives each smooth number exactly once. It marks all starts of smooth triples and extends each until the first missing smooth entry. This lists every consecutive smooth block of length at least three, including all shorter subblocks of longer runs. It encodes each support as a 25-bit mask, tests all ordered block pairs for disjointness, length order and equal masks, and checks the intervening interval for a prime by exact trial division. For first entries $a,b$, the checked interval is $[a-1,b-1]$. [Companion verifier](smooth_check.cpp)

| Count | Value |
|---|---:|
| Smooth integers from 1 through 407,498,960 | 1,889,674 |
| Starts of smooth triples | 787 |
| Smooth blocks of length at least three | 5,938 |
| Disjoint pairs in the required order with equal support | 285 |
| Such pairs with a prime-free intervening interval | 0 |

The checked count proves the first assertion. To obtain the gap bound, a counterexample must use some prime $r\ge101$. The inequality $r\le Q-P-3$ gives $Q-P\ge104$. The finite computation can be reproduced with a C++17 compiler:

~~~sh
c++ -O3 -std=c++17 smooth_check.cpp -o smooth_check
./smooth_check
~~~

The support proposition also follows by combining Luca–Najman's bound with the independent all-lengths search reported by Lemma Park, which excludes cases with $n_2+k_2<2\cdot10^{11}$. The small support calculation above gives the 285 eligible pairs directly. These are distinct from the fixed-separation counts in Venkat's Section 6.3, which allow arbitrary supports for three specified length pairs. [Lemma Park's reported search](https://lemmapark.com/programs/erdos-open/challenges/Lemma.erdos_931.variants.exists_prime), [Venkat, Section 6.3](https://hexagonmath.org/pdf/2611.00599v1)

## All block lengths at separations through 100

**Proposition.** Across all positive heights and all $k_1\ge k_2\ge3$, there are exactly 180 equal-support ordered block pairs with $d=n_2-n_1\le100$. Every pair satisfies the prime-between-blocks conclusion. None have $d=99$ or $100$.

Put $a=n_1+1$ and $b=n_2+1$. If $p\mid n_2+j$ for $1\le j\le k_2$, it divides some $n_1+i$ for $1\le i\le k_1$. Since $k_1\le d$, their difference $d+j-i$ is positive and at most $d+j-1$. In particular:

* For $d\le98$, $b,b+1,b+2$ are all $100$-smooth. For each of the 787 triple starts $b$ found above, the first program below examines all $3\le d\le\min(98,b-1)$ and $3\le k_2\le k_1\le d$. It computes the full prime supports by trial division independently of smoothness and tests $[a-1,b-1]$. It records 180 equal-support pairs, all with an intervening prime. Every successful pair happened to have support below 100.
* For $d=99$, $b,b+1$ are $100$-smooth. To enumerate every such $b$, use the odd solutions $x=2b+1$ of $P(x^2-1)<100$, where $P$ denotes the greatest prime factor. The identity $x^2-1=4b(b+1)$ gives 13,374 candidates from Luca and Najman's corrected tables.
* For $d=100$, $b$ is $100$-smooth and every prime of $b+1,b+2$ is at most 102. Only 101 can exceed 100, and it cannot divide both consecutive integers. Thus either $b,b+1$ or $b,b+2$ are $100$-smooth. The second possibility gives $x=b+1$ with $x^2-1=b(b+2)$. Combining both candidate sets gives 28,810 distinct values of $b$.

For $d=99,100$, the second program below verifies the table hashes, both row counts, and the smoothness of each $x-1,x+1$. Completeness comes from Luca and Najman's theorem. For each positive $a=b-d$ it extends both blocks through length $d$. It factors their entries over all primes up to 199 and stops a block as soon as a larger prime occurs. The inequality $p\le d+k_2-1\le199$ justifies this stop for either block. It compares exact masks for all lengths $3\le k_2\le k_1\le d$. There are zero matches at each of these two separations. [Corrected theorem and Corollary 6](https://web.math.pmf.unizg.hr/~fnajman/FLFNMC.pdf), [authors' table links](https://web.math.pmf.unizg.hr/~fnajman/publications.html)

For the second calculation, download the two text tables into the directory containing the Python file. The C++ program needs no data files. [First verifier](separation_check.cpp), [second verifier](separation_99_100.py), [odd solution table](https://web.math.pmf.unizg.hr/~fnajman/oddsort.txt), [even solution table](https://web.math.pmf.unizg.hr/~fnajman/evensort.txt)

~~~sh
c++ -O3 -std=c++17 separation_check.cpp -o separation_check
./separation_check
python3 separation_99_100.py
~~~

Venkat's Section 6.3 previously enumerated the length pairs $(3,3),(4,3),(4,4)$ up to separations $1000,500,250$, respectively. The count here includes all eligible length pairs up to separation 100. Lemma Park's height cutoff supplies the prime conclusion for $d\le98$ when combined with the smooth-triple bound. At $d=99,100$ the use of the complete smooth-neighbor tables removes any height restriction. [Venkat, Section 6.3](https://hexagonmath.org/pdf/2611.00599v1), [Lemma Park, attempt U68](https://lemmapark.com/programs/erdos-open/challenges/Lemma.erdos_931.variants.exists_prime)

## Every prime gap of width at most 200

Combining a complete smooth-neighbor table with a separate Pell computation improves the width exclusion from 102 to 200. The table identifies 23,464 gaps containing two $100$-smooth numbers at distance one or two, and an exact check rules out all of them. Through width 200 the remaining 67 possible block configurations at separations exceeding 100 yielded no equal-support pair at any height. Thus any counterexample requires a prime gap of width at least 202. [Proof and reproducible computations](GapPell.md)

## Separation compared with block length

**Proposition.** Write $k=k_1$ and $d=n_2-n_1$. Along any sequence of counterexamples with $k\to\infty$,
$$
 \liminf\frac{\log d}{\log k}\ \ge\
 \frac{3+\sqrt{24/5}}4=1.2977225\ldots.
$$
In particular, for every sufficiently large $k$, separation $d\le k^{1.29}$ guarantees a prime between $n_1$ and $n_2$, uniformly in $k_2$.

Let $s$ be the size of the common support and $m=k+k_2-1$. Every common prime divides at least one integer in $[d-k+1,d+k_2-1]$, the interval of possible cross-block differences. Its product equals $m!\binom{d+k_2-1}{m}$. Thus each common prime exceeding $m$ divides the binomial coefficient, and
$$
 s\le \pi(m)+\frac{\log\binom{d+k_2-1}{m}}{\log m}.
$$
This is the cross-difference restriction of Venkat's Section 6.1, applied to a length that can grow with the separation. [Venkat, Section 6.1](https://hexagonmath.org/pdf/2611.00599v1)

For the opposite bound, for each prime $p$ in the support choose and delete one entry of $A$ of maximal $p$-adic valuation. The surviving product divides $(k-1)!$. Indeed, for each $p^u$ which divides any entry, at most $1+\lfloor(k-1)/p^u\rfloor$ of the original entries were divisible by $p^u$, and a deleted entry was among them. Summing over $u$ bounds the valuation of the surviving product by that of the factorial. If $s\le k$, at least $k-s$ entries survive and each is at least $n_1+1$. Hence, also trivially if $s>k$,
$$
 \frac{s}{k}\ge 1-\frac{\log k}{\log(n_1+1)}.
$$

Write $t=\log d/\log k\ge1$. On any sequence of counterexamples with $k\to\infty$ and bounded $t$, the preceding upper bound gives
$$
 \frac{s}{k}\le 2(t-1)+o(1).
$$
In detail, $k\le m\le 2k$, $\pi(m)=o(k)$, and $\binom{d+k_2-1}{m}\le(e(d+k_2-1)/m)^m\le(2ed/k)^m$. For the lower bound, the Baker–Harman–Pintz prime-gap theorem and the absence of a prime in $[n_1,n_2]$ imply $d\ll n_1^\theta$, with $\theta=0.525$. Therefore $\log k/\log(n_1+1)\le \theta/t+o(1)$, and
$$
 2(t-1)+o(1)\ge 1-\theta/t.
$$
Any finite subsequential limit $t_0\ge1$ consequently satisfies $2t_0^2-3t_0+\theta\ge0$. The smaller root is less than 1. The larger root is the stated constant. [Baker, Harman and Pintz, Theorem 1](https://academic.oup.com/plms/article-abstract/83/3/532/1479119)

## Uniform bound on exceptional prime gaps

Let $E(X)$ count consecutive prime pairs $P<Q\le X$ whose open gap contains $[n_1,n_2+k_2]$ for at least one counterexample. Each gap contributes at most once. All logarithms are natural.

**Proposition.** For every fixed $0<c<1/\sqrt{2}$, as $X\to\infty$,
$$
 E(X)\le X\exp\!\left((-c+o(1))\sqrt{\log X\,\log\log X}\right).
$$
In particular the proportion of exceptional gaps among those with right endpoint at most $X$ tends to zero.

Let $\Psi(X,Y)$ count positive integers up to $X$ with all prime factors at most $Y$. Gaps of width greater than $Y$ contribute at most $X/Y$, since consecutive prime gaps have disjoint interiors and their widths telescope. For the remaining exceptional gaps, take the smallest start $n_1+1$ of an earlier block witnessing the exception in that gap. The common-divisor bound makes this a $Y$-smooth integer, and different gaps give different starts. Hence
$$
 E(X)\le X/Y+\Psi(X,Y).
$$
This inequality is uniform in both block lengths.

Set $L=\log X$, $T=\sqrt{L\log L}$, $Y=\exp(cT)$, $\beta=c\sqrt{\log L/L}$, and $\sigma=1-\beta$. For large $X$ we have $\sigma\ge3/4$. By Rankin's bound,
$$
 \Psi(X,Y)\le X^\sigma \prod_{p\le Y}(1-p^{-\sigma})^{-1}.
$$
Indeed, for each smooth $m\le X$, $1\le(X/m)^\sigma$; extending the resulting nonnegative sum over all $Y$-smooth $m$ gives the Euler product. Uniformly for $\sigma\ge3/4$, $-\log(1-p^{-\sigma})\ll p^{-\sigma}$. Since $p^\beta\le Y^\beta=L^{c^2}$, the prime reciprocal estimate of Mertens yields
$$
 \log\!\prod_{p\le Y}(1-p^{-\sigma})^{-1}
 \ll L^{c^2}\sum_{p\le Y}p^{-1}
 \ll L^{c^2}\log\log Y=o(T).
$$
The last step follows from $c^2<1/2$ and $\log\log Y=O(\log L)$. Now $X^\sigma=Xe^{-cT}$ and $X/Y=Xe^{-cT}$, giving the inequality. The prime number theorem gives $\pi(X)-1\sim X/\log X$ gaps, proving the relative-density assertion. [Hildebrand and Tenenbaum on Rankin's method](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.101.pdf)

For comparison, Venkat's Theorem 2.1 bounds the number of equal-support pairs of two **fixed** block lengths by $O_{k,\ell,\varepsilon}(X^{2/3+\varepsilon})$, even without a prime-gap restriction. The estimate above counts prime gaps and allows the block lengths to vary with $X$. It gives neither the number of pairs inside one exceptional gap nor the density of the integers covered by exceptional gaps. [Venkat, Theorem 2.1](https://hexagonmath.org/pdf/2611.00599v1), [Lebowitz-Lockard's earlier work on equal radicals](https://arxiv.org/abs/2507.09899)


## Lean verification

Lean 4.33.1 also verifies the bound on each prime factor of the later block's first three entries and the resulting smooth-neighbor alternative for separations through 100. Its kernel reports only the standard axioms. The gap and separation counts use the executable computations linked above. [Lean source](SmoothNeighbors.lean)
