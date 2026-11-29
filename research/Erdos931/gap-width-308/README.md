# Erdős 931: prime gaps through width 308

Daniel Zagaynov, with OpenAI Codex · 29 November 2026

**Theorem.** Let $A=[n_1+1,n_1+a]$ and $B=[n_2+1,n_2+b]$ be blocks of positive integers with $a\ge b\ge3$ and $n_1+a\le n_2$. Suppose their products have the same prime divisors. If $[n_1,n_2]$ contains no prime, both blocks lie in a gap between consecutive primes of width at least **310**. The bound holds at every height.

This strengthens the previous width-200 calculation. The general prime-between-blocks question remains open. [Earlier proof and checkers, pinned revision](https://github.com/DanielZagaynov/open-math-agents/tree/da745e767bf97713556e7a6943340623d0fc3526/research/Erdos931/smooth-neighbors), [Erdős problem 931](https://www.erdosproblems.com/931)

## Two previously verified cases

Put $d=n_2-n_1$. If $q$ were prime in the second block, support equality would force $q$ to divide a smaller positive entry of $A$. Thus the whole interval $[n_1,n_2+b]$ lies in one gap $(P,Q)$. The initial cases $n_1\le2$ already have 2 between the starts. Every common prime $p$ divides a positive difference between entries of the two blocks and satisfies $p\le Q-P-3$.

The earlier checkers give (i) a prime between the starts at every separation $d\le100$, and (ii) no exception in any prime gap containing a pair of $100$-smooth integers at distance one or two strictly inside it. A number is $100$-smooth if all of its prime divisors are at most 97. For (ii), Luca and Najman's complete tables give 29,595 relevant pairs. Exact primality checks and factorization cover all 23,464 distinct gaps containing such a pair. This includes gaps wider than 200. The present calculation reuses those two results in their original scopes. [First calculation and source](https://github.com/DanielZagaynov/open-math-agents/tree/da745e767bf97713556e7a6943340623d0fc3526/research/Erdos931/smooth-neighbors), [Luca and Najman, corrected Theorem 1 and Corollary 6](https://web.math.pmf.unizg.hr/~fnajman/FLFNMC.pdf), [prerequisite replay](prerequisite-replay.log)

## The remaining geometries

Assume $Q-P\le308$ and $d\ge101$. With $t=n_1+1$, the occupied positions relative to $t$ are $0,\ldots,a-1$ and $d,\ldots,d+b-1$. We have $a\le d$, $d+b+2\le308$, and all common primes are at most 305.

If neither block contains a smooth pair at distance one or two, at most $\lceil a/3\rceil$ positions in the earlier block are smooth. Each other position has a prime factor at least 101, and a given $p$ can divide at most $\lceil a/p\rceil$ entries. The verifier discards a length $a$ only if
$$
 a-\lceil a/3\rceil>\sum_{101\le p\le305,\ p\ {\rm prime}}\lceil a/p\rceil .
$$
The remaining finitely many lengths all satisfy $a\le100$, a condition checked by the program. Each prime at least 101 then occurs at most once in either block. If present at position $i$ in $A$, it must occur at a position $i+hp$ in $B$, for a positive integer $h$. The check allows all such multiples, including $2p$ and $3p$.

For each large prime the verifier lists its possible pairs of positions. It tests whether choosing one pair for each usable prime can leave all unmarked positions within each block at least three apart. A genuine counterexample extends to one such choice, since arbitrarily marking a possible pair for an absent prime can only remove unmarked positions. The search discards a branch if two nearby unmarked positions are out of reach of every remaining prime, or if too few primes remain to separate the positions. For the latter test the maximum three-spaced subset is obtained greedily by taking the leftmost available position and deleting the next two. Replacing the first position in any maximum subset by the leftmost available position proves that greedy count by induction. The remaining list has **409** triples $(d,a,b)$.

## Exhaustive smooth-neighbor calculation

For each position $i$, form $S_i$ from all prime divisors of $|i-j|$ as $j$ ranges over the opposite block. Every divisor prime of $t+i$ belongs to $S_i$. For two adjacent positions $i,i+1$ in one block, both $u=t+i$ and $u+1$ are consequently supported on $S_i\cup S_{i+1}$. One such adjacent pair suffices to recover all possible starts.

When this produces large Pell equations, take a family of $r$ disjoint adjacent pairs in one block instead. Let $H$ be the distance from the family's first position to its last, and $U$ the union of the candidate supports for all its pairs. A prime $p>H$ cannot divide two entries among these positions. Therefore at least one of the $r$ pairs has at most
$$
 h=\left\lfloor \frac{\#\{p\in U:p>H\}}{r}\right\rfloor
$$
distinct divisor primes above $H$. The program tries each possible pair in this family with the same cap. At least one contains the actual starting point. The choice among families minimizes the size of the largest Pell coefficient and does not drop any solutions. The use of disjoint pairs to bound the number of large primes follows the strategy of Bauer–Bennett and Najman for strings of smooth integers. [Najman, Section 2](https://web.math.pmf.unizg.hr/~fnajman/cs.pdf)

Write $2u(u+1)=\Delta v^2$ for squarefree $\Delta$. Its prime factors are in the pair's candidate set $S$, since consecutive integers include an even number. If the pair satisfies the cap, at most $h$ primes of $\Delta$ exceed $H$. Enumerate precisely these squarefree subproducts, omitting $\Delta=2$, which gives no solution with $v>0$. Put $D=2\Delta$. Then
$$
 (2u+1)^2-Dv^2=1.
$$
PARI's continued-fraction routine $\mathrm{quadunit}(4D)$ gives a fundamental unit of $\mathbb Z[\sqrt D]$; square it if its norm is $-1$. The program checks that the resulting $x_1,y_1>0$ solve the norm-one equation. All its positive solutions are powers $x_j+y_j\sqrt D=(x_1+y_1\sqrt D)^j$. Since $y_1\mid y_j$, a prime of $y_1$ outside $S$ excludes the entire equation. Lehmer's index bound permits a complete finite check; the verifier uses the conservative cutoff $\max(12,\lfloor(\max S+1)/2\rfloor)$. It retains $u=(x_j-1)/2$ when $x_j$ is odd and $y_j$ is supported on $S$. Every recovered pair is independently tested by trial division. [Lehmer, *On a problem of Størmer*](https://doi.org/10.1215/ijm/1256067456), [Venkat, Section 6.3](https://hexagonmath.org/pdf/2611.00599v1), [PARI documentation](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Arithmetic_functions.html#quadunit)

For each geometry the program takes the union of all positive starts $t=u-i$ recovered from the chosen anchor family. It compares the exact prime supports of both full blocks at each start. A surviving cofactor after all primes through $Q-P-3$ have been removed excludes that candidate. One may use the uniform upper bound 305 throughout.

| Maximum prime-gap width | Remaining geometries | Distinct sets of Pell searches | Pell equations across those searches | Positive starts tested | Equal-support pairs |
|---:|---:|---:|---:|---:|---:|
| 200, agreement with the earlier checker | 67 | 42 | 7,990 | 3,846 | 0 |
| 308 | 409 | 209 | 180,975 | 73,501 | 0 |

An equation is counted once for each distinct choice of allowed primes, threshold and cap in which it occurs. Starts are deduplicated within each geometry. The largest $D$ for width 308 is $44{,}079{,}196{,}941{,}780$. The anchored and unanchored cases together exhaust the stated width range. Consecutive prime gaps beyond 2 have even width, giving the bound 310.

## Reproduction

With Python 3.10 or newer and PARI/GP on the path, run the following commands. The width-308 verifier is standalone. The additional tests compare all 1,024 ten-position deletion counts with exhaustive subset search, compare 159 block geometries with direct enumeration of prime alignments, and compare a capped Pell search with all eligible integers through 25,000. The previously published programs linked above reproduce the two prerequisite results using the original smooth-number tables. [Verifier](verify_308.py), [full replay](replay.log), [independent tests](test_308.py), [test output](tests.log)

~~~sh
python3 verify_308.py
python3 test_308.py
~~~
