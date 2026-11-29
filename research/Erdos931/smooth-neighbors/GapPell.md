# Every prime gap of width at most 200

Use $a=k_1$, $b=k_2$, $d=n_2-n_1$, and let $t=n_1+1$ be the first integer in the earlier block. The relative positions are $0,\ldots,a-1$ and $d,\ldots,d+b-1$. A prime-free counterexample inside a prime gap of width at most 200 satisfies $d+b+2\le200$. The independent separation calculation treats $d\le100$, so the present calculation assumes $d\ge101$. Both block lengths may be as small as three.

**Theorem.** If both blocks have the same prime support, a prime gap of width at most 200 cannot contain the full interval $[n_1,n_2+k_2]$. Thus any counterexample to the prime-between-blocks question would require a prime gap of width at least 202. This has no restriction on the sizes of $n_1,n_2$. [Problem, notation and separation calculation](README.md)

## Gaps containing a pair of smooth integers

Call an integer smooth in this section if all its prime factors are below 100. Luca and Najman's corrected tables contain all positive solutions $x\ge2$ for which $x^2-1$ is smooth. The 13,374 odd solutions produce every consecutive smooth pair $((x-1)/2,(x+1)/2)$. All 16,223 solutions produce every distance-two pair $(x-1,x+1)$ of smooth integers. Together the two lists give 29,595 pairs with smaller entry at least 2. A pair with smaller entry 1 cannot lie inside a prime gap containing two blocks of length at least three. [Luca and Najman, Corollary 6 and Theorem 1](https://web.math.pmf.unizg.hr/~fnajman/FLFNMC.pdf), [authors' complete tables](https://web.math.pmf.unizg.hr/~fnajman/publications.html)

For each such pair, determine whether both entries lie strictly inside the same prime gap. The exhaustive list of 23,464 distinct qualifying gaps has maximum width 308. In each qualifying gap $(P,Q)$ that is long enough, scan every position from $P+2$ through $Q-1$. An entry containing a prime above $Q-P-3$ cannot belong to either block of a counterexample. For each position store its exact support over the allowed primes, and enumerate every consecutive valid block of at least three entries. Group by equal support and inspect all disjoint pairs with the required length order. This finds zero counterexamples, including in the qualifying gaps wider than 200. Any counterexample whose earlier or later block contains a pair of smooth entries at distance one or two would appear in this enumeration. [Anchored-gap verifier](anchored_gaps.py)

## Which geometries require a Pell computation?

Call a position smooth if its entry has every prime factor below 100. Suppose that neither block contains two smooth positions at distance one or two. At most $\lceil a/3\rceil$ earlier positions can be smooth. Each other position contains a shared prime $p\ge101$. Across a total span of at most 197, that prime occurs exactly once in each block, and the two positions differ by $p$. Thus, for each possible $p$, one can mark a position $i$ in the first block and position $i+p$ in the second.

The geometry checker examines every such alignment for each prime that has one. Marking an alignment for a prime that is actually absent only enlarges the set of potentially nonsmooth positions. If no set of choices can leave the unmarked positions in each block at pairwise distances at least three, that geometry necessarily contains a smooth pair at distance one or two. Every other geometry is passed to the Pell check. The separate enumeration of gaps containing a smooth pair handles the omitted geometries. [Geometry checker](gap_cover.py)

## Recovering every possible starting point

For each relative position $i$ let $S_i$ contain the primes dividing $|i-j|$ for at least one $j$ in the opposite block. Support equality gives $\operatorname{supp}(t+i)\subseteq S_i$. For adjacent positions $i,i+1$ in one block, $u=t+i$ and $u+1$ are consequently smooth over the fixed set $S=S_i\cup S_{i+1}$. The code chooses the adjacent pair with the smallest product of primes in $S$ and recovers every possible $u$.

Write $2u(u+1)=\Delta v^2$, with $\Delta$ squarefree. Its prime factors belong to $S$, which contains 2 for each chosen anchor. Then
$$
 (2u+1)^2-2\Delta v^2=1.
$$
Every squarefree subproduct of $S$ is tested as $\Delta$, apart from $\Delta=2$, where the difference of two integer squares cannot equal 1 for $v>0$. Set $D=2\Delta$. PARI's $\texttt{quadunit}(4D)$ supplies the fundamental unit of the order $\mathbf Z[\sqrt D]$. Squaring a unit of norm $-1$ gives its fundamental positive norm-one unit. The program checks $x_1^2-Dy_1^2=1$ for the returned coordinates. All positive solutions occur as powers of $x_1+y_1\sqrt D$.

For $P=\max S$, Lehmer's smooth-neighbor theorem implies that every eligible pair is obtained by an exponent $h\le \max(3,(P+1)/2)$. The code uses the conservative $\max(12,(P+1)/2)$. Every coefficient $y_h$ is divisible by $y_1$, by the binomial expansion of the $h$th power. A nonsmooth $y_1$ therefore eliminates its entire Pell equation. For all remaining equations the code enumerates every exponent in the finite range, requires $x_h$ odd and $y_h$ smooth over $S$, and recovers $u=(x_h-1)/2$. Each recovered $u,u+1$ is independently trial-factored over $S$. As a regression check it also recovers all 23 consecutive pairs supported on $2,3,5,7$, the largest starting with 4374. [Lehmer, *On a problem of Størmer*](https://doi.org/10.1215/ijm/1256067456), [Venkat, Section 6.3](https://hexagonmath.org/pdf/2611.00599v1), [PARI documentation for quadunit](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Arithmetic_functions.html#quadunit)

For each result, set $t=u-i$ and retain $t\ge1$. The entire blocks are factored over primes at most 197. Any leftover cofactor eliminates that candidate, since by the cross-difference argument a common prime cannot exceed $d+b-1\le197$. All positive candidates are thus tested for exact equality of both supports. [Pell and support checker](gap_pell_cases.py)

| Maximum prime-gap width | Geometries requiring the Pell check | Distinct anchor supports | Pell equations across the supports | Positive candidate starts tested | Equal-support pairs |
|---:|---:|---:|---:|---:|---:|
| 150 | 44 | 27 | 6,469 | 2,995 | 0 |
| 200 | 67 | 42 | 7,990 | 3,846 | 0 |

The counts include $a=3,4$. A Pell equation is counted for each anchor support in which it occurs. The largest $D$ was $1{,}373{,}640{,}848{,}580$. The calculation uses no cutoff on $t$. The separation check covers $d\le100$. At $d\ge101$ a putative counterexample either contains a smooth pair and was checked in the first enumeration, or has one of the 67 residual geometries and was checked in the second. This proves the theorem. The earlier fixed-separation table in Venkat's Section 6.3 treats three specified pairs of lengths. The present computation handles every permitted pair of lengths for the stated prime-gap bound. [Venkat, Section 6.3](https://hexagonmath.org/pdf/2611.00599v1)

With Python 3 and PARI/GP installed and the two Luca–Najman tables downloaded beside the scripts, run:

~~~sh
python3 anchored_gaps.py
python3 gap_pell_cases.py --width 200
~~~
