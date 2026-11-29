# A bound of 10¹²⁰ for Hickerson’s factorial-product conjecture

Daniel Zagaynov, with OpenAI Codex · 29 November 2026

**Theorem.** Suppose that $n!=a_1!\cdots a_t!$, where $t\ge2$, $n-2\ge a_1\ge\cdots\ge a_t\ge2$, and $n\le10^{120}$. The possible lists $(n;a_1,\ldots,a_t)$ are

$$
(9;7,3,3,2),\quad (10;7,6),\quad (10;7,5,3),\quad (16;14,5,2).
$$

Nair and Shorey established this classification for $n\le e^{80}$. Their explicit gap estimate and the corrected smooth-neighbor theorem of Luca and Najman reduce the extension to $10^{120}$ to an integer calculation for a product of nine consecutive integers. The computation takes a few seconds and uses only the Python standard library. [Nair–Shorey (2016)](https://doi.org/10.1016/j.indag.2015.12.002) · [Nair–Shorey’s later statement of their results, pp. 1–2](https://publi.math.unideb.hu/paper/2192/download/10_5486_PMD_2018_7582.pdf) · [Luca–Najman, Corollary 5(a)](https://web.math.pmf.unizg.hr/~fnajman/FLFNMC.pdf) · [Luca–Najman erratum](https://doi.org/10.1090/S0025-5718-2013-02696-8)

## Reduction to one block of nine integers

For a largest factorial of $(n-2)!$, a separate argument extends the bound to $10^{159}$. The project’s earlier reduction by jiyongparkphysics used the divisibility of the remaining product by the factorial of each of its prime factors and checked the gap-two case through $10^7$. Ken Clements has investigated a conditional approach through prime-complete products. The bounds proved here use the unconditional gap estimate and explicit residue calculations. [Gap-two proof and verifier](GapTwo.md) · [Earlier project reduction](https://github.com/lefttosolve2/open-math-agents/pull/31428) · [Clements’s conditional argument](https://kenclements.substack.com/p/beyond-binary-claims-mathematical-2cf)

Assume $e^{80}<n\le10^{120}$. Let $d=n-a_1$. The explicit Nair–Shorey inequality for an arbitrary number of factorial factors gives

$$
 d\le \left(\frac{1}{\log2}+0.2658\right)\log\log n<10.
$$

For exact numerical bounds, $\log2>2(1/3+1/81)=56/81$ follows from the positive series for $2\operatorname{arctanh}(1/3)$. The first 31 terms of the exponential series give $\exp(5/2)>10$ and $\exp(23/4)>300$. Thus $\log n < 120(5/2)=300$ and $(81/56+0.2658)(23/4)<10$. In particular, $2\le d\le9$.

Let $P=n(n-1)\cdots(n-d+1)=a_2!\cdots a_t!$. If $a_2\le100$, both $n-1$ and $n$ have all prime factors below 100. By Luca–Najman, the largest upper endpoint of such a pair is $9\,591\,468\,737\,351\,909\,376<2^{80}<e^{80}$. Hence $a_2\ge101$ and $101!\mid P$. Extending the block to nine positive integers preserves divisibility, so

$$
 101!\mid B_n,\qquad B_n=\prod_{i=0}^{8}(n-i).
$$

## Necessary congruences for nine consecutive integers

The valuation estimate below also follows from Farhi’s divisibility theorem for the least common multiple of an arithmetic progression. [Farhi, Theorem 2.3](https://www.numdam.org/item/10.1016/j.crma.2005.09.019.pdf)

Fix a prime $p\le101$. Choose $j\in\{0,\ldots,8\}$ maximizing $v_p(n-j)$. If $i\ne j$, then $p^{v_p(n-i)}$ divides both $n-i$ and $n-j$, hence divides $|i-j|$. It follows that

$$
  \sum_{i\ne j}v_p(n-i)\le v_p(j!(8-j)!)\le v_p(8!).
$$

If $101!\mid B_n$, this forces $v_p(n-j)\ge v_p(101!)-v_p(8!)$. Set $q_p=p^{v_p(101!)-v_p(8!)}$. Each modulus exceeds 8, so $n\bmod q_p\in\{0,\ldots,8\}$. It suffices to use the first fifteen primes. In order, their moduli are

$$
2^{90},3^{46},5^{23},7^{15},11^9,13^7,17^5,19^5,23^4,29^3,31^3,37^2,41^2,43^2,47^2.
$$

## Exhaustive calculation

Let $M$ be the product of the first twelve displayed moduli. For each such modulus $q$, form $b_q=(M/q)((M/q)^{-1}\bmod q)$. By the Chinese remainder theorem, every possible residue of $n$ modulo $M$ is uniquely

$$
  \sum_{q} i_q b_q\pmod M,\qquad 0\le i_q\le8.
$$

Here $M>10^{120}$, so at most one candidate per residue lies in $[9,10^{120}]$. Split the twelve moduli into two lists of six and form all $9^6=531\,441$ partial sums per list, reducing each partial sum into $[0,M)$. For a left sum $s$, binary searches in the sorted right sums find every $u$ satisfying either $9\le s+u\le10^{120}$ or $M+9\le s+u\le M+10^{120}$. These two intervals cover all representatives since $s+u<2M$. Apply the remaining moduli to these candidates.

| Largest prime used | Remaining endpoints in $[9,10^{120}]$ |
| --- | ---: |
| 37 | 3,140,920 |
| 41 | 16,866 |
| 43 | 97 |
| 47 | 0 |

It follows that $101!\nmid B_n$ for every $9\le n\le10^{120}$, which excludes any additional solution. Run `python all_gaps.py` to reproduce the counts and the rational estimates. The verifier also compares the residue algorithm with direct enumeration on four small examples and checks the four factorial identities exhaustively at $n=9,10,16$. A second implementation, `python check_join.py`, generates residues recursively for two interleaved groups of six primes, then solves a two-modulus CRT equation for each admissible pair. It reproduces all four counts.

## Lean verification of the congruence

For every block length, the Lean kernel verifies the congruence used by the sieve. If a factorial divides a block of consecutive positive integers, each required prime power divides a single member of the block after allowing for the factors contributed by the other members. The resulting restriction on the endpoint modulo that prime power is the condition tested in the Python verifier. The Lean source proves this for arbitrary primes and all admissible factorials, block lengths and endpoints. Its final theorem gives the fifteen explicit congruences used for the block of nine. [Lean source](BlockValuation.lean) · [Kernel output](block-axioms.txt)
