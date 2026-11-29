# Semiprimes divisible by their rank through 10¹⁷

Daniel Zagaynov, with OpenAI Codex · 29 November 2026

Let $S(x)$ count the positive semiprimes at most $x$, including prime squares. Martin Ehrenstein conjectured in October 2022 that the eighteenth semiprime divisible by its rank exceeds $10^{17}$. There are exactly seventeen examples through that bound. [OEIS A357741](https://oeis.org/A357741)

When a semiprime $k>4$ is divisible by $S(k)$, the quotient $k/S(k)$ must be prime. Indeed, $1<S(k)<k$, and every proper divisor greater than one of a semiprime is prime. We will show

$$
   \frac{1}{11}<\frac{S(x)}{x}<\frac17
   \qquad(10^{12}\le x\le 10^{17}).
$$

The quotient therefore lies strictly between the consecutive primes 7 and 11, excluding the whole interval.

## A bound for the semiprime count

Write $p_i$ for the $i$-th prime, $\pi(y)$ for the prime count through $y$, and $t=\pi(\sqrt{x})$. A semiprime with least prime factor $p_i$ has a unique form $p_i q$, where $p_i\le q\le x/p_i$. Consequently

$$
  S(x)=\sum_{i=1}^{t}\bigl(\pi(x/p_i)-i+1\bigr).
$$

Take one of the intervals $[a,b]$ in the table below and let $r=\pi(\sqrt a)$. Every summand in this identity is nonnegative. For a lower bound retain just the first $r$ summands. For an upper bound drop the index correction and extend the resulting positive bound to primes through $\sqrt b$. Dusart proved $\pi(y)\ge y/(\log y-1)$ for $y\ge5393$, and $\pi(y)\le y/(\log y-1.1)$ for $y\ge60184$. Every argument $x/p_i$ in the original sum is at least $\sqrt x\ge10^6$. Monotonicity of the logarithm gives the uniform bounds

$$
\sum_{p\le\sqrt a}\frac{1}{p(\log b-\log p-1)}-\frac{r(r-1)}{2a}
 \ \le\ \frac{S(x)}{x}\ \le\ 
\sum_{p\le\sqrt b}\frac{1}{p(\log a-\log p-1.1)}.
$$

The sums extend over primes, and every denominator in these intervals is positive. [Pierre Dusart, *Estimates of Some Functions Over Primes without R.H.*, Theorem 6.9](https://arxiv.org/abs/1002.0442)

| Lower endpoint | Upper endpoint | Lower bound for $10^4 S(x)/x$ | Upper bound for $10^4 S(x)/x$ |
|---:|---:|---:|---:|
| $10^{12}$ | $2\cdot10^{12}$ | 1245 | 1392 |
| $2\cdot10^{12}$ | $4\cdot10^{12}$ | 1225 | 1365 |
| $4\cdot10^{12}$ | $8\cdot10^{12}$ | 1205 | 1339 |
| $8\cdot10^{12}$ | $10^{13}$ | 1211 | 1302 |
| $10^{13}$ | $10^{14}$ | 1104 | 1346 |
| $10^{14}$ | $10^{15}$ | 1054 | 1266 |
| $10^{15}$ | $10^{16}$ | 1009 | 1195 |
| $10^{16}$ | $10^{17}$ | 968 | 1133 |

The table follows by sieving primes through $\lfloor\sqrt{10^{17}}\rfloor=316227766$. The verifier `high.py` groups each prime in the interval $[2^j,2^{j+1})$. In a lower bound for the sum it uses $j\log2\le\log p$, and in an upper bound it uses $\log p<(j+1)\log2$. It encloses each reciprocal with multiples of $10^{-15}$, always rounding outward. The only logarithms required are bounded by $0.693<\log 2<0.694$ and $2.302<\log 10<2.303$. The same verifier establishes these four inequalities with positive-term rational series and a geometric remainder bound. The smallest lower entry and largest upper entry give $968/10000>1/11$ and $1392/10000<1/7$.

## The seventeen smaller terms

Lucas A. Brown reported an exhaustive check up to 8,040,423,200,947 in 2022. His computation covers the entire initial interval below $10^{12}$. The seventeen terms are

```
4 6 9 21 33 129 159
3066835 3067195 3067255 3067615 3067745 3068045
44690978227 44690978647 44690978983 44690979529
```

The result follows from this small-range count and the exclusion above. [Brown’s original search](https://github.com/lucasaugustus/oeis/blob/main/semiprimemods.py) · [OEIS A357741](https://oeis.org/A357741)

The independent verifier `low.cpp` works on intervals $(a,b]$. It counts semiprimes at the endpoints by the exact prime-pair identity. For $a\ge4$, a solution has a quotient in $[(a+1)/S(b),\ b/S(a)]$. If this quotient interval contains no prime, the verifier discards the entire interval of candidate semiprimes. Otherwise the program bisects it or factors every number in it by a segmented sieve. Any residual factor after removing primes up to $\sqrt b$ is prime or one. The verifier also checks that the number of semiprimes in each segment equals the difference of the two independently computed ranks.

To obtain all prime counts for one rank query at $x$, `low.cpp` initializes each count at $y-1$ for $2\le y\le\sqrt{x}$ and for $y=\lfloor x/i\rfloor$ with $1\le i\le\sqrt x$. At each sieving prime $p$, it subtracts the previous count at $\lfloor y/p\rfloor$ minus the count at $p-1$, whenever $y\ge p^2$. This removes exactly the composites whose least prime factor is $p$. Updating in decreasing $y$ keeps all the counts on the right at their preceding values. The set of indices is closed under the required floor divisions.

The verifier reproduced all seventeen terms and found $S(10^{12})=131126017178$. It made 1,058 exact rank queries and directly factored 35,600,000 candidate integers in the intervals left after pruning. Its final output line is

```
COVER 1000000000000 rank 131126017178 rank_calls 1058 factored 35600000
```

The two verifiers run with Python 3 and a C++17 compiler.

```sh
python3 high.py
c++ -O3 -std=c++17 low.cpp -o low
./low 1000000000000
```
