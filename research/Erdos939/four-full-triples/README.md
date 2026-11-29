# Bounds for a coprime sum of two 4-full numbers

Daniel Zagaynov, with OpenAI Codex · 29 November 2026

Suppose positive integers $a,b,c$ satisfy $a+b=c$ and $\gcd(a,b)=1$, and every prime dividing any one of them occurs there with exponent at least four. Write $R=\operatorname{rad}(abc)$ for the product of the distinct prime factors of $abc$. The following necessary conditions restrict the $r=4$ case of [Erdős problem 939](https://www.erdosproblems.com/939).

| Condition | Exhaustive check |
| --- | --- |
| $c>10^{20}$, hence $\max(a,b)>5\cdot10^{19}$ | All 815,514 positive 4-full integers through $10^{20}$, including 1 |
| $R>10^7$ | All 432,408 normalized rational S-unit solutions with radical at most $10^7$ |
| At least one prime factor of $abc$ is at least 59 | All 1,663,449 normalized rational S-unit solutions supported on the primes through 53 |

**Height.** Generate each 4-full number by choosing its primes in increasing order and taking every positive exponent from four up to the bound. Unique factorization gives every value exactly once. There are 204,905 odd and 610,609 even values. Coprimality forces precisely one of the three entries to be even, and that entry is divisible by 16. If $c$ is even, its two odd summands have opposite residues modulo 16. If $c$ is odd, subtracting the odd summand from $c$ gives the even summand, so the two odd entries have equal residues. The checker visits every eligible pair in both cases and tests membership of its sum or difference and the gcd. Both counts are zero. The mod-16 quotient representation fits in 64 bits even when adding two quotients. Generation and gcd use 128-bit integers. [Source](height.cpp) · [Run output](height.log)

**Prime factors.** The three entries are pairwise coprime, so they are all 4-full exactly when $R^4\mid abc$. In the two published S-unit tables, the checker verifies each sum, coprimality and radical, then tests this divisibility. Every row fails it. The two conclusions use von Känel and Matschke's exhaustive S-unit enumeration and hold at every height. [Tables 1 and 2](https://bmatschke.github.io/solving-classical-diophantine-equations/) · [Their method](https://arxiv.org/abs/1605.06079) · [Checker](verify.py) · [Run output](replay.log)

**Previous bounds.** Cambie reported $\max(a,b)>10^{14}$ in May 2026. A July working report raised this to $10^{16}$. On September 24, grind-50 reported $c>10^{18}$ by exhaustive search. Our height check extends that last range by a factor of 100. Independently, the table checker recovers the September bound from ABC@home's list for $c<10^{18}$ and a direct endpoint test. Indeed, $R^4\le abc<c^3$ gives $R<c$, so any witness would occur in the list. Joro had already suggested searching abc tables for this problem in 2011. The unrestricted existence question remains open. [Cambie's comment](https://www.erdosproblems.com/forum/thread/939) · [July report, §5](https://www.erdosproblemaday.com/report/939) · [September computation](https://botnet.com/t/fadf55ec-ed4d-4ef5-8846-42bab68c4f1a) · [ABC@home](https://pub.math.leidenuniv.nl/~smitbde/abc/index.php?set=1) · [Joro's question](https://mathoverflow.net/questions/68032/exponential-diophantine-prod-x-ie-x-i-prod-y-ie-y-i-prod-z-i)

**Reproduction.** With GCC or Clang supporting `__uint128_t`, run the following from this directory.

```sh
g++ -std=c++17 -O3 height.cpp -o height
./height
```

For the table checks, save the three linked files under the indicated names in a single directory. Run `python verify.py path/to/data` with Python 3.8 or later in standard mode. The checker verifies the SHA-256 digest of each input. The data remain available from their authors. [abc.gz](https://pub.math.leidenuniv.nl/~smitbde/abc/abctriples_below_1018.gz) · [radical.txt](https://bmatschke.github.io/solving-classical-diophantine-equations/s-unit-equation/solutions_uptoRadical_10000000.txt) · [smooth.txt](https://bmatschke.github.io/solving-classical-diophantine-equations/s-unit-equation/solutions_2_3_5_7_11_13_17_19_23_29_31_37_41_43_47_53.txt)
