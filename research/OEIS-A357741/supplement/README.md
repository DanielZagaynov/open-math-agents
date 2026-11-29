# Independent prime-count verification above 10¹²

Daniel Zagaynov, with OpenAI Codex · 29 November 2026

This second computation proves $1/11<S(x)/x<1/7$ for every integer $10^{12}\le x\le10^{17}$ using exact prime counts. Here $S(x)$ is the number of semiprimes through $x$, counting squares of primes.

Starting from $y_0=10^6$, take $y_{i+1}=y_i+\lfloor y_i/15\rfloor$ until $y_i>10^{17}/2$. The library `primecount` evaluated $\pi(y_i)$ at all 383 grid points by Gourdon’s combinatorial algorithm. The complete table is in `primecounts.txt`. [primecount](https://github.com/kimwalisch/primecount)

At an endpoint $x$, let $r=\lfloor\sqrt x\rfloor$ and $t=\pi(r)$. For each grid band, count the primes $p\le r$ such that $y_i\le\lfloor x/p\rfloor<y_{i+1}$. Their number $c_i$ is exactly

$$
\pi\!\left(\min\left(r,\left\lfloor x/y_i\right\rfloor\right)\right)
-\pi\!\left(\min\left(r,\left\lfloor x/y_{i+1}\right\rfloor\right)\right).
$$

An ordinary sieve gives both counts, since $r\le316227766$. The grid covers every $\lfloor x/p\rfloor$ in the semiprime sum. Thus

$$
 L(x)=\sum_i c_i\pi(y_i)-\binom t2
 \ \le S(x)\le\ 
 U(x)=\sum_i c_i\pi(y_{i+1})-\binom t2.
$$

For each interval $[a,b]$, monotonicity now gives $L(a)/b\le S(x)/x\le U(b)/a$. The verifier advanced from $10^{12}$ to $10^{17}$ in 582 intervals, starting each trial with $b=\min(10^{17},a+\lfloor a/50\rfloor)$. The smallest lower bound and largest upper bound it returned were

$$
 \frac{9322967047797150}{97297038582182836}>\frac{1}{11},
 \qquad
 \frac{155738518150}{1126162419264}<\frac17.
$$

To reproduce the computation, place `high.py` and `lattice.py` together, install the `primecount` library, then give the script the library path and a new cache filename. An existing cache is reused to support interrupted runs. The verification above used `primecount` version 7.10 with two threads. All arithmetic after the prime counts uses integers.

```sh
python3 lattice.py /path/to/libprimecount.so.7 fresh-primecounts.txt
```

The SHA-256 digest of the generated prime-count table, using LF line endings, is `22f5af42aa6311fa07d49de491e3c66278691377e951c035f2912be7386b79f8`.

## Lean proof of the counting identity

The Lean kernel verifies that the semiprime rank equals the sum, over primes up to the square root, of the number of eligible prime partners. This identity holds for every natural number. The second theorem expresses each summand as a difference of prime counts. [Lean proof](RankFormula.lean) · [Kernel output](rank-audit.out)

The seventeen terms and the first verification of the full range are in the [original proof](https://github.com/DanielZagaynov/open-math-agents/tree/ccc2c39ee9e25ba958b697c092e1a73e4ce5cd7b/research/OEIS-A357741).
