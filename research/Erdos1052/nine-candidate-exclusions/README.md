# Two exclusions in the nine-candidate reduction of Erdős 1052

Daniel Zagaynov · computer-assisted proof

For the nine-prime child of the reduction contributed by KevinBigham and The HOMIES BOARD, suppose $64<v_2(n)$. The exceptional repeated prime $w$ cannot equal $16519$ or $21031$, regardless of its exponent and regardless of which factor supplies $7933$. This leaves $15391,15619,16651,17029,17839,18121,22531$ in this branch. [Nine-candidate reduction](https://github.com/lefttosolve2/open-math-agents/pull/92981)

Earlier work restricted this list to seven in a subcase where a repeated prime supplies $7933$. A parallel reduction distinguishes that source from a simple supplier and retains all nine exceptional primes in its simple-supplier statement. The argument below also covers the simple-supplier case. [Repeated-supplier subcase](https://github.com/lefttosolve2/open-math-agents/pull/101894) · [Parallel nine-candidate reduction](https://github.com/lefttosolve2/open-math-agents/pull/81044) · [Supplier split](https://github.com/lefttosolve2/open-math-agents/pull/110002)

Run `python verify.py` with Python 3.9 or later to regenerate both prime lists and replay the numerical bounds using exact fractions. Run `python check_lean.py /path/to/formal-conjectures` with the project’s pinned Lean 4.33.1 checkout to replay the independent kernel certificates.

- `FiniteClosure.lean` proves directly from the factorization of $q+1$ that each eligible prime $q\le10^{12}$ with the prescribed ordinary factors belongs to its candidate list. It checks integer divisor witnesses for rejected candidates.
- `NumericalBounds.lean` verifies both the inductive tail inequality and the final strict abundancy inequality for each list.
- `PrimePrefix.lean` and `QuarterBounds.lean` prove the supporting subset, geometric-series, dyadic, fourth-root, and induction inequalities. The argument below connects the prime factors of an actual unitary perfect number to those inequalities. A single Lean theorem making that connection remains open.

## Ordinary prime divisors

Write $K=\{3,5,7,19,31,223,607\}$, and let $P$ consist of the odd prime divisors of $n$ outside $K$ and the three repeated odd primes. Each $q\in P$ has exponent one, satisfies $q\ge2224$, and is $1\pmod3$. The three repeated primes are $3967,w,z$ with $z\ge2097153$ and $z\equiv2\pmod3$. Both $3967$ and $w$ are $1\pmod3$.

The unitary-perfect relation gives $\prod_{p\mid n}(1+p^{v_p(n)})=2n$. Since $q\in P$ is simple, every odd prime factor of $q+1$ divides $n$. Every simple odd prime can occur at most once in the product of the $q+1$ factors. The following divisors have already been supplied, so no additional simple prime can supply them.

| Divisor already supplied | Source |
|---:|---:|
| 3 | $5+1$ |
| 5 | $19+1$ |
| 7 | $223+1$ |
| 19 | $607+1$ |
| 31 | $3967^{v_{3967}(n)}+1$, since the exponent is odd |
| 607 | $19423+1$ |
| 8191 | $16381+1$ |

The hypotheses require $7933,8191,16381,19423\in P$.

## Finite enumeration

Set $X=10^{12}$. Start the set $L$ with those required members of $P$. Take $J=(L\cup\{223\})\setminus D$, where $D$ is the set of already supplied divisors in the table. Put $S=\{3967,w\}$. Generate every odd product $d\le(X+1)/2$ using each element of $J$ at most once and arbitrary powers of the primes of $S$. For every $b\ge1$ for which $q=2^b d-1\le X$, add $q$ to $L$ if $q\ge2224$, $q\equiv1\pmod3$, $q\notin S$, and it passes the listed strong probable-prime tests. Repeat until $L$ stabilizes. The tests discard a number only when it cannot be prime. Accepting a composite enlarges the bound.

An **outside prime** is a prime in $P\setminus L$. If such a prime $q$ has $q+1$ with no outside prime factor and no factor $z$, then $q>X$. Otherwise the enumeration would have included it. Every outside prime factor of $q+1$ is smaller than $q$, since it is odd and $q+1$ is even.

## Bound on outside primes

For $s>0$ define

$$U_s=\prod_{p\in J}(1+p^{-s})\prod_{p\in S}(1-p^{-s})^{-1}.$$

For a fixed admissible odd part $d$, the parity of $b$ in $q+1=2^b d$ is determined by $q\equiv1\pmod3$. Thus the sum of $(2^b)^{-s}$ over allowed $b\ge1$ is at most $C_s=2^{-s}/(1-4^{-s})$. In particular $C_1=2/3$ and $C_{1/4}<3$. Since $q\ge2224$, $1/q\le g/(q+1)$ with $g=2225/2224$.

Order the actual outside primes increasingly. Assume their sum of reciprocals before some index is $T<R$. To bound the entire prefix through that index, group its members into three classes.

1. If $q+1$ has no outside factor and no $z$ factor, then $q>X$. Using $(q+1)^{-1}\le X^{-3/4}(q+1)^{-1/4}$, the sum of $1/(q+1)$ in this class is at most $3U_{1/4}/10^9$.
2. Suppose $q+1$ has a $z$ factor and no outside factor. All remaining odd factors are $1\pmod3$. When $v_z(q+1)$ is odd, $b$ must be positive and even, and its dyadic reciprocal weights sum to $1/3$. For a positive even power of $z$ the sum is $2/3$. With $Z=2097153$, this class contributes at most $B=U_1(1/(3Z)+2/(3Z^2))/(1-Z^{-2})$.
3. If $q+1$ has an outside factor, all such factors come from earlier indices and have exponent one. The sum of the reciprocal weights of their nonempty subsets is $\prod(1+1/p)-1\le T/(1-T)$. This follows by expanding the geometric series in $T$. Summing over the allowed dyadic weights, finite set $J$, and repeated primes gives an upper bound $(2/3)U_1 H T/(1-T)$ where $H=(1-1/Z)^{-1}$.

Each product counts every eligible prime in its class at least once. All of the bounds allow unrelated candidates to coexist and therefore also apply when some candidates are incompatible. The full prefix sum is at most

$$g\left(3U_{1/4}/10^9+B+\frac23 U_1 H\frac{R}{1-R}\right).$$

For each row below the verifier checks this upper bound is less than $R$, using $p^{-1/4}\le1/\lfloor\sqrt[4]{p}\rfloor$. Induction now bounds the sum of *all* outside reciprocal primes by $R$.

## Contradiction

Writing $b=v_{3967}(n)$, $e=v_w(n)$, $f=v_z(n)$, the unitary-perfect relation requires

$$\prod_{q\in P}(1+1/q)(1+2^{-a})(1+3967^{-b})(1+w^{-e})(1+z^{-f})
=\frac{2}{\prod_{p\in K}(1+1/p)}=\frac{4196191}{4194304}.$$

The left side is bounded above by $\prod_{q\in L}(1+1/q)/(1-R)$ times the repeated-prime factors, which we bound using $a\ge64$, $b\ge7$, $e,f\ge2$, and the stated lower bound for $z$. The verifier obtains these rational bounds. Every gap is the required right side minus that upper bound.

| $w$ | Number of elements of $L$ | $10^9R$ | Lower bound on $10^9$ times the gap |
|---:|---:|---:|---:|
| 16519 | 179 | 630 | 1151 |
| 21031 | 184 | 630 | 45 |

Both positive gaps contradict the required equality. The other seven candidates remain in this reduction.
