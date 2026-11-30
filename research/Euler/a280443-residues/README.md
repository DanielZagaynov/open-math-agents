# Prime divisors of A280443

Daniel Zagaynov, with OpenAI Codex · November 29, 2026

Meijer and Abate observed eight repeating prime factors in A280443 and conjectured that its terms exceed 1 eventually. We derive the residue classes for **every odd prime**. The resulting polynomial formula proves all eight observed divisibility progressions and shows that any proof of the eventual lower bound must allow arbitrarily large prime divisors. [OEIS A280443](https://oeis.org/A280443)

Write $E_k$ for the signed Euler number of index $2k$, so that $\operatorname{sech}u=\sum_{k\ge0} E_k u^{2k}/(2k)!$. Define $c_n$ by

$$
C(X)=\sum_{n\ge0}c_n X^n
 =\exp\!\left(\sum_{k\ge1}\frac{(-1)^k E_k}{2k}X^k\right).
$$

The sequence divides the numerator of $c_n$ by the numerator of $c_n/(2n)!$, with rationals in lowest terms. The OEIS entry gives this series and the registered Lean statement gives its equivalent coefficient recurrence. [A280442](https://oeis.org/A280442) · [Project statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a280443.lean)

## The residue polynomial

Fix an odd prime $p$, set $T=(p-1)/2$, and work over $\mathbb F_p$. All $c_n$ have denominators prime to $p$. Their generating function satisfies

$$
C(X)\equiv \frac{Q_p(X)}{1-(-X)^T},\qquad
Q_p(X)=\prod_{\substack{0\le j<T\\j\text{ odd}}}
          (1+(2j+1)^2X)^2 .
$$

**Proof.** Put $E_0=1$. For an odd integer $m=p^L$ define the finite moments $U_{k,m}=\sum_{j=0}^{m-1}(-1)^j(2j+1)^{2k}$. The finite geometric series gives the identity of rational formal series

$$
\sum_{j=0}^{m-1}(-1)^j e^{(2j+1)u}
 =\frac{1+e^{2mu}}{2}\operatorname{sech}u .
$$

Extract the coefficient of $u^{2k}$ and multiply by $(2k)!$. The term from the constant coefficient of $(1+e^{2mu})/2$ gives $E_k$. Every other summand is a binomial coefficient times an integer Euler number times $(2m)^h/2$ for some $h\ge1$. Thus $U_{k,m}\equiv E_k\pmod{p^L}$.

Consider the series

$$
C_m(X)=\prod_{j=0}^{m-1}(1+(2j+1)^2X)^{-(-1)^j/2}.
$$

Each coefficient of $C_m$ lies in $\mathbb Z[1/2]$. Indeed, the coefficients of $(1+Y)^{-1/2}$ are $(-1)^a\binom{2a}{a}/4^a$, and multiplication by $1+Y$ gives the positive half power. Taking its formal logarithm gives the defining logarithm of $C$ with $U_{k,m}$ in place of $E_k$.

For each fixed $n$, the scaled coefficient $b_n=2^n n!c_n$ is an integer polynomial in the moments $E_1,\ldots,E_n$. Logarithmic differentiation gives $b_0=1$ and

$$
b_n=\sum_{k=1}^n(-1)^k E_k 2^{k-1}\frac{(n-1)!}{(n-k)!}\,b_{n-k}.
$$

The same polynomial therefore evaluates $2^n n![X^n]C_m$ from the finite moments. Choose $L>v_p(2^n n!)$. Their congruence gives $v_p(c_n-[X^n]C_m)\ge1$, using $v_p(0)=+\infty$. This proves that $c_n$ is $p$-integral and has the same residue as the finite product. This argument works one coefficient at a time.

In the finite product, group the indices $j$ by their residues $s$ modulo $p$. Since $m/p$ is odd and $p$ is odd, the alternating signs in each class sum to $(-1)^s$. Thus the reduced product agrees with the one for $m=p$. The residues $s$ and $p-1-s$ have matching parity and matching values of $(2s+1)^2$. The middle residue has $2s+1=0$ in the field. Pairing the remaining factors gives

$$
C(X)\equiv\prod_{s=0}^{T-1}(1+(2s+1)^2X)^{(-1)^{s+1}} .
$$

The $T$ odd representatives $1,3,\ldots,p-2$ contain exactly one member of every pair $\{a,-a\}$ of nonzero residues. Their squares are the $T$ distinct roots of $Y^T-1$. Consequently the product of all $T$ linear factors is $1-(-X)^T$. Multiplying the numerator and denominator of the preceding expression by the product over odd $s$ gives the claimed formula.

## Reading off the factors

Since $E_1=-1$, the recurrence gives $b_n\equiv b_{n-1}\equiv1\pmod2$ for $n\ge1$. Hence $c_n$ is nonzero and its reduced numerator is odd. If $c_n=u/v$ in lowest terms, cancellation gives

$$
a(n)=\gcd(|u|,(2n)!).
$$

For $n\ge1$, write $n=i+hT$ with $1\le i\le T$. Define $q_i=[X^i]Q_p$ and $q_0=1$. Since $\deg Q_p\le T$, expansion of the denominator gives

$$
c_n\equiv(-1)^{Th}
 \begin{cases}
 q_i,&1\le i<T,\\
 q_T+(-1)^T,&i=T .
 \end{cases}
$$

An odd $p$ divides $a(n)$ exactly when $p\le2n$ and the displayed residue vanishes. This proves periodicity of the divisibility test with period dividing $T$ from $n\ge\lceil p/2\rceil$ onward. The formula also handles $p=3$, where the endpoint term matters.

| Prime | $T$ | All vanishing residues of $n$ modulo $T$ |
|---:|---:|---:|
| 11 | 5 | 2 |
| 17 | 8 | 5 |
| 23 | 11 | 4 |
| 43 | 21 | 7 |
| 73 | 36 | 5 |
| 101 | 50 | 8 |
| 89 | 44 | 16 |
| 83 | 41 | 24 |

Products can have more than one listed factor. For example, $a(37)$ has both 11 and 17. The table gives **divisibility** along each progression. Inclusion–exclusion gives density $12829/28413$ for indices at which at least one of the eight primes divides $a(n)$. A compatible collection of residue classes has intersection density equal to the reciprocal of the least common multiple of its moduli, by the Chinese remainder theorem. Incompatible collections contribute zero.

For any finite set of odd primes choose $n\equiv1$ modulo the least common multiple of their periods $T$. Then $c_n$ is congruent to $c_1=1/2$ up to a sign at each of those primes. Thus infinitely many indices avoid any prescribed finite set of prime factors. Conversely, the eventual nonunit conjecture would follow if the vanishing classes across **all** odd primes $p\le2n$ contain every sufficiently large $n$. The latter covering question remains open.

Run `python verify.py` with Python 3.9 or later and assertions enabled to reproduce the table and its combined density. The script also evaluates the defining recurrence independently through $n=192$ and compares every coefficient modulo each odd prime through 383. [Verification script](verify.py)
