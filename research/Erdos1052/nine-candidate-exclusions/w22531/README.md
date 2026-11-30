# A third exclusion in the nine-candidate branch of Erdős 1052

Daniel Zagaynov, with OpenAI Codex.

Under the hypotheses of the nine-candidate branch of KevinBigham’s reduction, let $a=v_2(n)>64$. The repeated prime $w$ cannot be 22531. The argument covers each possible source of 7933, including an ordinary prime whose successor is divisible by 7933. Together with the earlier exclusions of 16519 and 21031, this leaves six possible values of $w$, namely 15391, 15619, 16651, 17029, 17839 and 18121. The full Erdős problem remains open. [Nine-candidate reduction](https://github.com/lefttosolve2/open-math-agents/pull/92981) · [Earlier supplier split](https://github.com/lefttosolve2/open-math-agents/pull/110002) · [Earlier two exclusions](../README.md)

## The exceptional prime is at least ten million

Write $a=2^s t$ with $t$ odd. The branch gives $64\mid a$, so $s\ge 6$. The Fermat number $F_s=2^{2^s}+1$ divides $2^a+1$ and is 2 modulo 3. It has a prime factor that is 2 modulo 3. This factor must be the exceptional repeated prime $z$. Indeed, 2 and 5 do not divide this Fermat number, every odd prime factor of the binary shift divides the unitary perfect number $n$, and the other repeated primes 3967 and 22531 are both 1 modulo 3.

The order of 2 modulo $z$ is exactly $2^{s+1}$, so $2^{s+1}\mid z-1$. For $2097153\le z<10^7$, this leaves $6\le s\le22$. Testing $2^{2^s}\equiv-1\pmod z$ in these arithmetic progressions, including composite candidates, gives just $(s,z)=(9,2424833)$. But $D=7455602825647884208337395736200454918783366342657$ also divides $F_9$. It is 2 modulo 3 and coprime to $5z$. A prime divisor of $D$ that is 2 modulo 3 contradicts the uniqueness of $z$. Hence $z\ge10^7$.

## The ordinary prime divisors

Let $P$ consist of the ordinary prime divisors of $n$ outside $K=\{3,5,7,19,31,223,607\}$ and the repeated primes 3967, 22531 and $z$. Every member of $P$ occurs to the first power, is at least 2224, and is 1 modulo 3. If $q\in P$, each odd prime dividing $q+1$ divides $n$. Two distinct such successors cannot share a simple odd prime divisor, since their product divides $2n$. The shifts that already supply 3, 5, 7, 19, 31, 607 and 8191 are listed in the earlier argument. [Ordinary factors and proof of the tail estimate](../README.md#ordinary-prime-divisors)

Apply the successor enumeration from the earlier argument with cutoff $X=10^{12}$, repeatable factors 3967 and 22531, and mandatory nodes 7933, 8191, 16381 and 19423. It yields a set $L$ of 180 candidate primes. If $q\in P$ is at most the cutoff, and every odd prime in $q+1$ is an available ordinary factor in $L\cup\{223\}$ or one of 3967 and 22531, then $q\in L$. The kernel checks this implication using explicit divisors for rejected candidates.

Here are the constants for controlling the sum of reciprocals of $P\setminus L$. Take $Z=10^7$, $R=185/10^9$, $g=2225/2224$, $J=(L\cup\{223\})\setminus\{3,5,7,19,31,607,8191\}$, and $S=\{3967,22531\}$. Put

$$U=\prod_{p\in J}(1+1/p)\prod_{p\in S}(1-1/p)^{-1}.$$

Let $V$ be the same product with each denominator $p$ replaced by $\lfloor p^{1/4}\rfloor$. The previously derived prefix estimate, applied in increasing order of the primes outside $L$, bounds each prefix by

$$g\left(3V/10^9 + U\frac{1/(3Z)+2/(3Z^2)}{1-Z^{-2}} + \frac{2U}{3(1-1/Z)}\frac{R}{1-R}\right)<R.$$

Consequently the contribution of all primes outside $L\cup K$, including the binary and repeated prime powers, is at most

$$\frac{(1+2^{-64})(1+3967^{-7})(1+22531^{-2})(1+Z^{-2})}{1-R}\le 1+190/10^9.$$

## Incompatible successors

The unitary-perfect identity requires the product over $P\cap L$, multiplied by the remaining contribution just bounded, to equal $2/\prod_{p\in K}(1+1/p)=4196191/4194304$. The following exclusions give a strictly smaller upper bound in every case. Each row multiplies $1+1/q$ over **all** 180 nodes except the indicated absent ones, then includes the full $1+190/10^9$ allowance.

| Case, in order | Ordinary nodes that must be absent |
|---|---|
| 63463 absent | 63463 |
| 63463 present, 1769281 absent | 1015423, 1769281 |
| Both present, 11535487 present | 180241 |
| Both present, 11535487 absent | 1015423, 7077127, 8123383, 8662657, 11535487, 17325313, 23070973 |

The first conflict comes from 7933 dividing the successors of both 63463 and 1015423. The second uses 223, which divides the successors of 1769281, 7077127 and 8662657. The third uses 90121, which divides the successors of 11535487 and 180241. An absent simple prime also excludes any node whose successor it divides. These rules give each row directly. The smallest of the four exact margins exceeds one part per billion. This contradicts the required unitary-perfect identity.

## Verification

Run `python3 verify.py` for a standard-library reproduction. It checks the small exceptional primes, trials all candidate nodes for primality, evaluates the tail estimate with exact fractions, and checks the finite incompatibility by two independent searches. Run `python3 replay.py /path/to/formal-conjectures` to replay the Lean files with the project’s pinned Lean 4.33.1 checkout. In `OutsideFactors.lean`, `successor_decomposition` proves from a genuine unitary-perfect number that each outside prime's successor factors as a power of 2, powers of the three repeated odd primes, and two disjoint squarefree products. The latter use available primes from the finite list and smaller outside primes. In `FinalIdentity.lean`, `false_of_unitaryPerfect_tail` derives a contradiction from the branch hypotheses and the bound $\sum_{q\in P\setminus L}1/q\le185/10^9$. `ActualTail22531.lean` proves this reciprocal bound for the actual outside primes of the branch. Its proof splits the successors into three classes. `RankinSmooth.lean` and `SmoothCutoff22531.lean` handle successors supported on powers of 2, 3967 and 22531 together with a squarefree product from the finite list. `ExceptionalSlice.lean` handles the additional factor contributed by a positive power of the exceptional prime, and `Predecessors.lean` bounds successors with a smaller outside prime divisor. `Prefix22531.lean` and `BranchTail22531.lean` combine these estimates for successive prefixes. `BranchInputs22531.lean` identifies the outside primes and proves their size and congruence bounds. `NineCandidate22531.lean` applies the seed cutoff and the unitary-perfect identity. The final theorem, `Erdos1052Outside22531.nine_candidate_excludes_22531` in `Exclusion22531.lean`, proves $w\ne22531$ directly from the nine-candidate branch hypotheses with $v_2(n)>64$.
