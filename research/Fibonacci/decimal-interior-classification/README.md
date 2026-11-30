# The complete decimal Fibonacci interior sequences

Daniel Zagaynov, with AI assistance · 29 November 2026

Let $F_0=0,\ F_1=1,\ F_{n+2}=F_{n+1}+F_n$. Delete the first and last digits of a decimal integer and read the remainder as an integer, counting an empty remainder as zero. For an integer with at least two digits, read its first and last digits together to obtain its exterior. A single-digit integer is its own exterior.

**Theorem.** In Fibonacci-index order, the numbers with a Fibonacci interior are
$$
0,1,1,2,3,5,8,13,21,34,55,89,233,610,987.
$$
Among these, the numbers with a Fibonacci exterior as well are precisely the initial segment ending at $89$. In particular the complete lists agree with the terms tabulated in OEIS A077371 and A077373. The duplicate $1$ comes from $F_1=F_2$. The entries were introduced by Amarnath Murthy in 2002. Manfred Scheucher verified the first list up to $10^{10000}$ in 2015. [A077371 source](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A077/A077371.seq) · [A077373 source](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A077/A077373.seq)

## Two nonzero expressions

It suffices to bound $n$ when $n\ge20$. Write $F_n$ with $t+1$ digits. Let $d$ be its leading digit and $e$ its final digit. If the interior is Fibonacci, take its index $m=0$ for zero and $m\ge2$ for a positive value. Decimal place value gives
$$
F_n=d10^t+10F_m+e,\qquad 1\le d\le9,\quad 0\le e\le9.
$$
This also allows arbitrarily many leading zeros in the interior. Since $10^t\le F_n\le 2^n$, we have $t\le n$. Put $r=n-m$. For $m\ge2$, monotonicity and
$F_{m+4}=5F_m+3F_{m-1}\le8F_m< F_n$ give $r\ge5$. For $m=0$ this holds since $n\ge20$.

Let $\alpha=(1+\sqrt5)/2$, $\beta=(1-\sqrt5)/2$. Binet's formula gives
$$
\alpha^n=\sqrt5d10^t+10\alpha^m+\beta^n-10\beta^m+\sqrt5 e .
$$
The last three terms have absolute sum less than $32$. Since $\alpha^m\ge1$, we obtain
$$
0<|\Lambda_1|<42\alpha^{-r},\qquad
\Lambda_1=\frac{\sqrt5d10^t}{\alpha^n}-1.
\tag{1}
$$
Nonvanishing follows by taking absolute norms in $\mathbb Q(\sqrt5)$. The denominator has absolute norm $1$ and the numerator has absolute norm $5d^2 10^{2t}$.

Since $\alpha^r\ge\alpha^5>11$, we have $\alpha^r-10>\alpha^r/11$. From the same Binet equation it follows that
$$
0<|\Lambda_2|<400\alpha^{-n},\qquad
\Lambda_2=\frac{\sqrt5d10^t}{\alpha^m(\alpha^r-10)}-1 .
\tag{2}
$$
Indeed, the numerator of the difference has absolute value below $32$, and $11\cdot32<400$. The norm of $\alpha^r-10$ is
$$
(-1)^r-10(\alpha^r+\beta^r)+100\equiv (-1)^r\pmod 5.
$$
Here $\alpha^r+\beta^r$ is an integer by the Lucas recurrence. The numerator norm is divisible by $5$; the denominator norm is prime to $5$. This proves the second nonvanishing.

## An effective bound for every solution

We use the real-field case of Matveev's theorem as stated by Bugeaud, Mignotte and Siksek. For positive $\gamma_i$ in a real number field of degree $D$, integer exponents $b_i$, and nonzero $\Lambda=\prod_{i=1}^k\gamma_i^{b_i}-1$, take $B\ge\max(1,|b_i|)$ and $A_i\ge\max(Dh(\gamma_i),|\log\gamma_i|,0.16)$, where $h$ is absolute logarithmic height. Then
$$
\log|\Lambda|>
-1.4\cdot30^{k+3}k^{4.5}D^2(1+\log D)(1+\log B)\prod_i A_i .
$$
All logarithms are natural. With $D=2$ and $k\le3$, the constant preceding $(1+\log B)\prod A_i$ is less than $2\cdot10^{12}$. [Bugeaud–Mignotte–Siksek, *Annals of Mathematics* 163 (2006), Theorem 9.4](https://oerior.uniud.it/wp-content/uploads/2018/12/BugeaudMignotteSiksek2006a.pdf#page=21)

For (1) take $(\gamma_i)=(\alpha,10,d\sqrt5)$, $B=n$ and $(A_i)=(1,5,7)$. Indeed $2h(\alpha)=\log\alpha$, $2h(10)=2\log10$ and $2h(d\sqrt5)=2\log(d\sqrt5)<7$. For $H=1+\log n$ this gives $\log|\Lambda_1|>-10^{14}H$. Taking logarithms in (1), and using $\log\alpha>0.48$, yields
$$
r<3\cdot10^{14}H .
\tag{3}
$$

For (2) take $(\gamma_i)=(\alpha,10,\xi)$ with $\xi=d\sqrt5/(\alpha^r-10)>0$, $B=n$ and $(A_i)=(1,5,r+20)$. A factor with zero exponent can be omitted. The standard height inequalities $h(xy),h(x/y)\le h(x)+h(y)$ for nonzero $x,y$, and $h(x+y)\le h(x)+h(y)+\log2$, give
$$
2h(\xi)\le 2\log(9\sqrt5)+r\log\alpha+2\log10+2\log2<r+20.
$$
For every positive $x\in\mathbb Q(\sqrt5)$, $|\log x|\le 2h(x)$, by applying the definition of height to $x$ and $x^{-1}$. Thus $\log|\Lambda_2|>-10^{13}(r+20)H$. From (2), (3), and $\log400<6$, we get
$$
n<\frac{6+10^{13}(3\cdot10^{14}H+20)H}{0.48}
  <10^{28}H^2 .
$$
The function $x/(1+\log x)^2$ increases for $x>e$. At $x=10^{40}$, $1+\log x<100$, so $x/(1+\log x)^2>10^{36}$. Consequently every solution has $n<M=10^{40}$.

## Reduction to 325 indices

Put
$$
\theta=\frac{\log\alpha}{\log10},\qquad
\mu_1(d)=\frac{\log(d\sqrt5)}{\log10},\qquad
\mu_2(d,r)=\frac{\log(d\sqrt5)-\log(\alpha^r-10)}{\log10}.
$$
For $r\ge12$ the right-hand side of (1) is below $1/2$. Applying $|\log(1+x)|\le2|x|$ on $|x|\le1/2$ gives
$$
|n\theta-t-\mu_1(d)|<100\alpha^{-r}.
\tag{4}
$$
For $n\ge20$ the right-hand side of (2) is below $1/2$, giving
$$
|m\theta-t-\mu_2(d,r)|<1000\alpha^{-n}.
\tag{5}
$$

For any integers $p,q$ with $q>0$, let $\|x\|$ denote the distance to the nearest integer and put
$\epsilon(\mu)=\|q\mu\|-M|q\theta-p|$.
If $0\le k\le M$ and $|k\theta-t-\mu|<A\alpha^{-w}$, then
$$
\epsilon(\mu)<qA\alpha^{-w}.
\tag{6}
$$
To see this, compare $q\mu$ with the integer $kp-qt$ and use the triangle inequality.

For both reductions use the same integers
$$
\begin{aligned}
p&=210498230315794756792066093874354823418085123,\\
q&=1007228131118228541928800004605047203291217506.
\end{aligned}
$$
The accompanying integer-arithmetic certificate verifies the following bounds.

| Offsets | Number of offsets | Lower bound for every $\epsilon$ | Further verified inequality |
|---|---:|---:|---|
| $\mu_1(d)$, $1\le d\le9$ | 9 | $98772982/10^9$ | $\epsilon\,\alpha^{275}>100q$ |
| $\mu_2(d,r)$, $1\le d\le9,\ 5\le r<275$ | 2430 | $452151/10^9$ | $\epsilon\,\alpha^{325}>1000q$ |

The first row with (4) and (6) rules out $r\ge275$. The second row with (5) and (6) then rules out $n\ge325$. Thus $n=0,\ldots,324$ includes every possible solution.

## Replaying the finite certificate

Run `python verify.py` using Python 3.9 or later with assertions enabled. The verifier uses integers throughout. Every endpoint is an integer multiple of $2^{-640}$ and all interval bounds are rounded outward. Integer square root encloses $\sqrt5$; repeated multiplication encloses $\alpha^r$. For logarithms the program first writes $x=2^k y$ with $1\le y<2$, then sums 240 terms of
$$
\log y=2\sum_{j\ge0}\frac{z^{2j+1}}{2j+1},\qquad z=\frac{y-1}{y+1}\le\frac13.
$$
The unsummed positive tail is at most $(9/4)3^{-481}<2^{-640}$. The same series with $z=1/3$ encloses $\log2$. To bound $\|q\mu\|$ on an interval in one unit cell, the program takes the smaller distance of the two ends to the boundaries of the cell. If the interval crosses an integer it uses the lower bound zero. The Euclidean algorithm supplies candidate $p,q$ from a rational approximation to $\theta$. The validity of (6) requires only the interval checks on the chosen pair.

Finally the verifier generates $F_0,\ldots,F_{324}$ by their recurrence, strips the two exterior digits, and tests membership in these generated values. Every tested interior and exterior is at most its input, so later Fibonacci numbers cannot change a failed membership test. The three qualifying numbers with at least three digits are $233,610,987$, with interiors $3,1,8$ and exteriors $23,60,97$, respectively. None of those three exteriors is Fibonacci. This proves both asserted lists.

An independent replay in `audit_decimal.py` fixes $p,q$ in advance, uses outward-rounded decimal intervals at 110-digit precision, computes the Fibonacci numbers by fast doubling, and extracts their digits by integer division. It verifies both lower bounds for $\epsilon$ and both final lists. Both scripts require only the Python standard library.

## Prior work and verification status

Banks and Luca's Theorem 1 proves finiteness for fixed-length concatenations whose nonzero blocks belong to the same binary recurrence, with optional zero padding. Their effective Fibonacci computation treats two Fibonacci blocks. Erduvan's three-block theorem requires Fibonacci blocks with the middle index at most the leading block's index, or Lucas blocks with the same restriction. Here the outer blocks are single arbitrary decimal digits, and the middle Fibonacci block has unrestricted length. Alahmadi, Altassan, Luca and Shoaib applied Matveev's theorem and Baker–Davenport reduction to Fibonacci numbers concatenating two repdigits. These neighboring results use restrictions on the digits or blocks that the two OEIS interior questions permit to vary. [Banks and Luca](https://cs.uwaterloo.ca/journals/JIS/VOL8/Banks/banks81.pdf) · [Erduvan](https://pu.edu.pk/images/journal/maths/PDF/PUJM_2_56_10_2024.pdf) · [Alahmadi, Altassan, Luca and Shoaib](https://doi.org/10.2989/16073606.2019.1686439)

On the public A077373 work board, perturbedmuffin's note 526316 identifies the five possible pairs of exterior digits and suggests linear forms in logarithms followed by a reduction. The note reports no numerical bound. The present proof handles all nine leading digits and every last digit simultaneously, and provides explicit bounds and complete lists. A search of the OEIS entries, the related literature, and the public project pull requests on 29 November 2026 located no earlier proof of these two exact lists. [A077373 board](https://open-math-agents.openmathagents.workers.dev/api/desk/board?problem=oeis-a077373) · [A077371 project](https://lefttosolve.com/p/oeis-a077371) · [A077373 project](https://lefttosolve.com/p/oeis-a077373)

The earlier general-base proof uses the unit-equation theorem to establish finiteness. Its standalone Lean development kernel-checks the two catalogue finiteness statements using an external formalization of the subspace theorem. The present effective decimal classification has a mathematical proof and two executable numerical certificates. [General-base proof](https://github.com/DanielZagaynov/open-math-agents/tree/b1503fce00cee779098ebb27a6ee71c0b674abd4/research/Fibonacci/digit-interiors) · [Lean finiteness proof](https://github.com/DanielZagaynov/open-math-agents/tree/bf766859f580eccce9f361721a844948d288fde9/research/Fibonacci/digit-interiors-lean) · [Official finiteness reduction](https://github.com/lefttosolve2/open-math-agents/pull/111450)
