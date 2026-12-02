# The inert exponent modulo four in the 173-square case

Daniel Zagaynov, with OpenAI Codex.

Suppose $n$ is unitary perfect, $3,5,7,13$ occur to exponent one, $v_2(n)\ge24$, the product of the unitary Euler factors of the additional simple odd primes is at most $1+1/2{,}000{,}000$, and $v_{173}(n)=2$. An earlier result under these hypotheses forces $v_{37}(n)=v_{67}(n)=3$. Suppose exactly two other primes outside the four simple primes and these two cubes have odd exponent. Write them as $u\equiv3\pmod4$ and $s\equiv1\pmod{12}$, and write $d=v_u(n)$ and $e=v_s(n)$. [Forced cubes](CubeClose173.lean)

Let $w$ be the odd part of $u+1$. Then

$$d\equiv w\frac{s+1}{2}\pmod4.$$

Thus the two bases determine whether $d$ is one or three modulo four, even if one of the two residual primes is simple. For example, when $u^d\equiv2\pmod5$, the product on the right must be one modulo four if $u\equiv2\pmod5$, and three modulo four if $u\equiv3\pmod5$. These are the only two base residues possible in that case. [Formal theorem under the full hypotheses](PairCoreExponent.lean) · [Integer congruences](PairDyadic.lean)

The earlier two-cube norm theorem says that

$$37(1+37^3)67(1+67^3)\cdot u(1+u^d)\cdot s(1+s^e)$$

is a sum of two squares. Its first four factors have product $37{,}767{,}316{,}247{,}224$, with odd part $4{,}720{,}914{,}530{,}903\equiv3\pmod4$. For odd $d$, the quotient $(1+u^d)/(1+u)$ is $u^{d-1}-u^{d-2}+\cdots-u+1$. All $d$ terms are one modulo four. Consequently the odd part of $1+u^d$ is congruent to $wd$ modulo four. Also $s^e\equiv s\pmod8$ since $s$ and $e$ are odd, so the odd part of $1+s^e$ is congruent to $(s+1)/2$ modulo four. [Previous two-cube norm theorem](GlobalTwoSquares.lean)

The odd part of a positive sum of two squares is one modulo four. To see this, strip successive factors of four. An odd sum of two squares is one modulo four, and a sum of two odd squares is two modulo eight. Multiplying the odd parts above and using $u\equiv3\pmod4$ and $s\equiv1\pmod4$ gives $wd(s+1)/2\equiv1\pmod4$. Each odd residue modulo four is its own inverse. The existence of a unitary perfect number in this two-residual case remains open.
