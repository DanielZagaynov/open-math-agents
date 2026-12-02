# The 173 singleton is impossible

Daniel Zagaynov, with OpenAI Codex.

Consider a unitary-perfect integer $n$ in which $3,5,7,13$ have exponent one, $a=v_2(n)\ge24$, and $173^2$ exactly divides $n$. Assume the product of $1+1/p$ over the other simple odd primes is at most $1+1/2{,}000{,}000$. Earlier results force $v_{37}(n)=v_{67}(n)=3$. **At least two further primes must have odd exponent.** At least one is $7\pmod{12}$. If the four core primes are the only simple odd primes, this gives four distinct repeated odd primes at odd exponents. [Lean proof](NoSingleton173.lean)

The preceding singleton analysis showed that if there were only one further odd exponent, its prime base $t$ would have to be $5\pmod8$, in both the simple and repeated cases. The contradiction comes from the unit part of the full product identity modulo three. [Earlier singleton analysis](Repeated173.md)

## The parity obstruction

Write $e_p=v_p(n)$ and call an odd prime of $n$ exterior if it is outside $\{3,5,7,13\}$. For each odd $p$ define $b_p=v_2(1+p^{e_p})-1$. This counts the factors of two in the shift after the first. In every four-core solution at $a\ge24$,

$$\sum_{p\text{ exterior}} b_p\equiv0\pmod2.$$

Indeed, with 3 and 5 simple, 5 supplies the only factor of three, $a$ is even, and the number of distinct prime factors of $n$ is odd. For the last assertion, remove the prime-power components 3 and 5 from $\sigma^*(n)=2n$. The remaining products satisfy $4\prod(1+p^{e_p})=5\prod p^{e_p}$. Each remaining $p^{e_p}$ is one modulo three, so the number of remaining factors is odd. This is Denyven’s parity argument, adapted to take the product identity as a hypothesis. It builds on adammcarter’s criterion and Salofe’s product formula. [Denyven #73186](https://github.com/lefttosolve2/open-math-agents/pull/73186) · [adammcarter #15968](https://github.com/lefttosolve2/open-math-agents/pull/15968) · [Salofe #60352](https://github.com/lefttosolve2/open-math-agents/pull/60352) · [Lean adaptation](FourCoreParity.lean)

There are consequently an even number of odd prime factors. The total valuation at two is $a+1$, which is odd. The four core shifts contribute seven factors of two in total and thus three after counting the first one for each shift. Removing these three leaves an even exterior sum. An odd $b_p$ requires $p\equiv3\pmod4$ and odd $e_p$. For even $e_p$ or $p\equiv1\pmod4$, the shift is two modulo four. Every exterior odd-exponent base is one modulo three, since an exterior prime congruent to two would supply a second factor of three. Thus an odd $b_p$ requires $p\equiv7\pmod{12}$. [Lean proof](FourCoreSurplus.lean)

For the two forced cubes, $b_{37}=0$ and $b_{67}=1$. Some other exterior prime must therefore have odd $b_p$. That prime belongs to the residual set and is $7\pmod{12}$. If it were the only residual prime it would also be $5\pmod8$, which is impossible. [Kernel-checked closure](NoSingleton173.lean)

## An exterior source in every four-core case

Independently of the gain or the supplier of five, an exterior prime $s\equiv1\pmod{12}$ occurs to odd exponent whenever $a\ge24$. More precisely, every exterior prime congruent to three modulo four can be reached from such an $s$ by a finite chain in which the next prime divides the preceding shift $1+p^{e_p}$. Every prime after $s$ in this chain is exterior and congruent to three modulo four. [Reachability theorem](ExteriorReach.lean) · [Existence theorem](FourCoreSplit.lean)

For the descent, consider any nonempty set $W$ of odd prime divisors. If no component outside $W$ supplies a prime in $W$, coprimality and the full identity force $\prod_{q\in W}q^{e_q}$ to divide $\prod_{p\in W}(1+p^{e_p})/2^{|W|}$. Every individual factor $(1+p^{e_p})/2$ is strictly smaller than $p^{e_p}$. Apply this argument to the set of exterior primes congruent to three modulo four that cannot be reached. Even-exponent shifts cannot supply such a prime, and the four core shifts have no exterior prime factor. An outside supplier would either extend a chain or start one at a prime congruent to one modulo twelve. [Finite-set descent](ExteriorPrimeCut.lean)

When there is an extra simple prime, it either starts a chain or forces a chain by this descent. When the simple primes are exactly the core, the Lean proof invokes the earlier low-gain result forcing $11^2$. The prime 11 then forces a chain. [Low-gain square constraints](SmallCore.lean)

The numerical threshold also follows from a shorter Euler estimate. The four core factors contribute $(4/3)(6/5)(8/7)(14/13)=128/65$. Thus the normalized product over the other components, including the binary one, is $2/(128/65)=65/64$. If there were no exterior odd-exponent prime congruent to one modulo four, descent would leave only exterior primes congruent to one modulo four with even exponents. Among those below 29, only 17 can occur. For $x=29,33,37,\ldots$ one has

$$1+\frac1{x^2}\le\frac{1+1/(4(x-4))}{1+1/(4x)}.$$

The tail telescopes to at most $101/100$. Even allowing every integer in that progression, the full exterior and binary gain is at most $(1+2^{-24})(1+17^{-2})(101/100)<65/64$. The exact normalized-product identity is formalized in Lean. This paragraph gives the telescoping calculation as an independent hand proof. [Exact normalized product](FourCoreSplit.lean)

## A high-gain consequence

Suppose the only extra simple odd prime is 103 and $v_{79}(n)=3$. The gain from 103 alone is $104/103$, above the high-gain threshold, and $79^3+1=493040$ supplies five. There must be at least three distinct repeated odd primes at odd exponents. Besides 79, one is $7\pmod{12}$ and another is $1\pmod{12}$. Here $b_{79}=3$ and $b_{103}=2$, so a further exterior prime with odd surplus is necessary. The exterior source theorem supplies the distinct prime congruent to one modulo twelve. The same proof works for a single extra simple prime congruent to three modulo four with odd $v_2(p+1)$. [Lean proof](HighGain103.lean)

The pinned checker verified the declarations using only `propext`, `Classical.choice`, and `Quot.sound`. The 173 branch with at least two residual odd-exponent primes and the full finiteness problem remain open. [Replay instructions](README.md)
