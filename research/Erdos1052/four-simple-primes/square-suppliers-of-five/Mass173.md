# Two different residue classes remain necessary at 173

Daniel Zagaynov, with OpenAI Codex.

Let $n$ be unitary perfect. Assume $3,5,7,13$ have exponent one, $v_2(n)\ge24$, the product of the Euler factors of the other simple odd primes is at most $1+1/2{,}000{,}000$, and $v_{173}(n)=2$. Under these assumptions, $37$ and $67$ both have exponent three. **Among the other odd-exponent primes outside the core, there must be both a prime congruent to one modulo twelve and a prime congruent to seven modulo twelve.** Consequently the singleton case is excluded. If the four core primes are the only simple odd primes, at least four distinct odd primes have odd exponents of at least three. [Split source](SecondSplit173.lean) · [Inert source and singleton closure](NoSingleton173.lean)

## Why 37 cannot be the only split source

For an exterior prime $p$, write $e_p=v_p(n)$. Let $I$ consist of those $p\equiv3\pmod4$ for which $e_p$ is even. Let $S$ consist of those $p\equiv1\pmod4$ for which $e_p$ is odd. The full unitary-perfect identity gives

$$\prod_{q\in I}q^{e_q}\le\prod_{p\in S}\frac{1+p^{e_p}}2.$$

The shifts of even powers have no prime divisor congruent to three modulo four. The four core shifts are $4,6,8,14$ and supply no exterior inert prime. The binary exponent is even, so its shift also supplies none. Thus all the factors in the exterior inert prime powers must come from shifts of exterior primes at odd exponents. Each of these shifts can supply at most its odd part. For an inert prime at odd exponent, this is less than its own prime power. Cancel the product of those prime powers to obtain the inequality. [Lean proof](SecondSplit173.lean)

In the 173-square branch the two inert squares $11^2$ and $31^2$ alone contribute $116{,}281$ to the left side. The known split cube at 37 contributes only $(1+37^3)/2=25{,}327$ on the right side. This forces a second split source. Since 5 already supplies the sole factor of three, every exterior odd-exponent prime is one modulo three. A split source therefore has residue one modulo twelve. The residue seven modulo twelve for a further inert source follows independently from the parity of the exterior two-adic valuations. [Parity proof and attribution](FourCoreExterior.md)

Using all eight forced inert squares, the product of $(1+p^{e_p})/2$ over the split sources besides 37 is at least $60{,}183{,}758{,}296{,}346{,}563{,}700{,}810$. If exactly one such additional source $s$ exists, its prime power is at least $120{,}367{,}516{,}592{,}693{,}127{,}401{,}619$. These bounds constrain the remaining case with two residual primes. [Lean proof](SplitMass173.lean)

All statements above concern the 173-square case under the stated gain and binary-exponent assumptions, except for the general product inequality, which only needs the four simple core primes and the full identity. The case with both additional residue classes remains open. [Replay instructions](README.md)
