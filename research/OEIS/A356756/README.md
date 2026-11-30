# A density-zero sieve for OEIS A356756

DanielZagaynov, November 2026

For a positive integer $m$, count the primes among $x^2+x+m$ for $1\le x\le m$. Marco Ripà's sequence consists of the parameters for which this count reaches at least half the interval. We prove that every such parameter passes an explicit finite collection of congruence tests, and that the natural density of the parameters passing those tests is zero. The conjecture that the fifteen recorded parameters exhaust the sequence remains open. [OEIS A356756](https://oeis.org/A356756)

### The congruence tests

Let $r_W(a)$ count the residues $x\bmod W$ for which $x^2+x+a$ is coprime to $W$. For each positive $W$ with $2W^2\le m$, test whether $2r_W(m\bmod W)\ge W$. These tests use only greatest common divisors.

Every prime value for a qualifying parameter exceeds $W$. At most $r_W(m\bmod W)$ residues in each full or partial block of length $W$ can give a prime value. If $2r_W(m\bmod W)<W$, the integral deficit and $m\ge 2W^2$ force the prime count below $m/2$. This proves **candidate_passes**.

Summing $r_W(a)$ over all offsets $a\bmod W$ gives exactly $W\varphi(W)$. For each fixed $x$, addition of $x^2+x$ permutes the residues. Thus at most $2\varphi(W)$ offsets can pass the test for $W$. Choosing factorial moduli makes $\varphi(W)/W$ arbitrarily small. The finitely many $m<2W^2$ disappear in the density limit. **sieve_density** proves convergence to zero for the full set of survivors.

### An independent count using primes

For $4N\le m\le DN$ with at least half the values prime, at least $N$ of the prime values have $x\ge N$. Label each by the pair $(x^2+x+m, x\bmod D)$. Equal labels force equal $x$, because increasing $x\ge N$ by at least $D$ increases $x^2+x$ by more than the possible change in $m$. The bound in **block_bound** follows by counting labels. Applying Chebyshev's upper bound for the ordinary prime-counting function gives **parameter_density**.

### Replaying the Lean proofs

Use Lean 4.33.1 and a built checkout of the [formal-conjectures project](https://github.com/google-deepmind/formal-conjectures) at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Pass a Left to Solve checkout containing the merged `statements/oeis-a356756.lean` source. The script checks its Git blob, builds the prerequisite and checks the four theorems in a fresh directory.

```sh
python3 replay.py /path/to/formal-conjectures /path/to/open-math-agents
```

The official problem statement was contributed by @unserus. Ripà's OEIS entry records the parity obstruction and a search below 20,000. The related sequence uses $x^2-x+m$ and records a broader finiteness conjecture by Charles R. Greathouse IV. Goudsmit studied quadratic polynomials producing many prime values. [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/fc74d70c3d2747e25040f9458259b7f44454a029/statements/oeis-a356756.lean) · [A356751](https://oeis.org/A356751) · [Goudsmit, *Nature* (1967)](https://doi.org/10.1038/2141164b0)
