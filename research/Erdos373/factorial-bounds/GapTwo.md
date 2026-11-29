# A bound through $10^{159}$ when the largest factorial is $(n-2)!$

Daniel Zagaynov, with OpenAI Codex · 29 November 2026

Suppose $n!$ is a product of factorials with arguments from 2 through $n-2$, and one of the arguments is $n-2$. For $n\le10^{159}$ the only possibilities are $9!=7!3!3!2!$ and $16!=14!5!2!$.

After cancelling $(n-2)!$, write $m=n(n-1)$ as a product of the remaining factorials. If $p$ divides $m$, at least one of those factorials has argument at least $p$. Consequently $p!$ divides $m$. The preceding project reduction uses this observation and checks the gap-two case through $10^7$. [Earlier reduction by jiyongparkphysics](https://github.com/lefttosolve2/open-math-agents/pull/31428)

**Primes below 101.** If the prime factors of $m$ are all below 101, then $x=2n-1$ is an odd solution to $P(x^2-1)<100$, since $x^2-1=4m$. Luca and Najman's complete corrected table gives 13,374 such odd values with $x>1$. Let $P$ be the largest prime dividing $m$. The divisibility $P!\mid m$ leaves just $n=2,3,4,9,16,25,81,225$. Exhaustively dividing by admissible factorials among those eight leaves exactly the two factorizations above. Download the original table to replay the check. [Luca and Najman](https://web.math.pmf.unizg.hr/~fnajman/FLFNMC.pdf) · [Corrected table](https://web.math.pmf.unizg.hr/~fnajman/oddsort.txt) · [Verifier](census.py)

**A prime of at least 101.** Here $M=101!$ divides $m$. Since $n$ and $n-1$ are coprime, $n$ is 0 or 1 modulo every maximal prime power dividing $M$. There are 26 such powers. For each prime power $q$ take the CRT basis element $e_q=(M/q)((M/q)^{-1}\bmod q)$. Every possible residue of $n$ is the sum modulo $M$ of some subset of the $e_q$. The verifier splits the set in half and enumerates two lists of $2^{13}$ partial sums. For each entry in the first list, two binary searches in the second list recover all residues in a prescribed interval, including residues obtained by subtracting $M$.

Since $10^{159}<M$, each residue represents at most one $n$ in $[2,10^{159}]$. Exactly 7,119,850 survive. If $m$ were a product of factorials, every argument would be at most 174, because $175!>10^{159}(10^{159}-1)$. Let $Q$ be the product of the primes through 174. For each candidate the verifier divides $m/M$ repeatedly by its gcd with $Q$ until the remaining integer is 1 or is coprime to $Q$. Every candidate has a remaining factor greater than 1, hence has a prime divisor greater than 174. This excludes the entire range. [CRT implementation](factorial_idempotents.py) · [Exhaustive check](bounded_products.py) · [Run output](bound159.out)

Run the following commands with Python 3.8 or later. The first line assumes the original table has been downloaded alongside the program.

```sh
python census.py oddsort.txt
python factorial_idempotents.py
python bounded_products.py 159
```

The gap-two calculation extends the [all-gap bound through $10^{120}$](README.md) specifically for largest argument $n-2$. The general conjecture is open.
