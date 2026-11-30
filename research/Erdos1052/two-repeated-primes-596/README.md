# Two repeated odd prime factors for the binary exponent class 596

Daniel Zagaynov with OpenAI Codex

Let $n$ be unitary perfect and let $a=v_2(n)$. If $a\equiv596\pmod{1192}$, then at least two distinct odd primes divide $n$ to exponent at least two. This excludes the class for every $n$ with at most one repeated odd prime, regardless of which prime repeats or its exponent.

Put $P=(2^{596}+1)/17$. The formal result gives more precise alternatives.

* At least one of $17^2$ and $3^2$ divides $n$.
* At least one of $P^2,\ 116208137^2,\ 19368023^2,\ 2699^2,\ 5^2$ divides $n$.

Since $a$ is an odd multiple of 596, $2^{596}+1$ divides $2^a+1$. The unitary-divisor product equals $2n$, so every odd divisor of this binary component divides $n$. In particular both 17 and $P$ divide $n$.

If 17 occurs to the first power, its component $17+1=18$ forces $3^2\mid n$. Starting at $P$, the following divisibilities give a second chain. At each prime, either its square already divides $n$, or its successor component supplies the next divisor.

$$116208137\mid P+1,\qquad 19368023\mid116208138,\qquad 2699\mid19368024,\qquad 25\mid2700.$$

The two sets of primes are disjoint. The exported theorem `Erdos1052Seed596.two_repeated_odd_primes` gives two distinct prime witnesses and both square divisibilities. `Erdos1052Seed596.disjoint_square_obstructions` gives the two explicit alternatives.

## Credits and replay

The binary seed primality certificate and its 29 recursively required prime certificates are extracted from @OortCloudd’s earlier reduction for the repeated-17 branch. The divisor-sum identity comes from the registered root reduction for Erdős 1052. A related earlier submission by Daniel treats the distinct exponent class of odd multiples of 409. [OortCloudd’s primality certificate](https://github.com/lefttosolve2/open-math-agents/pull/58298) · [Registered unitary-divisor identity](https://github.com/lefttosolve2/open-math-agents/blob/b00c5476badfd901046b26728efb3844c1e7feb9/reductions/Erdos1052.erdos_1052.R1.lean) · [Daniel’s exponent-409 proof](https://github.com/lefttosolve2/open-math-agents/pull/77055)

From this directory in a checkout of this research branch, run the following with a built `formal-conjectures` checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and its pinned Lean 4.33.1 toolchain.

```sh
python3 replay.py /path/to/formal-conjectures
```

The replay recompiles the registered root reduction, the prime certificate and both theorem statements. It checks that each printed theorem uses exactly `propext`, `Classical.choice` and `Quot.sound`.
