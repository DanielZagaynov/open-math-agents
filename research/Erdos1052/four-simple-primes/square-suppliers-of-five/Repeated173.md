# The sole remaining odd exponent when 173 supplies five

Let $n$ satisfy the unitary-perfect equation $\sigma^*(n)=2n$. Assume $3,5,7,13$ have exponent one, $v_2(n)\ge24$, the product of the Euler factors from extra simple odd primes is at most $1+1/2{,}000{,}000$, and $v_{173}(n)=2$. Under these hypotheses 37 and 67 both have exponent three. Suppose that precisely one further prime $t$ has odd exponent $e=v_t(n)$. The repeated case has $e\ge3$ and includes the case in which the four given primes are the only simple odd primes. [Earlier cubic result](CubeClose173.lean)

## Exact balance at every prime congruent to three modulo four

Write $K=(1+3)(1+5)(1+7)(1+13)(1+37^3)(1+67^3)=40951410275328$. For every prime $q\equiv3\pmod4$,

$$v_q(n)=v_q(K)+v_q(1+t^e).$$

An even exponent contributes a shift $1+x^2$. A prime congruent to three modulo four cannot divide this shift, since $-1$ is a quadratic nonresidue. All other shifts occur in $K(1+t^e)$. Taking valuations in the full equation gives the formula. [Lean proof](CubeRepeatedLedger.lean)

When $e\ge3$, the base satisfies $t\equiv5\pmod8$. Indeed, the odd part of $K$ is squarefree, and $t$ does not divide $1+t^e$. If $t\equiv3\pmod4$, the formula at $q=t$ gives $v_t(n)\le1$. This rules out each of $19,31,43,67,4423$ as the residual base. If $t\equiv1\pmod8$, the previously proved norm condition would express $37(1+37^3)67(1+67^3)t(1+t^e)$ as a sum of two squares. That integer is 48 modulo 64, a residue no sum of two squares attains. [Lean proof](CubeRepeated173.lean)

The fixed exponents in this branch give the following exact valuations of $1+t^e$.

| Prime $q$ | 11 | 19 | 31 | 59 | 67 | 71 | 79 | 131 | 139 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $v_q(1+t^e)$ | 2 | 1 | 1 | 2 | 3 | 2 | 2 | 2 | 2 |

The valuations at 43 and 4423 are positive and odd. Consequently

$$296065333789808544597909545761431206\mid 1+t^e.$$

The three Lean files use the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. Run the existing `replay.py` as described in the package README to check the new modules and their dependencies. [Divisor proof](CubeRepeatedShift.lean) · [Replay instructions](README.md)

## Necessary residues of the base and exponent

For each of the eleven primes in these demands, $t$ is a quadratic nonresidue. Indeed, a square $t$ would make $t^e$ a square, while $t^e\equiv-1\pmod q$. Let $d_q$ be the least positive integer with $t^{d_q}\equiv-1\pmod q$. Its order is $2d_q$ and $d_q$ is odd. Every admissible $e$ is an odd multiple of every $d_q$. Lifting the exponent gives

$$v_q(1+t^e)=v_q(1+t^{d_q})+v_q(e),$$

since $q$ does not divide $d_q$. In particular neither 19 nor 31 divides $e$. The saturated receivers $3,5,7,13,29$ cannot divide $1+t^e$.

The integer audit enumerates prime bases $t\equiv13\pmod{24}$, using saturation at 3 and $t\equiv5\pmod8$. For each base it starts from the least common multiple of the $d_q$, then inserts exactly the prime factors required for the nine exact valuations and the two parity conditions. Every admissible exponent is a multiple of the resulting exponent. If a saturated prime already divides the resulting shift, it divides the shift for every admissible odd multiple. The first prime passing these tests is $5{,}056{,}501$ with least exponent $270{,}909{,}555{,}319{,}999{,}250{,}655$. The audit also constructs a coprime residue class of bases for which exponent three passes all eleven demands and all five saturation tests. Run `python3 repeated_roots.py` to reproduce both computations. [Integer audit](repeated_roots.py)

## What finite local tests can decide

For every preassigned finite set of primes $V$, there are integers satisfying the exact valuation equations $v_q(\sigma^*(n))=v_q(2n)$ for all $q\in V\cup\{2\}$ with precisely the simple odd primes $3,5,7,13$, the two cubes at 37 and 67, and exactly one further odd exponent, also three. Such integers exist with the Euler ratio on either side of one. The finite set is prescribed before choosing the additional primes. The following argument uses the Chinese remainder theorem and Dirichlet's theorem. [Dirichlet's theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LSeries/PrimesInAP.html#Nat.forall_exists_prime_gt_and_modEq)

Take a finite seed of odd prime powers $S$ and put $P=\prod_{p\in S}(1+p^{e_p})$ and $Q=\prod_{p\in S} p^{e_p}$. The first seed consists of the entries in the supplied data with even exponents together with $3,5,7,13,37,67$. It has 7,040 primes. Removing $23^4$ gives the second seed with 7,039 primes. They include $173^2$ and all the fixed inputs used above. Direct multiplication gives $\lfloor10^{12}(P/(2Q)-1)\rfloor=1452111$ and $-2121339$, respectively. At every selected prime $p$, $v_p(P)\le e_p$. Also $v_3(P)=1$. Run `python3 repeated_seed_audit.py` to check primality, capacities, and the two signed inequalities with integers. [Seed data](finite-pattern.json) · [Independent audit](repeated_seed_audit.py)

Let $U$ contain the odd primes of $V$ and all the seed primes. Set $L=\operatorname{lcm}_{q\in U}(q-1)$. For each $q\in U$ outside the seed include $q$ to the same sufficiently large positive exponent $E$ divisible by $L$. These exponents are even. The new shifts have valuation zero at every prime of $U$, by Fermat's theorem and the case of the shift's own base. Choose $E$ large enough that the target exponent $b_q$ at every $q\in U$ is at least $v_q(P)$. Write $d_q=b_q-v_q(P)$ for its deficit. The deficit at 3 is zero.

Choose one new prime $t\equiv5\pmod8$. For every $q\equiv3\pmod4$ with $d_q>0$, prescribe $t\equiv q^{d_q}-1\pmod{q^{d_q+1}}$. Prescribe $t\equiv1\pmod q$ at every other prime of $U$. The Chinese remainder theorem and Dirichlet's theorem give arbitrarily large such primes. Since $q\ne3$ in every positive deficit, cubing preserves $v_q(t+1)=d_q$. Thus $t^3$ fills every deficit at an inert prime and leaves all split-prime deficits unchanged.

For each $q\equiv1\pmod4$ with $d_q>0$, choose a distinct additional prime $w_q$ with $v_q(1+w_q^2)=d_q$, with $w_q\equiv1\pmod4$, and with $w_q\equiv1\pmod r$ at every other $r\in U$. For the required residue at $q$, start with a square root of $-1$ modulo $q$. Each root modulo $q^j$ has exactly one lift to a root modulo $q^{j+1}$ because its derivative $2w_q$ is a unit. Lift to level $d_q$, then choose any of the other $q-1$ lifts at the next level. This is a unit residue. Apply the Chinese remainder theorem and Dirichlet's theorem to obtain each prime. Adding each $w_q^2$ fills its assigned deficit.

Let $h$ be the total incoming valuation at 2 from the odd shifts now present. Add $2^a$ for a sufficiently large multiple $a$ of $L$ with $a\ge24$ and $a+1\ge h$. Its shift has valuation zero at all primes of $U$. Add $a+1-h$ distinct large prime squares with base congruent to 1 modulo $4\prod_{q\in U}q$. Each shift contributes exactly one at 2 and zero at every prime of $U$. The selected valuation equations now hold, and all the added odd primes except $t$ have even exponents.

For either seed, the final Euler ratio is $P/(2Q)$ multiplied by the Euler factors of the additions. The factors at the primes of $U$ outside the seed and the factor at 2 can be made arbitrarily close to one by increasing $E$ and $a$. After the number of padding squares is fixed, each of their bases and each of the new donor bases can be chosen arbitrarily large. The final Euler ratio can therefore approach the chosen seed ratio from above. This proves the stated result on both sides of one. The existence of a globally unitary-perfect number with these conditions remains open.
