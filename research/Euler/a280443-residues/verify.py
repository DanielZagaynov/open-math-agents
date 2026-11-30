"""Verify the residue polynomials and independently compute the defining coefficients."""
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, gcd, isqrt, lcm


def primes_through(limit):
    return [p for p in range(3, limit + 1, 2)
            if all(p % q for q in range(3, isqrt(p) + 1, 2))]


def coefficient_block(p):
    t = (p - 1) // 2
    coeff = [1]
    for j in range(1, t, 2):
        s = (2 * j + 1) ** 2 % p
        for _ in range(2):
            coeff = [(a + s * b) % p
                     for a, b in zip(coeff + [0], [0] + coeff)]
    coeff += [0] * (t + 1 - len(coeff))
    return [(coeff[i] + ((-1)**t if i == t else 0)) % p
            for i in range(1, t + 1)]


def exact_coefficients(limit):
    # E[k] is the signed Euler number with index 2*k.
    e, scaled = [1], [1]
    for n in range(1, limit + 1):
        e.append(-sum(comb(2*n, 2*k) * e[k] for k in range(n)))
        s, falling = 0, 1
        for k in range(1, n + 1):
            s += (-1)**k * e[k] * (1 << (k-1)) * falling * scaled[n-k]
            falling *= n-k
        scaled.append(s)
    return [Fraction(a, (1 << n)*factorial(n)) for n, a in enumerate(scaled)]


def main():
    assert __debug__, "Run without -O"
    samples = exact_coefficients(192)
    for p in primes_through(383):
        cycle = coefficient_block(p)
        t = len(cycle)
        for n, c in enumerate(samples[1:], 1):
            period, i = divmod(n - 1, t)
            predicted = cycle[i] * (-1)**(t * period) % p
            assert c.numerator * pow(c.denominator, -1, p) % p == predicted
            if p <= 2*n:
                a = gcd(c.numerator, factorial(2*n))
                assert (a % p == 0) == (predicted == 0)
    print("Defining recurrence agrees for n=1..192 and every odd prime through 383.")
    observed = [(11,7),(17,13),(23,15),(43,28),(73,41),(101,58),(89,60),(83,65)]
    for p, n in observed:
        cycle = coefficient_block(p)
        roots = [i % len(cycle) for i, value in enumerate(cycle, 1) if value == 0]
        assert n % len(cycle) in roots
        print(f"{p:3}: period divisor {len(cycle):2}, vanishing residues {sorted(roots)}")
    for p in primes_through(383):
        assert coefficient_block(p)[0] == pow(2,-1,p)
    classes = [((p-1)//2, n % ((p-1)//2)) for p, n in observed]
    density = Fraction(0)
    for k in range(1, len(classes)+1):
        for subset in combinations(classes, k):
            if all((a-b) % gcd(m,n) == 0 for (m,a),(n,b) in combinations(subset,2)):
                density += Fraction((-1)**(k+1), lcm(*(m for m,_ in subset)))
    print("Density of divisibility by at least one of the eight primes:", density)


if __name__ == "__main__":
    main()
