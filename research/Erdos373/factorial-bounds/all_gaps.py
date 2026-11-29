"""Exact verification for the all-gap bound on Erdős problem 373 (Python 3.8+)."""

from bisect import bisect_left, bisect_right
from fractions import Fraction
from math import factorial, isqrt, prod


def factorial_valuation(n, p):
    total = 0
    while n:
        n //= p
        total += n
    return total


def necessary_moduli(k, width):
    """k! | n(n-1)...(n-width+1) forces n mod q < width for every q."""
    moduli = []
    for p in range(2, k + 1):
        if any(p % t == 0 for t in range(2, isqrt(p) + 1)):
            continue
        exponent = factorial_valuation(k, p) - factorial_valuation(width - 1, p)
        if exponent > 0:
            moduli.append(p**exponent)
    return moduli


def residue_sums(basis, modulus, width):
    sums = [0]
    for b in basis:
        sums = [(s + i*b) % modulus for i in range(width) for s in sums]
    return sums


def small_representatives(moduli, width, lower, upper):
    """All n in [lower,upper] with n % q in range(width) for each q."""
    modulus = prod(moduli)
    assert 0 <= lower <= upper < modulus and all(width <= q for q in moduli)
    basis = []
    for q in moduli:
        other = modulus // q
        basis.append(other * pow(other, -1, q))
    split = len(basis) // 2
    left = residue_sums(basis[:split], modulus, width)
    right = sorted(residue_sums(basis[split:], modulus, width))
    for s in left:
        for offset in (0, modulus):
            start = bisect_left(right, lower + offset - s)
            stop = bisect_right(right, upper + offset - s)
            for i in range(start, stop):
                yield s + right[i] - offset


def verify_analytic_constants():
    # log 2 > 2*(1/3+1/(3*3^3)) by the positive series for 2*atanh(1/3).
    log_two_lower = 2 * (Fraction(1, 3) + Fraction(1, 81))
    # Strict lower bounds on exp(x) via its first 31 nonnegative terms.
    def exp_lower(x):
        return sum(x**j / factorial(j) for j in range(31))
    assert exp_lower(Fraction(5, 2)) > 10
    assert exp_lower(Fraction(23, 4)) > 300
    assert (1 / log_two_lower + Fraction(2658, 10000)) * Fraction(23, 4) < 10
    assert 120 * Fraction(5, 2) == 300
    assert 9591468737351909376 < 2**80


def verify_small_cases():
    for k, width in [(7, 3), (9, 2), (15, 3), (20, 4)]:
        moduli = [q for q in necessary_moduli(k, width) if q >= width]
        upper = min(prod(moduli) - 1, 5000)
        direct = [n for n in range(width, upper + 1) if all(n % q < width for q in moduli)]
        assert sorted(small_representatives(moduli, width, width, upper)) == direct
        for n in range(width, upper + 1):
            if prod(n-i for i in range(width)) % factorial(k) == 0:
                assert n in direct


def verify_known_solutions():
    def factorial_products(remaining, largest):
        if remaining == 1:
            yield ()
            return
        for t in range(2, largest + 1):
            quotient, remainder = divmod(remaining, factorial(t))
            if remainder == 0:
                for tail in factorial_products(quotient, t):
                    yield (t,) + tail

    expected = {(9, (7, 3, 3, 2)), (10, (7, 6)), (10, (7, 5, 3)), (16, (14, 5, 2))}
    found = {(n, values) for n in (9, 10, 16) for values in factorial_products(factorial(n), n - 2)}
    assert found == expected


def main():
    verify_analytic_constants()
    verify_small_cases()
    verify_known_solutions()
    width = 9
    upper = 10**120
    moduli = necessary_moduli(101, width)
    assert prod(moduli) * factorial(width - 1) == factorial(101)
    # Enumerate the first twelve conditions together. The others are simple filters.
    split = 12
    prefix = moduli[:split]
    counts = [0] * (len(moduli) - split + 1)
    survivors = []
    for n in small_representatives(prefix, width, width, upper):
        counts[0] += 1
        for j, q in enumerate(moduli[split:], 1):
            if n % q >= width:
                break
            counts[j] += 1
        else:
            survivors.append(n)
    print('Block width:', width)
    print('Interval: [9, 10^120]')
    print('Prefix modulus:', prod(prefix))
    print('Sizes of the two CRT lists:', width**6, width**6)
    print('Survivors after each prefix from 12 to 26 primes:', counts)
    print('Endpoints satisfying every necessary condition:', survivors)
    assert not survivors


if __name__ == '__main__':
    main()
