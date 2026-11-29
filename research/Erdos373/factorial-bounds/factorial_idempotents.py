"""Least n > 1 with k! dividing n(n-1), using exact CRT and subset sums."""
from bisect import bisect_left
from math import factorial, prod


def coprime_prime_powers(k):
    modulus = factorial(k)
    remaining = modulus
    powers = []
    for p in range(2, k + 1):
        power = 1
        while remaining % p == 0 and remaining > 1:
            remaining //= p
            power *= p
        if power > 1:
            powers.append(power)
    assert remaining == 1 and prod(powers) == modulus
    return powers


def subset_sums(basis, modulus):
    sums = [0]
    for value in basis:
        sums += [(s + value) % modulus for s in sums]
    return sorted(sums)


def first_idempotent(k):
    modulus = factorial(k)
    powers = coprime_prime_powers(k)
    basis = []
    for q in powers:
        quotient = modulus // q
        e = quotient * pow(quotient, -1, q)
        assert 0 < e < modulus and e % q == 1
        basis.append(e)
    half = len(basis)//2
    left = subset_sums(basis[:half], modulus)
    right = subset_sums(basis[half:], modulus)
    least = modulus
    for a in left:
        # Raw sums are in [0,2M). For either possible reduction mod M,
        # the first sum that lands in [2,M) is the smallest for this row.
        for offset in (0, modulus):
            i = bisect_left(right, offset + 2 - a)
            if i < len(right):
                value = a + right[i] - offset
                if 2 <= value < least:
                    least = value
    assert least > 1 and least*(least-1) % modulus == 0
    return least


if __name__ == "__main__":
    for k in range(2, 11):
        modulus = factorial(k)
        direct = next(n for n in range(2, modulus+1) if n*(n-1) % modulus == 0)
        assert direct == first_idempotent(k)
    least = first_idempotent(101)
    print("Number of prime powers:",len(coprime_prime_powers(101)))
    print("First integer above one with 101! dividing n(n-1):",least)
    print("Decimal digits:",len(str(least)))
