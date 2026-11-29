"""Exclude additional heights for the gap-two factorial-product equation."""
from bisect import bisect_left, bisect_right
from math import factorial, gcd, isqrt, prod
from factorial_idempotents import coprime_prime_powers, first_idempotent, subset_sums


def prime_numbers(limit):
    return [p for p in range(2, limit+1) if all(p%i for i in range(2,isqrt(p)+1))]


def eligible_residues(k, limit):
    modulus = factorial(k)
    assert 1 < limit < modulus
    basis = [(modulus//q) * pow(modulus//q, -1, q) for q in coprime_prime_powers(k)]
    split = len(basis)//2
    left = subset_sums(basis[:split],modulus)
    right = subset_sums(basis[split:],modulus)
    for a in left:
        for offset in (0,modulus):
            lo = bisect_left(right,offset+2-a)
            hi = bisect_right(right,offset+limit-a)
            for b in right[lo:hi]:
                yield a+b-offset


def check(limit):
    modulus = factorial(101)
    max_t = 1
    while factorial(max_t+1) <= limit*(limit-1):
        max_t += 1
    primes = prime_numbers(max_t)
    primorial = prod(primes)
    # Repeated gcds strip exactly the factors in the allowed prime set.
    count = 0
    smooth = []
    passed = []
    least = limit
    for n in eligible_residues(101,limit):
        count += 1
        least = min(n,least)
        m = n*(n-1)
        rest,rem = divmod(m,modulus)
        assert rem == 0
        while rest>1:
            common = gcd(rest,primorial)
            if common==1:
                break
            rest //= common
        if rest==1:
            smooth.append(n)
            if all(m%factorial(p)==0 for p in primes if m%p==0):
                passed.append(n)
    assert least==first_idempotent(101)
    print("Upper endpoint",limit)
    print("Largest admissible factorial argument",max_t)
    print("CRT candidates",count,"smooth candidates",smooth,"factorial-compatible candidates",passed)
    assert not passed


if __name__ == "__main__":
    import sys
    for k in (5,6,7,8,9,10):
        end = min(1000,factorial(k)-1)
        assert sorted(eligible_residues(k,end))==[n for n in range(2,end+1) if n*(n-1)%factorial(k)==0]
    check(10**(int(sys.argv[1]) if len(sys.argv)>1 else 158))
