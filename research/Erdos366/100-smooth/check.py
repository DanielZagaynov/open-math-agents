"""Check the 100-smooth case of Erdős 366's consecutive 3-full variant."""
from math import isqrt


def smooth_full_numbers(bound, primes, value=1, start=0):
    """Generate exactly once each positive 3-full number with allowed primes."""
    yield value
    for i in range(start, len(primes)):
        p = primes[i]
        candidate = value * p**3
        if candidate > bound:
            break
        while candidate <= bound:
            yield from smooth_full_numbers(bound, primes, candidate, i + 1)
            candidate *= p


def main():
    # Corollary 5(a) of Luca and Najman bounds the smaller endpoint.
    max_start = (19_182_937_474_703_818_751 - 1) // 2
    primes = [p for p in range(2, 101) if all(p % d for d in range(2, isqrt(p) + 1))]
    values = sorted(smooth_full_numbers(max_start + 1, primes))
    matches = []
    for lower, upper in zip(values, values[1:]):
        if lower >= upper:
            raise RuntimeError("duplicate in factorization enumeration")
        if upper == lower + 1:
            matches.append((lower, upper))
    print(f"3-full 100-smooth positive integers through {max_start + 1}: {len(values)}")
    print(f"Consecutive pairs: {matches}")
    if matches:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
