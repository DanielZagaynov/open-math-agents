"""Test every potential counterexample in a gap containing a 100-smooth neighbor pair.

Requires Python 3, PARI/GP, and the two published Luca--Najman tables.
"""
from collections import defaultdict
from math import isqrt
import os
import subprocess

from separation_99_100 import table


def prime_boundaries(pairs):
    # The primality calls certify both boundaries. Even a wider pair of prime
    # boundaries would suffice provided the interior were scanned for primes.
    # The functions precprime/nextprime test every candidate in sequence.
    command = [os.environ.get("GP", "gp"), "-q", "-f"]
    source = []
    for low, high in sorted(pairs):
        source.append(f"record({low},{high});")
    prelude = """
record(a,b) = { my(p=precprime(a), q=nextprime(b), r=nextprime(p+1)); if(!isprime(p)||!isprime(q)||!isprime(r),error("unproved boundary")); if(p<a && b<q && q==r,print(p," ",q),print(0," ",0)); }
"""
    result = subprocess.run(command, input=prelude + "\n".join(source),
                            capture_output=True, text=True, check=True)
    if result.stderr.strip():
        raise RuntimeError(result.stderr)
    records = [tuple(map(int, line.split())) for line in result.stdout.splitlines()]
    if len(records) != len(pairs):
        raise RuntimeError("missing prime boundary")
    return {pair for pair in records if pair != (0, 0)}


def factor_mask(n, primes):
    mask = 0
    for i, p in enumerate(primes):
        if n % p == 0:
            mask |= 1 << i
            while n % p == 0:
                n //= p
        if n == 1:
            return mask
    return None


def candidates(left, right):
    # Any common factor divides a positive cross-block difference <= Q-P-3.
    bound = right - left - 3
    primes = [p for p in range(2, bound + 1) if all(p % j for j in range(2, isqrt(p) + 1))]
    factors = [factor_mask(n, primes) for n in range(left + 2, right)]
    groups = defaultdict(list)
    for start in range(len(factors)):
        mask = 0
        for end in range(start, len(factors)):
            if factors[end] is None:
                break
            mask |= factors[end]
            if end >= start + 2:
                groups[mask].append((start, end))
    for blocks in groups.values():
        for i, (a, b) in enumerate(blocks):
            for c, d in blocks[i+1:]:
                if b < c and b - a >= d - c:
                    yield left + 1 + a, left + 1 + c, b - a + 1, d - c + 1


def main():
    odd = table("oddsort.txt", "035f2e7342d11bb86d4b7dacad611e7adb5601f8e5352a1e525e0646ad0f4380", 13374, 1)
    even = table("evensort.txt", "05dd3086ca24abf63f4ae1fa2f20957db6a32a5a5e3d341e6c495aeba637d5fc", 2849, 0)
    pairs = {((x - 1) // 2, (x + 1) // 2) for x in odd}
    pairs.update((x - 1, x + 1) for x in odd + even)
    # Below the first prime no two blocks of length at least three fit.
    pairs = {pair for pair in pairs if pair[0] >= 2}
    gaps = prime_boundaries(pairs)
    bad = [record for p, q in gaps if q - p >= 8 for record in candidates(p, q)]
    print(f"Neighbor pairs above 1: {len(pairs)}; prime gaps: {len(gaps)}; "
          f"greatest width: {max(q-p for p,q in gaps)}; counterexamples: {len(bad)}")
    if bad:
        raise ValueError(bad)


if __name__ == "__main__":
    main()
