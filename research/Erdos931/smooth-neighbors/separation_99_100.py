"""Check both separation strips using the corrected Luca–Najman solution tables.

Place oddsort.txt and evensort.txt beside this file. They can be downloaded from
https://web.math.pmf.unizg.hr/~fnajman/ with these exact filenames.
All arithmetic uses exact integers. The bound on shared primes is d+k2-1<=199.
"""
from functools import lru_cache
from hashlib import sha256
from math import isqrt
from pathlib import Path


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


PRIMES = [p for p in range(2, 200) if prime(p)]
SMALL_MASK = (1 << 25) - 1


@lru_cache(maxsize=65_536)
def support(n):
    """Return the bitmask, or -1 when a prime greater than 199 divides n."""
    mask = 0
    for i, p in enumerate(PRIMES):
        if n == 1:
            return mask
        if n % p == 0:
            mask |= 1 << i
            while n % p == 0:
                n //= p
    return mask if n == 1 else -1


def small(n):
    mask = support(n)
    return mask >= 0 and mask <= SMALL_MASK


def table(name, digest, count, parity):
    raw = Path(__file__).with_name(name).read_bytes()
    # Hash the downloaded files in their original LF representation.
    assert sha256(raw.replace(b"\r\n", b"\n")).hexdigest() == digest
    values = [int(n) for n in raw.split()]
    assert len(values) == count and values == sorted(set(values), reverse=True)
    assert all(x % 2 == parity and small(x - 1) and small(x + 1) for x in values)
    return values


def blocks(start, maximum):
    mask = 0
    result = []
    for length in range(1, maximum + 1):
        factors = support(start + length - 1)
        if factors < 0:
            break
        mask |= factors
        if length >= 3:
            result.append((length, mask))
    return result


def check(d, candidates):
    pairs = []
    for b in candidates:
        a = b - d
        if a < 1:
            continue
        right = blocks(b, d)
        if not right:
            continue
        for k1, left_mask in blocks(a, d):
            for k2, right_mask in right:
                if k2 > k1:
                    break
                if left_mask == right_mask:
                    pairs.append((a - 1, b - 1, k1, k2, left_mask))
    bad = [r for r in pairs if not any(prime(p) for p in range(r[0], r[1] + 1))]
    large = sum(mask > SMALL_MASK for _, _, _, _, mask in pairs)
    print(f"d={d} candidate_starts={len(candidates)} equal_support_pairs={len(pairs)} "
          f"shared_prime_above_97={large} counterexamples={len(bad)}")
    assert not bad


if __name__ == "__main__":
    odd = table("oddsort.txt", "035f2e7342d11bb86d4b7dacad611e7adb5601f8e5352a1e525e0646ad0f4380", 13374, 1)
    even = table("evensort.txt", "05dd3086ca24abf63f4ae1fa2f20957db6a32a5a5e3d341e6c495aeba637d5fc", 2849, 0)
    # Adjacency: x=2b+1, so x²-1=4b(b+1).
    adjacent = {(x - 1) // 2 for x in odd}
    # Distance two: x=b+1, so x²-1=b(b+2).
    distance_two = {x - 1 for x in odd + even}
    check(99, adjacent)
    check(100, adjacent | distance_two)
