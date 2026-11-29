"""Find the first prime-gap width at which smooth anchors can fail to be forced."""
from functools import cache
from math import isqrt


def primes_to(n):
    return [p for p in range(2, n + 1) if all(p % j for j in range(2, isqrt(p) + 1))]


def nearby_pair(bits):
    return bool(bits & ((bits >> 1) | (bits >> 2)))


def can_hide_all_pairs(d, a, b):
    # A occupies 0,...,a-1 and B occupies d,...,d+b-1. The total span
    # is <202. A shared prime above 100 must occur exactly twice, once
    # per block. The two occurrences have difference p.
    assert d + b - 1 < 202 and 3 <= b <= a <= d
    A, B = (1 << a) - 1, (1 << b) - 1
    choices = []
    for p in primes_to(d + b - 1):
        if p < 101:
            continue
        hits = [(1 << i, 1 << (i + p - d)) for i in range(a) if d <= i + p < d + b]
        if hits:
            choices.append(hits)
    if a - (a + 2) // 3 > len(choices):
        return False

    @cache
    def visit(index, left, right):
        if not nearby_pair(left) and not nearby_pair(right):
            return True
        if index == len(choices):
            return False
        # Marking another possible nonsmooth pair can only remove smooth
        # candidates. Allow each prime one pair even if it is absent.
        return any(visit(index + 1, left & ~i, right & ~j) for i, j in choices[index])

    return visit(0, A, B)


def first_uncovered(max_width):
    all_primes = primes_to(max_width)
    for width in range(106, max_width + 1, 2):
        nlarge = sum(101 <= p <= width - 3 for p in all_primes)
        for d in range(101, width - 4):
            for a in range(5, min(d, 2 * nlarge + 2) + 1):
                for b in range(3, min(width - d - 2, a) + 1):
                    if can_hide_all_pairs(d, a, b):
                        return width, d, a, b
    return None


if __name__ == "__main__":
    print(first_uncovered(200))
