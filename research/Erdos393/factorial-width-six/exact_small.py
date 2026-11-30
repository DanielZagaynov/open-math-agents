"""Classify every actual width-at-most-six factorization through 100."""
from math import factorial, prod


def value(x, offsets):
    return x * prod(x + d for d in offsets)


def actual(n):
    target = factorial(n)
    result = []
    for mask in range(1, 64):
        offsets = [d for d in range(1, 7) if mask & (1 << (d - 1))]
        lo, hi = 0, 1 << ((target.bit_length() + len(offsets)) // (1 + len(offsets)))
        assert value(lo, offsets) < target <= value(hi, offsets)
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if value(mid, offsets) < target:
                lo = mid
            else:
                hi = mid
        if value(hi, offsets) == target:
            result.append((offsets[-1], hi, offsets))
    return result


if __name__ == "__main__":
    for n in range(2, 101):
        representations = actual(n)
        if representations:
            w, x, offsets = min(representations)
            print(f"{n}: f(n)={w}, factors={tuple([x] + [x + d for d in offsets])}")
