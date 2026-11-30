"""Independent image sieve. Each of the 63 shapes retains its own candidate list."""
import sys
from itertools import combinations, count
from math import isqrt

import numpy as np


def prime(n):
    return all(n % d for d in range(2, isqrt(n) + 1))


def verify(bound):
    assert 101 <= bound <= 10**7
    patterns = [ds for length in range(1, 7) for ds in combinations(range(1, 7), length)]
    indices = np.arange(101, bound + 1)
    live = dict.fromkeys(patterns, indices)
    # Use primes below 2N in descending order to obtain different witnesses.
    for p in count(2 * bound - 1, -2):
        if p <= bound:
            raise ArithmeticError("inconclusive")
        if not prime(p):
            continue
        current = 1
        factorials = np.empty(bound + 1, dtype=np.uint32)
        factorials[0] = 1
        for n in range(1, bound + 1):
            current = (current * n) % p
            factorials[n] = current
        residues = np.arange(p, dtype=np.int64)
        image = np.empty(p, dtype=bool)

        def visit(prefix, values):
            for d in range(prefix[-1] + 1 if prefix else 1, 7):
                ds = (*prefix, d)
                if not any(shape[:len(ds)] == ds for shape in live):
                    continue
                expanded = values * (residues + d) % p
                if ds in live:
                    image.fill(False)
                    image[expanded] = True
                    ns = live[ds]
                    ns = ns[image[factorials[ns]]]
                    if len(ns):
                        live[ds] = ns
                    else:
                        del live[ds]
                visit(ds, expanded)

        visit((), residues)
        print(p, sum(map(len, live.values())), flush=True)
        if not live:
            print(f"All 63 shapes excluded for 101 <= n <= {bound}.")
            return


if __name__ == "__main__":
    verify(int(sys.argv[1]) if len(sys.argv) > 1 else 10**6)
