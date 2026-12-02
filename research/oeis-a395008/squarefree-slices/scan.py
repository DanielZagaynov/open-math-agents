"""Replay the squarefree enumeration and match the direct triples to the Lean table."""
from math import isqrt
from pathlib import Path
import re

import numpy as np


def eisenstein_norms(limit):
    # Multiplication by a sixth root of unity puts a lattice point in one
    # of the sixty-degree sectors, so nonnegative u and v suffice.
    result = np.zeros(limit + 1, dtype=bool)
    for u in range(isqrt(limit) + 1):
        stop = (isqrt(4 * limit - 3 * u * u) - u) // 2
        v = np.arange(stop + 1, dtype=np.int64)
        result[u*u + u*v + v*v] = True
    return result


def direct_table():
    source = Path(__file__).with_name('SignedSliceResidual.lean').read_text(encoding='utf8')
    pattern = r'^private def block(\d+) : List ℕ := \[([\d,]+)\]$'
    rows = []
    for i, (block_index, values) in enumerate(re.findall(pattern, source, re.M)):
        assert int(block_index) == i
        for packed in map(int, values.split(',')):
            coordinates, n = divmod(packed, 2**20)
            coordinates, x = divmod(coordinates, 1024)
            z, y = divmod(coordinates, 1024)
            assert 0 <= z <= y <= x and x*x + y*y + z*z == n
            assert 148*(x-z)**2 <= 81*n
            rows.append((n, x, y, z))
    return rows


def main():
    limit = 10_000_000
    norms = eisenstein_norms(3 * limit // 2)
    eligible = np.ones(limit + 1, dtype=bool)
    eligible[:1259] = False
    eligible[7::8] = False
    for k in range(2, isqrt(limit) + 1):
        eligible[::k*k] = False
    remaining = np.flatnonzero(eligible)
    total = len(remaining)
    for t in range(isqrt(limit // 225) + 1):
        candidates = (remaining % 2 == t % 2) & (225*t*t <= remaining)
        # Only evaluate the norm expression for eligible t, so the index is nonnegative.
        indices = np.flatnonzero(candidates)
        candidates[indices] = norms[(3*remaining[indices] - t*t) // 2]
        remaining = remaining[~candidates]
    rows = direct_table()
    assert [row[0] for row in rows] == remaining.tolist()
    missed_both = []
    for raw in remaining:
        n = int(raw)
        if not any(296*t*t >= 645*n and t % 2 == n % 2 and norms[(3*n-t*t)//2]
                   for t in range(isqrt(645*n//296), isqrt(3*n) + 1)):
            missed_both.append(n)
    assert (total, len(rows), missed_both) == (5_065_435, 1758, [1387, 3259, 3397])
    print(f'{total:,} eligible, {total-len(rows):,} in the low interval, '
          f'{len(rows)-len(missed_both):,} more in the high interval.')
    print('All direct triples checked. Missing both intervals:', missed_both)


if __name__ == '__main__':
    main()
