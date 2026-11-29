"""Independent finite regressions for the three search reductions."""
from itertools import combinations, product
from math import prod

from verify_308 import (
    PRIMES, can_lack_smooth_pair, coefficients, removals_needed, smooth_neighbors
)


def spaced(positions):
    return all(abs(i-j) > 2 for i,j in combinations(positions,2))


def test_removals():
    total = 0
    for bits in range(1 << 10):
        positions = [i for i in range(10) if bits & (1 << i)]
        largest = max(r for r in range(len(positions)+1)
                      if any(spaced(sub) for sub in combinations(positions,r)))
        assert removals_needed(bits) == len(positions)-largest
        total += 1
    return total


def direct_geometry(d,a,b):
    earlier, later = set(range(a)), set(range(d,d+b))
    alternatives = []
    for p in PRIMES:
        if p < 101:
            continue
        possible = [(i,j) for i in earlier for j in later if (j-i) % p == 0]
        if possible:
            alternatives.append([None] + possible)
    if prod(map(len,alternatives)) > 100000:
        return None
    for choices in product(*alternatives):
        chosen = [z for z in choices if z is not None]
        if spaced(earlier-{i for i,j in chosen}) and spaced(later-{j for i,j in chosen}):
            return True
    return False


def test_geometry():
    large = tuple(p for p in PRIMES if p>=101)
    total = successes = 0
    for d in [101,103,105,107,113,132,197,200,202,205,209,213,229,277,298,301]:
        for a in range(3,7):
            for b in range(3,min(a,305-d+1)+1):
                expected = direct_geometry(d,a,b)
                if expected is None:
                    continue
                assert expected == can_lack_smooth_pair(d,a,b,large)
                total += 1
                successes += int(expected)
    return total,successes


def test_pell_cap():
    S = (2,3,5,7,11)
    recovered, = smooth_neighbors([(S,coefficients(S,3,1))])
    direct = set()
    for u in range(1,25001):
        leftover = 2*u*(u+1)
        odd_large = 0
        for p in S:
            exponent = 0
            while leftover % p == 0:
                leftover //= p
                exponent += 1
            odd_large += (p>3) and (exponent%2)
        if leftover == 1 and odd_large<=1:
            direct.add(u)
    assert direct == {u for u in recovered if u<=25000}
    return len(direct)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python without -O")
    print("Exact deletion counts independently matched for", test_removals(), "masks")
    total,yes = test_geometry()
    print("Direct residue choices independently matched for",total,"geometries, including",yes,"positive")
    print("Direct smooth-pair enumeration matched the bounded Pell result for",test_pell_cap(),"pairs through 25000")
