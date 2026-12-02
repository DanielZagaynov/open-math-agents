"""Independently audit the forced cubic components at 37 and 67 in the 173-square case."""
import json
from collections import Counter
from fractions import Fraction
from math import isqrt
from pathlib import Path
from sys import argv


def is_prime(p):
    return p >= 2 and not any(p % d == 0 for d in range(2, isqrt(p) + 1))


def legal(p, e):
    moduli = [3, 5, 7] + ([13] if p != 31 else []) + ([29] if p != 41 else [])
    return e >= 2 and all((pow(p, e, q) + 1) % q for q in moduli)


def valuation(n, q):
    count = 0
    while n % q == 0:
        count += 1
        n //= q
    return count


def replay(data, cube_prime):
    target = data['target']
    scale = data['units']
    assert data['r'] == 173 and scale == 10**12 and target == 31_209_000
    exact = (1 + Fraction(1, 2**24)) * (1 + Fraction(1, 2_000_000))
    exact *= (1 + Fraction(1, 173**2)) / (1 + Fraction(2763, 10**9))
    assert (exact - 1) * scale < target
    weight = {int(p): w for p, w in data['weights'].items()}
    base = {int(p): e for p, e in data['k'].items()}
    fixed = {int(p): e for p, e in data['must'].items()}
    assert weight.keys() == base.keys() and not (weight.keys() & fixed.keys())
    structural = {3: 1, 5: 1, 7: 1, 13: 1, 29: 2, 31: 2, 41: 2, 173: 2}
    assert all(fixed[p] == e for p, e in structural.items())
    points = base | fixed
    for p, e in points.items():
        assert is_prime(p)
        if p in structural:
            continue
        assert 11 <= p and p != 13
        assert e == next(t for t in range(2, e + 1) if legal(p, t))
        t = next(t for t in range(e + 1, 20) if legal(p, t))
        loss = ((1 + Fraction(1, p**e)) / (1 + Fraction(1, p**t)) - 1) * scale
        if p in fixed:
            assert loss >= target
        else:
            assert 0 <= weight[p] <= loss
    rows = {}
    for q0, (a0, d) in data['rows'].items():
        q = int(q0)
        assert q in points
        a = {int(p): c for p, c in a0.items()}
        assert all(p in base and c > 0 for p, c in a.items())
        # Rows may omit additional true divisors. Each recorded donor power
        # is independently proved by integer divisibility.
        certified = {p: a.get(p, 0) - (d if p == q else 0) for p in base}
        assert all(0 <= v <= valuation(p**base[p] + 1, q) for p, v in certified.items())
        fixed_contribution = sum(valuation(p**e + 1, q) for p, e in fixed.items())
        assert d == sum(certified.values()) + fixed_contribution - points[q] and d > 0
        rows[q] = (a, d)
    bounds = []

    def check(tree, branches):
        if tree[0] != 'dual':
            q, left, right = tree
            assert q in base and q not in branches
            check(left, branches | {q: 0})
            check(right, branches | {q: 1})
            return
        _, multipliers, stated = tree
        assert all(q in rows and isinstance(la, int) and la >= 0 for q, la in multipliers)
        assert len(multipliers) == len(dict(multipliers))
        load = Counter()
        const = 0
        for q, la in multipliers:
            a, d = rows[q]
            const += d * la
            load.update({p: c * la for p, c in a.items() if c})
        bound = const - sum((load[p] - w) * branches[p] if p in branches
                            else max(0, load[p] - w) for p, w in weight.items())
        assert bound == stated and bound >= target
        bounds.append(bound)
    assert data['condition']=={str(cube_prime):1} and base[cube_prime]==3 and cube_prime in (37,67)
    check(data['tree'], {cube_prime:1})
    print(f'{len(rows)} exact valuation rows, {len(base)} variables, {len(bounds)} verified dual leaves')
    print('Lower bounds in units of 10^-12:', ', '.join(map(str, bounds)))
    print('Exact analytic maximum is below', target, 'in the same units.')



if __name__ == '__main__':
    root = Path(__file__).resolve().parent
    bank = json.loads((root/'dual173-if17-certificate.json').read_bytes())
    cubes = json.loads((root/'cubes-duals.json').read_bytes())
    for p in (37,67):
        print('If the cube at',p,'is missing:')
        replay(bank | cubes[str(p)],p)
