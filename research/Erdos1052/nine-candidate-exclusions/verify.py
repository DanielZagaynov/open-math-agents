"""Certify two all-exponent subcases in the nine-candidate Erdős 1052 leaf."""
from fractions import Fraction as F
from functools import cache
from math import isqrt, prod
from pathlib import Path
import re

X = 10**12
Z = 2097153
K = {3, 5, 7, 19, 31, 223, 607}
GOAL = 2 / prod(1 + F(1, q) for q in K)
assert GOAL == F(4196191, 4194304)


@cache
def possible_prime(n):
    """A rejection certifies compositeness. No converse primality test is needed."""
    for a in (2, 3, 5, 7, 11, 13, 17):
        if n <= a:
            raise ValueError("This test expects candidates above 17")
        if n % a == 0:
            return False
        d = n - 1
        while d % 2 == 0:
            d //= 2
        u = pow(a, d, n)
        if u == 1:
            continue
        while d < n - 1 and u != n - 1:
            u = u * u % n
            d *= 2
        if u != n - 1:
            return False
    return True


def possible_nodes(w):
    mandatory = {7933, 8191, 16381, 19423}
    closed = {3, 5, 7, 19, 31, 607, 8191}
    repeated = {3967, w}
    nodes = set(mandatory)
    while True:
        simple = (nodes | {223}) - closed
        # An optional simple prime q has q+1 equal to 2^a times one of these
        # odd parts when every odd factor is drawn from the enumerated set.
        odds = {1}
        for d in sorted(simple | repeated):
            prior = odds.copy()
            power = d
            while 2 * power <= X + 1:
                odds.update(y * power for y in prior if 2 * y * power <= X + 1)
                if d in simple:
                    break
                power *= d
        before = len(nodes)
        for y in odds:
            q1 = 2*y
            while q1 <= X+1:
                q = q1 - 1
                if q >= 2224 and q % 3 == 1 and q not in repeated and possible_prime(q):
                    nodes.add(q)
                q1 *= 2
        if before == len(nodes):
            return nodes, simple, repeated


def geometric_model(simple, repeated, floor_power):
    return (prod(1+F(1, floor_power(q)) for q in simple)
            * prod(1/(1-F(1, floor_power(q))) for q in repeated))


def verify(w):
    nodes, simple, repeated = possible_nodes(w)
    lean = Path(__file__).with_name("NumericalBounds.lean").read_text(encoding="utf8")
    row = re.search(rf"def b{w} : List ℕ := \[(.*?)\]", lean, re.S)
    assert row and [int(v) for v in re.findall(r"\d+", row.group(1))] == sorted(nodes)
    U = geometric_model(simple, repeated, lambda q: q)
    V = geometric_model(simple, repeated, lambda q: isqrt(isqrt(q)))
    # 2^(-1/4) < 17/20, 4^(-1/4) < 5/7, and so C_(1/4) < 3.
    assert 2*17**4 > 20**4 and 2*5**2 > 7**2 and F(17,20)/(1-F(5,7)) < 3
    assert X**3 == (10**9)**4
    g = F(2225, 2224)
    threshold = F(63, 10**8)
    smooth_tail = 3 * V / 10**9
    z_geom = 1 / (1-F(1,Z))
    # In B a factor z0 to an odd power requires even a; a positive even
    # power requires odd a. Sum both geometric series conservatively at Z.
    leak = U*(F(1,3*Z)+F(2,3*Z**2))/(1-F(1,Z**2))
    recursive = F(2,3)*U*z_geom*threshold/(1-threshold)
    rhs = g*(smooth_tail + leak + recursive)
    assert rhs < threshold
    repeated_factors = (1+F(1,2**64))*(1+F(1,3967**7))*(1+F(1,w**2))*(1+F(1,Z**2))
    upper = prod(1+F(1,q) for q in nodes) * repeated_factors / (1-threshold)
    assert upper < GOAL
    # Integer rounded bounds, in parts per billion, for a human-readable audit.
    ppb = 10**9
    print(f"w={w}: {len(nodes)} nodes; tail step < {(rhs*ppb).__ceil__()} ppb "
          f"< {int(threshold*ppb)} ppb; final gap > {int((GOAL-upper)*ppb)} ppb.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for w in (16519,21031):
        verify(w)
