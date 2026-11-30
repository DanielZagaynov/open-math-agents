"""Exact interval certificate and finite census for decimal Fibonacci interiors.

Run with Python 3.9 or later, without the -O option. All arithmetic is integral.
An interval (a,b) represents the closed interval [a/S,b/S].
"""

from math import isqrt

BITS = 640
S = 1 << BITS
TERMS = 240
M = 10**40
R = 275
N = 325


def ceildiv(a, b):
    assert b > 0
    return -((-a) // b)


def scalar(k, interval):
    assert k >= 0
    return k * interval[0], k * interval[1]


def minus(a, b):
    return a[0] - b[1], a[1] - b[0]


def positive_product(a, b):
    assert min(a[0], b[0]) >= 0
    return a[0] * b[0] // S, ceildiv(a[1] * b[1], S)


def divide(a, b):
    assert b[0] > 0
    return (min(x * S // y for x in a for y in b),
            max(ceildiv(x * S, y) for x in a for y in b))


def double_atanh(a, b):
    """Enclose 2 atanh(a/b) for 0 <= a/b <= 1/3."""
    assert 0 <= 3 * a <= b and b > 0
    z = a * S // b, ceildiv(a * S, b)
    z2 = positive_product(z, z)
    power = z
    lower = upper = 0
    for j in range(TERMS):
        index = 2 * j + 1
        lower += power[0] // index
        upper += ceildiv(power[1], index)
        power = positive_product(power, z2)
    # The remaining tail is at most (9/4)*3^(-2*TERMS-1) < 1/S.
    assert 3 ** (2 * TERMS) > S
    return 2 * lower, 2 * upper + 1


LOG2 = double_atanh(1, 3)


def log_endpoint(x):
    """Enclose ln(x/S) by extracting a power of two and expanding atanh."""
    assert x >= S
    k = x.bit_length() - 1 - BITS
    y = S << k
    lo, hi = double_atanh(x - y, x + y)
    return k * LOG2[0] + lo, k * LOG2[1] + hi


def log_interval(x):
    assert S <= x[0] <= x[1]
    return log_endpoint(x[0])[0], log_endpoint(x[1])[1]


def convergents(num, den):
    prior_p, p = 0, 1
    prior_q, q = 1, 0
    while den:
        a, remainder = divmod(num, den)
        num, den = den, remainder
        prior_p, p = p, a * p + prior_p
        prior_q, q = q, a * q + prior_q
        yield p, q


def integer_distance_lower(a):
    lower, upper = a
    k = lower // S
    if upper // S != k:
        return 0
    return min(lower - k * S, (k + 1) * S - upper)


def finite_census():
    fibs = []
    a, b = 0, 1
    for _ in range(N):
        fibs.append(a)
        a, b = b, a + b
    fibset = set(fibs)
    interior_values, both_values = [], []
    for value in fibs:
        digits = str(value)
        interior = int(digits[1:-1] or "0")
        exterior = int(digits if len(digits) == 1 else digits[0] + digits[-1])
        if interior in fibset:
            interior_values.append(value)
            if exterior in fibset:
                both_values.append(value)
    assert interior_values == [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 233, 610, 987]
    assert both_values == [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89]
    print("Interior Fibonacci:", interior_values)
    print("Interior and exterior Fibonacci:", both_values)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable certificate checks")
    root = isqrt(5 * S * S)
    sqrt5 = root, root + 1
    alpha = (S + root) // 2, ceildiv(S + root + 1, 2)
    powers = [(S, S)]
    for _ in range(N):
        powers.append(positive_product(powers[-1], alpha))
    log10 = log_interval((10 * S, 10 * S))
    theta = divide(log_interval(alpha), log10)
    digits = range(1, 10)
    digit_logs = {d: log_interval(scalar(d, sqrt5)) for d in digits}
    gap_logs = {r: log_interval(minus(powers[r], (10 * S, 10 * S)))
                for r in range(5, R)}
    offsets1 = [divide(digit_logs[d], log10) for d in digits]
    offsets2 = [divide(minus(digit_logs[d], gap_logs[r]), log10)
                for d in digits for r in range(5, R)]
    for p, q in convergents(theta[0] + theta[1], 2 * S):
        if q < 10**45:
            continue
        assert q < 10**54, "No common certificate found before cutoff"
        err = M * max(abs(q * x - p * S) for x in theta)
        def minimum_epsilon(offsets):
            return min(integer_distance_lower(scalar(q, mu)) for mu in offsets) - err
        eps1 = minimum_epsilon(offsets1)
        eps2 = minimum_epsilon(offsets2)
        if (eps1 * powers[R][0] > 100 * q * S**2
                and eps2 * powers[N][0] > 1000 * q * S**2):
            break
    else:
        raise ArithmeticError("No common certificate")
    assert p == 210498230315794756792066093874354823418085123
    assert q == 1007228131118228541928800004605047203291217506
    print("Exponents excluded: r >= %d; n >= %d" % (R, N))
    print("p =", p)
    print("q =", q)
    for label, eps, offsets in (("first", eps1, offsets1), ("second", eps2, offsets2)):
        print("%s reduction: %d shifts, minimum epsilon > %d / 10^9"
              % (label, len(offsets), (10**9 * eps - 1) // S))
    finite_census()


if __name__ == "__main__":
    main()
