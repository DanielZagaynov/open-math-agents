"""Independent check of the decimal Fibonacci classification certificate.

The inputs are the single rational approximant and the analytic bounds from the
proof. This implementation uses Python Decimal's correctly rounded ln and sqrt,
directed interval arithmetic, fast doubling and integer digit extraction.
"""
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR, ROUND_HALF_EVEN

down = Context(prec=110, rounding=ROUND_FLOOR)
up = Context(prec=110, rounding=ROUND_CEILING)
near = Context(prec=110, rounding=ROUND_HALF_EVEN)


def exact(k):
    return Decimal(k), Decimal(k)


def add(x, y):
    return down.add(x[0], y[0]), up.add(x[1], y[1])


def sub(x, y):
    return down.subtract(x[0], y[1]), up.subtract(x[1], y[0])


def mul(x, y):
    return (min(down.multiply(a, b) for a in x for b in y),
            max(up.multiply(a, b) for a in x for b in y))


def div(x, y):
    assert y[0] > 0
    return (min(down.divide(a, b) for a in x for b in y),
            max(up.divide(a, b) for a in x for b in y))


def log(x):
    return near.next_minus(near.ln(x[0])), near.next_plus(near.ln(x[1]))


def distance(x):
    n = x[0].to_integral_value(rounding=ROUND_FLOOR)
    if n != x[1].to_integral_value(rounding=ROUND_FLOOR):
        return Decimal(0)
    return min(down.subtract(x[0], n), down.subtract(down.add(n, 1), x[1]))


def fib_pair(n):
    if n == 0:
        return 0, 1
    f, g = fib_pair(n // 2)
    a, b = f * (2 * g - f), f * f + g * g
    return (b, a + b) if n % 2 else (a, b)


def check():
    assert __debug__, "Run without -O"
    p = 210498230315794756792066093874354823418085123
    q = 1007228131118228541928800004605047203291217506
    s = near.sqrt(Decimal(5))
    sqrt5 = near.next_minus(s), near.next_plus(s)
    phi = div(add(exact(1), sqrt5), exact(2))
    powers = [exact(1)]
    for _ in range(325):
        powers.append(mul(powers[-1], phi))
    l10 = log(exact(10))
    err = sub(mul(exact(q), div(log(phi), l10)), exact(p))
    loss = up.multiply(Decimal(10**40), max(v.copy_abs() for v in err))

    digit_numerators = [mul(exact(d), sqrt5) for d in range(1, 10)]
    for limit, constant, denominators, threshold in (
        (275, 100, [exact(1)], Decimal("0.098772982")),
        (325, 1000, [sub(powers[i], exact(10)) for i in range(5, 275)],
         Decimal("0.000452151")),
    ):
        margin = min(down.subtract(distance(mul(exact(q), div(log(div(num, den)), l10))), loss)
                     for num in digit_numerators for den in denominators)
        assert margin > threshold
        assert down.multiply(margin, powers[limit][0]) > Decimal(constant * q)
        print(f"Checked {len(denominators) * len(digit_numerators)} offsets at exponent {limit}")

    values = [fib_pair(i)[0] for i in range(325)]
    fib = set(values)
    matches = []
    both = []
    for x in values:
        place = 1
        while 10 * place <= x:
            place *= 10
        interior = (x % place) // 10
        exterior = x if x < 10 else 10 * (x // place) + x % 10
        if interior in fib:
            matches.append(x)
            if exterior in fib:
                both.append(x)
    assert matches == [0,1,1,2,3,5,8,13,21,34,55,89,233,610,987]
    assert both == [0,1,1,2,3,5,8,13,21,34,55,89]
    print("Exact lists verified by integer digit extraction.")


if __name__ == "__main__":
    check()
