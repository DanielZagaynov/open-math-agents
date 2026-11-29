"""Independent check of the published counts by a two-modulus CRT join."""

from bisect import bisect_left, bisect_right


def partial_solutions(moduli):
    answers = [0]
    modulus = 1
    for q in moduli:
        inverse = pow(modulus, -1, q)
        answers = [x + modulus * ((i-x)*inverse % q) for x in answers for i in range(9)]
        modulus *= q
    return modulus, answers


def main():
    # The two groups interleave the first twelve primes.
    a, xs = partial_solutions([2**90, 5**23, 11**9, 17**5, 23**4, 31**3])
    b, ys = partial_solutions([3**46, 7**15, 13**7, 19**5, 29**3, 37**2])
    inverse = pow(a, -1, b)
    scaled = sorted(y * inverse % b for y in ys)
    limit = 10**120
    assert a*b > limit
    counts = [0, 0, 0, 0]
    for x in xs:
        # n = x + a*t, with t = (y-x)/a mod b.
        t0 = 0 if x >= 9 else 1
        t1 = (limit - x) // a
        shift = x * inverse % b
        for correction in (0, b):
            lo = bisect_left(scaled, t0 + shift - correction)
            hi = bisect_right(scaled, t1 + shift - correction)
            for i in range(lo, hi):
                t = scaled[i] - shift + correction
                n = x + a*t
                assert 9 <= n <= limit
                counts[0] += 1
                if n % 1681 <= 8:
                    counts[1] += 1
                    if n % 1849 <= 8:
                        counts[2] += 1
                        if n % 2209 <= 8:
                            counts[3] += 1
    assert counts == [3140920, 16866, 97, 0]
    print('Independent direct-CRT join:', counts)


if __name__ == '__main__':
    main()
