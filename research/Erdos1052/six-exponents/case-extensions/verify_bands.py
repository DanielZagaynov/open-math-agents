"""Verify the fixed integer-polynomial certificate using only Python's standard library."""
import json
from math import comb, isqrt
from pathlib import Path


def check_rows(n, factor, rows):
    assert factor > 0 and (n-1) % factor == 0
    quotient = (n-1) // factor
    end = 0
    subintervals = 0
    for cert in rows:
        lo, hi = cert['lo'], cert['hi']
        assert 1 <= lo <= end+1 and lo <= hi and end < hi
        m = cert['m']
        coefficients = [0]*(m+cert['t'])
        assert len(cert['combination']) == len(coefficients)
        # At a putative divisor d=1+factor*x, both n and x-quotient are 0 modulo d.
        for k, multiplier in enumerate(cert['combination']):
            i = min(k,m)
            for j in range(i+1):
                coefficients[k-i+j] += multiplier * n**(m-i) * comb(i,j) * (-quotient)**(i-j)
        assert coefficients == cert['poly']
        ell = cert['witness']
        assert ell >= 2 and all(sum(a*pow(x,i,ell) for i,a in enumerate(coefficients)) % ell for x in range(ell))
        # On [lower,right], |g(x)| <= sum |g_i| right^i < (factor*lower+1)^m <= d^m.
        lower = lo
        while lower <= hi:
            left, right = lower-1, hi+1
            while left+1 < right:
                middle = (left+right)//2
                if sum(abs(a)*middle**i for i,a in enumerate(coefficients)) < (factor*lower+1)**m:
                    left = middle
                else:
                    right = middle
            assert left >= lower
            lower = left+1
            subintervals += 1
        end = hi
    assert end >= isqrt(n)//factor
    return subintervals


def main():
    test = dict(lo=1,hi=2,m=1,t=2,combination=[5,70,1],poly=[5,-2,1],witness=3)
    assert check_rows(1009,14,[test]) > 0
    data = json.loads(Path(__file__).with_name('bands.json').read_text(encoding='utf8'))
    n, factor = data['N'], data['F']
    assert n == (15391**256+1)//2 and factor**3 < n < factor**4
    subdivisions = check_rows(n, factor, data['bands'])
    print(f'{len(str(n))}-digit N, {len(str(factor))}-digit F, {len(data["bands"])} polynomials, {subdivisions} verified subintervals.')
    print('No divisor 1+F*x with x >= 1 can lie at or below the square root of N.')


if __name__ == '__main__':
    main()
