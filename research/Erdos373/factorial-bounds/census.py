"""Exact factorial-product check of the Luca--Najman smooth-neighbor table."""
from hashlib import sha256
from math import factorial, isqrt, prod
from pathlib import Path
import sys


def primes_up_to(n):
    return [p for p in range(2,n+1) if all(p%d for d in range(2,isqrt(p)+1))]


def representations(m, maximum):
    if m==1:
        yield ()
        return
    for t in range(2,maximum+1):
        f=factorial(t)
        if f>m:
            break
        if m%f==0:
            for tail in representations(m//f,t):
                yield (t,)+tail


def verify(path):
    raw=path.read_bytes().replace(b'\r\n',b'\n')
    assert sha256(raw).hexdigest()=='035f2e7342d11bb86d4b7dacad611e7adb5601f8e5352a1e525e0646ad0f4380'
    odds=[int(s) for s in raw.split()]
    assert len(odds)==len(set(odds))==13374 and all(x>1 and x%2 for x in odds)
    primes=primes_up_to(100)
    divisible=[]; full=[]; h2=[];c13=[]
    for x in sorted(odds):
        n=(x+1)//2
        m=n*(n-1)
        assert x*x-1==4*m
        t=m;p=1
        for q in primes:
            while t%q==0:
                p=q;t//=q
        assert t==1
        if m%8192==0 and n>10**7:c13.append(n)
        if m%factorial(p):continue
        divisible.append(n)
        if n>10**7 and m%8192==0:h2.append(n)
        # With largest prime p, every t! dividing m satisfies t<nextprime(p).
        next_q=next(q for q in primes+[101] if q>p)
        reps=list(representations(m,min(next_q-1,n-2)))
        for rep in reps:
            assert prod(map(factorial,rep))==m and all(2<=a<=n-2 for a in rep)
            full.append((n,rep))
    print('smooth n',len(odds),'max',max((x+1)//2 for x in odds))
    print('p! divisible',divisible)
    print('above 1e7 with 8192 divisibility',len(c13))
    print('above 1e7 with both',h2)
    print('factorial products with indices 2 through n-2',full)


if __name__=='__main__':verify(Path(sys.argv[1]))
