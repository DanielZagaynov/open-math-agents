"""Necessary arithmetic of the forest of simple recipients of one repeated prime w."""
from fractions import Fraction as F
from itertools import product
from math import prod

CASES=(15391,15619,16651,17029,17839,18121)
SEED=167772161

def abundance(primes):
    return prod((F(p+1,p) for p in primes),start=F(1))

def packages(w):
    groups=([3,5,19,607,19423],[7,223],[8191,16381],[7933])
    pool=abundance([31]+sum((list(g) for g in groups),[]))
    for mask in product((False,True), repeat=len(groups)):
        chosen=[p for use,g in zip(mask,groups) if use for p in g]
        lower=abundance(chosen)
        bmin=1+sum(((p+1)&-(p+1)).bit_length()-1 for p in chosen)
        yield lower,2*lower/pool,bmin,int(mask[-1]),mask

def search(w,j,z=SEED):
    """z=None tests candidates for which the forest supplies no z."""
    d=w**j
    rows=[]
    f=1
    while f<2*d:
        c=1
        while f*c<2*d:
            a=max(1,d.bit_length()-(f*c).bit_length())
            while (f*c<<a)<=d:
                a+=1
            value=f*c<<a
            if value<2*d:
                for lo,hi,bmin,cmin,mask in packages(w):
                    if a>=bmin and (c>1 or not cmin) and lo.numerator*d<lo.denominator*value and hi.numerator*d>hi.denominator*value:
                        rows.append((a,c,f,mask))
            c*=3967
        if z is None:
            break
        f*=z
    return rows

if __name__=='__main__':
    for w in CASES:
        for z in (SEED,None):
            for j in range(1,513):
                h=search(w,j,z)
                if h:
                    print(w,z,j,h[0],flush=True)
                    break
