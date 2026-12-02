"""Replay the four core groups with different enumeration and exact integer inequalities."""
from fractions import Fraction as F
from math import prod

z=167772161
limits={15391:10,15619:14,16651:6,17029:6,17839:14,18121:9}
groups=((3,5,19,607,19423),(7,223),(8191,16381),(7933,))
def weight(group):
    return F(prod(p+1 for p in group),prod(group))
core=weight(sum(groups,(31,)))
def product_levels(base,cap):
    rows=[1]
    while rows[-1]*base < cap: rows.append(rows[-1]*base)
    return rows
for w,minj in limits.items():
    for j in range(1,minj+1):
        target=z**j;cap=2*target
        bs=product_levels(2,cap)
        cs=product_levels(3967,cap)
        ds=product_levels(w,cap)
        cases=[]
        for mask in range(16):
            inc=sum((g for bit,g in enumerate(groups) if mask>>bit&1),())
            lower=weight(inc)
            upper=lower*2/core
            budget=1 # the root's shift is even
            for p in inc:
                y=p+1
                while y%2==0: y//=2;budget+=1
            lc=int(7933 in inc)
            L=target*lower.numerator//lower.denominator+1
            H=(target*upper.numerator-1)//upper.denominator
            for b in range(budget,len(bs)):
                for c in range(lc,len(cs)):
                    x=bs[b]*cs[c]
                    if x>H:break
                    # Binary search directly for the integer power of w in [L/x,H/x].
                    import bisect
                    k=bisect.bisect_left(ds,(L+x-1)//x)
                    if k<len(ds) and x*ds[k]<=H: cases.append((mask,b,c,k))
        assert bool(cases)==(j==minj),(w,j,cases)
    print(w,'external z-adic copies at least',minj-1,'first surviving data',cases[0])
