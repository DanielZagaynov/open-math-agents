"""Integer tests for the z-rooted forest with a small net outflow of z-adic valuation."""
from fractions import Fraction as F
from math import prod
from itertools import product

Z=167772161
WS=(15391,15619,16651,17029,17839,18121)
def rho(ps):
    return prod((F(q+1,q) for q in ps),start=F(1))

def boxes(w,extra):
    # Each list of simple vertices shares one nonsimple root because
    # the arrows between those simple vertices already supply them uniquely.
    groups=[([3,5,19,607,19423],0,0),([7,223],0,0),([8191,16381],0,0),([7933],1,0)]
    if extra:
        groups[-1]=([7933,63463],1,0)
        chain=[2*w-1]
        if w!=15391: chain.append(4*w-3)
        if w==16651: chain.extend([133201,266401])
        groups.append((chain,0,1))
        if w==17029: groups.append(([544927],0,1))
        if w==17839: groups.append(([142711],0,1))
    allpr=[31]+sum([g for g,c,d in groups],[])
    eps=2/rho(allpr)
    for mask in product((False,True),repeat=len(groups)):
        present=[g for i,(g,c,d) in enumerate(groups) if mask[i]]
        cmin=sum(c for i,(g,c,d) in enumerate(groups) if mask[i])
        dmin=sum(d for i,(g,c,d) in enumerate(groups) if mask[i])
        inc=rho(sum(present,[]))
        bmin=1+sum(((q+1)&-(q+1)).bit_length()-1 for q in sum(present,[]))
        yield inc,inc*eps,bmin,cmin,dmin,mask

def exact(w,j,extra):
    target=Z**j
    package=list(boxes(w,extra))
    mulc=1;c=0;out=[]
    while mulc<target*2:
        muld=1;d=0
        while mulc*muld<target*2:
            v=mulc*muld
            b=max(1,target.bit_length()-v.bit_length())
            while (v<<b)<target: b+=1
            val=v<<b
            if val<2*target:
                for l,u,bmin,cmin,dmin,ms in package:
                    if b<bmin or c<cmin or d<dmin: continue
                    if val*l.denominator > target*l.numerator and val*u.denominator < target*u.numerator:
                        out.append((b,c,d,ms))
            muld*=w;d+=1
        mulc*=3967;c+=1
    return out

if __name__=='__main__':
    for w in WS:
        for x in [False,True]:
            j=1
            while not (hits:=exact(w,j,x)): j+=1
            print(w,x,j,hits[:4],flush=True)
