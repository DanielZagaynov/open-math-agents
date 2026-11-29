"""Integer certificate for 7 < x/S(x) < 11 on [10^12,10^17]."""
from fractions import Fraction
from math import isqrt

SCALE = 10**15


def log_bounds(n):
    z = Fraction(n-1,n+1)
    t = 160
    s = 2*sum(z**(2*j+1)/(2*j+1) for j in range(t))
    return s, s+2*z**(2*t+1)/((2*t+1)*(1-z*z))


assert Fraction(693,1000) < log_bounds(2)[0] < log_bounds(2)[1] < Fraction(694,1000)
assert Fraction(2302,1000) < log_bounds(10)[0] < log_bounds(10)[1] < Fraction(2303,1000)


def sieve(n):
    # Entry i represents 2*i+1, so this stores only odds.
    bits=bytearray(b'\1')*((n+1)//2);bits[0]=0
    for p in range(3,isqrt(n)+1,2):
        if bits[p//2]:
            start=p*p//2
            bits[start::p]=b'\0'*((len(bits)-start+p-1)//p)
    yield 2
    for i,b in enumerate(bits):
        if b: yield 2*i+1


def endpoint(i,j):
    # x = 2^i*10^j, followed by lower and upper integer bounds for 1000 log x.
    return 2**i*10**j, i*693+j*2302, i*694+j*2303


def verify():
    points=[endpoint(i,12) for i in [0,1,2,3]]+[endpoint(0,j) for j in range(13,18)]
    # Aggregate reciprocal-prime floors and ceilings at the dyadic and cutoff boundaries.
    cuts=sorted({0,1} | {2**i-1 for i in range(1,30)} | {isqrt(x) for x,_,_ in points})
    cache={}; count=lo=hi=0; ix=0
    for p in sieve(isqrt(points[-1][0])):
        while cuts[ix]<p:
            cache[cuts[ix]]=(count,lo,hi);ix+=1
        count+=1;lo+=SCALE//p;hi+=(SCALE+p-1)//p
    for cut in cuts[ix:]:cache[cut]=(count,lo,hi)
    for (a,alog,_),(b,_,blog) in zip(points,points[1:]):
        assert isqrt(a)>60184
        r,s=isqrt(a),isqrt(b)
        low=high=0
        for j in range(s.bit_length()):
            u=(1<<j)-1;v=(2<<j)-1
            if u<r:
                mass=cache[min(v,r)][1]-cache[u][1]
                denom=blog-693*j-1000
                low+=mass*1000//denom
            if u<s:
                mass=cache[min(v,s)][2]-cache[u][2]
                denom=alog-694*(j+1)-1100
                assert denom>0
                high+=(mass*1000+denom-1)//denom
        t=cache[r][0]
        low-=(SCALE*t*(t-1)+2*a-1)//(2*a)
        assert 11*low>SCALE and 7*high<SCALE,(a,b,low,high)
        print(a,b,low,high,flush=True)


if __name__=='__main__':verify()
