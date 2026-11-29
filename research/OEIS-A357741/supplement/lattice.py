"""Second high-range check: exact prime counts and monotonicity alone.

Requires the primecount C library. Its path may be passed on the command line.
The one-time sieving and rank-bounds pass uses the Python standard library.
"""
from array import array
from bisect import bisect_right
from ctypes import CDLL, c_int, c_int64
from ctypes.util import find_library
from math import isqrt
from pathlib import Path
import sys
from high import sieve


def pi_cache(path, cache, cap):
    lib=CDLL(path or find_library('primecount'))
    lib.primecount_pi.argtypes=[c_int64];lib.primecount_pi.restype=c_int64
    lib.primecount_set_num_threads.argtypes=[c_int];lib.primecount_set_num_threads(2)
    table={}
    if cache.exists():
        for line in cache.read_text().splitlines():
            if line:
                n,p=map(int,line.split());table[n]=p
    x=10**6; ys=[];pis=[]
    with cache.open('a') as out:
        while True:
            if x not in table:
                v=lib.primecount_pi(x);assert 0<v<=x
                print(x,v,file=out,flush=True);table[x]=v
            ys.append(x);pis.append(table[x]);
            if x>cap//2:break
            x+=max(1,x//15)
    return ys,pis


def run(ys,pis,cap):
    primes=array('I',sieve(isqrt(cap)))
    def rank_bounds(x):
        r=isqrt(x);t=bisect_right(primes,r);total=t
        lo=hi=-t*(t-1)//2
        for i in range(len(ys)-1):
            # This band accounts for q=floor(x/p) in [ys[i],ys[i+1]).
            t2=bisect_right(primes,min(r,x//ys[i+1]))
            mass=t-t2;lo+=mass*pis[i];hi+=mass*pis[i+1];t=t2
            if t==0:break
        assert t==0 and x//r>=ys[0] and total>0
        return lo,hi
    a=10**12;al,_=rank_bounds(a);count=0;lo_num,lo_den=1,1;hi_num,hi_den=0,1
    while a<cap:
        b=min(a+a//50,cap)
        while True:
            bl,bh=rank_bounds(b)
            if 11*al>b and 7*bh<a:break
            assert b>a+1,(a,b,al,bh)
            b=(a+b)//2
        if al*lo_den<lo_num*b:lo_num,lo_den=al,b
        if bh*hi_den>hi_num*a:hi_num,hi_den=bh,a
        count+=1;a=b;al=bl
    print('Verified',count,'intervals; density between',lo_num,'/',lo_den,'and',hi_num,'/',hi_den)


if __name__=='__main__':
    out=Path(sys.argv[2]) if len(sys.argv)>2 else Path('primecounts.txt')
    ys,pis=pi_cache(sys.argv[1] if len(sys.argv)>1 else None,out,10**17)
    run(ys,pis,10**17)
