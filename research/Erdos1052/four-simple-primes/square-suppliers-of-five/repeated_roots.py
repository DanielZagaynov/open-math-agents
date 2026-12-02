"""Test the necessary local conditions for a unique repeated odd exponent."""
from math import gcd, isqrt, lcm, prod

fixed = {3:1,5:1,7:1,13:1,29:2,31:2,41:2,11:2,19:2,59:2,61:2,71:2,
         79:2,89:2,101:2,131:2,139:2,149:2,173:2,37:3,67:3}
fixed_product = prod(1+p**e for p,e in fixed.items())
def valuation(x,p):
    assert x
    e=0
    while x%p==0:
        x//=p
        e+=1
    return e

assert all(valuation(fixed_product,p)<=e for p,e in fixed.items())
full = {p for p,e in fixed.items() if valuation(fixed_product,p)==e}
exact = {p:e-valuation(fixed_product,p) for p,e in fixed.items()
         if p%4==3 and e>valuation(fixed_product,p)}
parity = (43,4423)
demand = sorted(set(exact)|set(parity))
divisor = 2*prod(p**e for p,e in exact.items())*prod(parity)
assert divisor==296065333789808544597909545761431206

def half_order(t,p):
    """Smallest d>0 such that t**d=-1 modulo p, or None."""
    if t%p==0:
        return None
    return next((d for d in range(1,p) if pow(t,d,p)==p-1),None)

def least_exponent(t):
    """Least positive odd e satisfying these exact, parity, and saturation tests."""
    if t%8!=5 or t in fixed:
        return None
    # For inert q, t^e=-1 for odd e requires t to be a quadratic nonresidue.
    if any(pow(t,(p-1)//2,p)!=p-1 for p in demand):
        return None
    roots={p:half_order(t,p) for p in demand}
    e=lcm(*roots.values())
    for p,d in roots.items():
        # For p not dividing d, LTE gives v_p(t^e+1)=v_p(t^d+1)+v_p(e).
        if p in exact:
            bits=exact[p]+1
        else:
            # Determine the exact small initial valuation by successive residues.
            bits=2
            while pow(t,d,p**bits)==p**bits-1:
                bits+=1
        v=valuation(1+pow(t,d,p**bits),p)+valuation(e,p)
        if p in exact:
            if v>exact[p]:
                return None
            e*=p**(exact[p]-v)
        elif v%2==0:
            e*=p
    for p in full:
        if pow(t,e,p)==p-1:
            return None
    assert all(pow(t,e,p**v)==p**v-1 and pow(t,e,p**(v+1))!=p**(v+1)-1
               for p,v in exact.items())
    return e

if __name__=='__main__':
    print("Fixed saturated receivers",sorted(full))
    print("Required exact valuations",sorted(exact.items()),"odd valuations",parity)
    print("Universal shift divisor",divisor)
    nonresidues={p:{r for r in range(1,p) if pow(r,(p-1)//2,p)==p-1} for p in demand}
    first=[]
    # Saturation of 3 gives t=1 mod 3, hence t=13 mod 24.
    for t in range(13,100000000,24):
        if not all(t%p in nonresidues[p] for p in demand) or any(t%v==0 for v in range(2,isqrt(t)+1)):
            continue
        e=least_exponent(t)
        if e is not None:
            first.append((t,e))
            if len(first)==6:
                break
    print("First compatible prime bases and their least exponents",first)
    # For e=3, prescribe each required valuation with t=-1+p^v mod p^(v+1).
    # All chosen p are different from 3, so cubing does not change that valuation.
    want={**exact,43:1,4423:1}
    mods=[8]+[p**(v+1) for p,v in want.items()]+sorted(full)
    res=[5]+[p**v-1 for p,v in want.items()]+[1]*len(full)
    base,step=0,1
    for mod,r in zip(mods,res):
        assert gcd(step,mod)==gcd(r,mod)==1
        base+=step*((r-base)*pow(step,-1,mod)%mod)
        step*=mod
    assert gcd(base,step)==1 and all(base%m==r for m,r in zip(mods,res))
    assert all(valuation(1+base**3,p)==v for p,v in want.items())
    assert all((1+base**3)%p for p in full)
    print("Cubic CRT prime progression: t =",base,"modulo",step)
