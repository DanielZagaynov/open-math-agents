"""Check the finite abundancy alternatives for w=22531 in the nine-candidate branch."""
from fractions import Fraction as F
from functools import cache
from math import gcd, isqrt, prod

W = 22531
X = 10**12
MANDATORY = {7933, 8191, 16381, 19423}
DRAINED = {3, 5, 7, 19, 31, 607, 8191}
GOAL = F(4196191, 4194304)


@cache
def possible_prime(n):
    # A rejected number has a Fermat or strong probable-prime witness.
    for a in (2, 3, 5, 7, 11, 13, 17):
        if n % a == 0:
            return False
        d = n - 1
        while not d % 2:
            d //= 2
        y = pow(a, d, n)
        if y == 1:
            continue
        while d < n - 1 and y != n - 1:
            d *= 2
            y = y * y % n
        if y != n - 1:
            return False
    return True


def closure():
    repeated = {3967, W}
    nodes = set(MANDATORY)
    while True:
        simple = (nodes | {223}) - DRAINED
        odds = {1}
        for p in sorted(simple | repeated):
            prior = odds.copy()
            power = p
            while 2 * power <= X + 1:
                odds.update(power * d for d in prior if 2 * power * d <= X + 1)
                if p in simple:
                    break
                power *= p
        before = len(nodes)
        for d in odds:
            candidate = 2 * d - 1
            while candidate <= X:
                if (candidate >= 2224 and candidate % 3 == 1
                        and candidate not in repeated and possible_prime(candidate)):
                    nodes.add(candidate)
                candidate = (candidate + 1) * 2 - 1
        if len(nodes) == before:
            return sorted(nodes), simple, repeated


def geometric(simple, repeated, power):
    return prod(1 + F(1, power(q)) for q in simple) * prod(
        1 / (1 - F(1, power(q))) for q in repeated)


def bounds(simple, repeated):
    z = F(10_000_000)
    t = F(185, 10**9)
    u = geometric(simple, repeated, lambda q: q)
    v = geometric(simple, repeated, lambda q: isqrt(isqrt(q)))
    leak = u * (1/(3*z) + 2/(3*z*z)) / (1-z**-2)
    extra = 1/(1-1/z)
    rhs = F(2225,2224) * (3*v/10**9 + leak + F(2,3)*u*extra*t/(1-t))
    assert rhs < t
    extra_abundance = ((1+F(1,2**64)) * (1+F(1,3967**7))
                       * (1+F(1,W**2)) * (1+1/z**2)) / (1-t)
    assert extra_abundance <= 1+F(190,10**9)
    return extra_abundance, rhs


def incompatible(nodes, cap):
    full = prod(1 + F(1,q) for q in nodes)
    required = set(MANDATORY)
    indices = {q:i for i,q in enumerate(nodes)}
    extra_index = len(nodes)
    mask = [sum(1 << j for d,j in indices.items() if d not in DRAINED and (q+1)%d == 0)
            for q in nodes]
    use = [m | ((1 << extra_index) if (q+1)%223 == 0 else 0) for m,q in zip(mask,nodes)]
    scale = [1+F(1,q) for q in nodes]
    visits = 0
    def visit(i, chosen, potential, selected, spent):
        nonlocal visits
        visits += 1
        if chosen > GOAL or potential * cap < GOAL:
            return
        if i == len(nodes):
            raise ValueError(("surviving candidates", [q for j,q in enumerate(nodes) if selected>>j & 1]))
        if not (mask[i] & ~selected) and not (use[i] & spent):
            visit(i+1,chosen*scale[i],potential,selected | (1 << i),spent | use[i])
        if nodes[i] not in required:
            visit(i+1,chosen,potential/scale[i],selected,spent)
    visit(0,F(1),full,0,0)
    return visits


def seed_floor():
    # If p divides F_s its multiplicative order is 2^(s+1), so only these
    # residue classes are possible even without a primality filter.
    found = []
    for s in range(6,23):
        stride = 2**(s+1)
        for p in range(1+stride*((2_097_153-1+stride-1)//stride),10_000_000,stride):
            if p%3==2 and pow(2,2**s,p)==p-1:
                found.append((s,p))
    assert found==[(9,2424833)]
    d=7455602825647884208337395736200454918783366342657
    assert d%3==2 and gcd(d,5*2424833)==1 and pow(2,512,d)==d-1


def anchors(nodes,simple):
    deps={p:{p} for p in nodes}
    for q in nodes:
        for r in nodes:
            if (q+1)%r==0:
                assert r<q
                deps[q].update(deps[r])
    resources={q:{r for r in simple if (q+1)%r==0} for q in nodes}
    def upper(xs):
        return (1+F(190,10**9))*prod(1+F(1,p) for p in xs)
    xs=set(nodes)
    for p in (63463,1769281,11535487):
        absent={q for q in xs if p not in deps[q]}
        present={q for q in xs if not any(
            u!=v and resources[u]&resources[v] for u in deps[p] for v in deps[q])}
        deficit=(GOAL-upper(absent))*10**9
        assert deficit>0
        print("If",p,"is absent, remaining candidates =",len(absent),
              "and the deficit exceeds",int(deficit),"parts per billion.")
        xs=present
    assert upper(xs)<GOAL
    print("If all three are present,",len(xs),"candidates remain. The deficit exceeds",
          int((GOAL-upper(xs))*10**9),"parts per billion.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    seed_floor()
    nodes,s,r=closure()
    assert all(q>2 and all(q%d for d in range(2,isqrt(q)+1)) for q in nodes)
    cap,rhs=bounds(s,r)
    print("Ordinary candidates:",len(nodes),"tail iteration <",
          (rhs*10**9).__ceil__(),"parts per billion.")
    print("Independent exhaustive tree:",incompatible(nodes,cap),"states.")
    anchors(nodes,s)
