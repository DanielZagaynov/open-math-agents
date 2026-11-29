"""Exhaust the residual geometries of gap_cover.py through a chosen prime-gap width.

Requires PARI/GP. On Linux use python3 gap_pell_cases.py; on Windows with the
project's WSL environment set GP_COMMAND='wsl -d lts-math -- gp -fq'.
The search is exact. The single external mathematical table bound it uses is
Lehmer's finite index bound for smooth neighbors, not a height bound.
"""
import argparse
from functools import cache
from math import isqrt, prod
import os
import shlex
import subprocess

from gap_cover import can_hide_all_pairs, primes_to


@cache
def prime_set(n):
    return frozenset(p for p in primes_to(n) if n % p == 0)


def anchor(d, a, b):
    earlier = range(a)
    later = range(d, d + b)
    allowed = {}
    for block, other in [(earlier, later), (later, earlier)]:
        for i in block:
            allowed[i] = frozenset.union(*(prime_set(abs(i - j)) for j in other))
    choices = [(tuple(sorted(allowed[i] | allowed[i + 1])), i)
               for i in allowed if i + 1 in allowed and i + 1 != d]
    return min(choices, key=lambda entry: (prod(entry[0]), len(entry[0]), entry[1]))


GP = r"""
smooth(n,S) = { for(i=1,#S,while(n%S[i]==0,n/=S[i])); return(n==1); };
twins(id,S) = {
  my(ds=divisors(vecprod(S)),bound=max(12,(S[#S]+1)\2));
  my(D,f,x,y,X,Y,old);
  for(i=1,#ds,
    D=2*ds[i]; if(D==4,next);
    f=quadunit(4*D); if(norm(f)==-1,f=f^2);
    x=component(f,2);y=component(f,3);
    if(x<=0||y<=0||x^2-D*y^2!=1,error("invalid Pell generator"));
    if(!smooth(y,S),next);
    X=x;Y=y;
    for(h=1,bound,
      if(X%2==1 && smooth(Y,S), print("T ",id," ",(X-1)\2));
      old=X;X=x*X+D*y*Y;Y=y*old+x*Y;
    );
  );
  print("END ",id);
};
"""


def neighbors(supports):
    command = shlex.split(os.environ.get("GP_COMMAND", "gp -fq"))
    requests = [f"twins({i},{list(S)});" for i, S in enumerate(supports)]
    done = subprocess.run(command, input=GP + "\n".join(requests) + "\nquit\n",
                          capture_output=True, text=True, check=True)
    if done.stderr.strip():
        raise RuntimeError(done.stderr)
    results = [set() for S in supports]
    completed = set()
    for line in done.stdout.splitlines():
        parts = line.split()
        if parts[0] == "T":
            results[int(parts[1])].add(int(parts[2]))
        elif parts[0] == "END":
            completed.add(int(parts[1]))
        else:
            raise RuntimeError(line)
    assert completed == set(range(len(supports)))
    return dict(zip(supports, results))


def block_support(n, k, primes):
    bits = 0
    for u in range(n, n + k):
        for i, p in enumerate(primes):
            if u % p == 0:
                bits |= 1 << i
                while u % p == 0:
                    u //= p
        if u != 1:
            return None
    return bits


def prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))


def main(width, preview=False):
    assert 104 <= width <= 202 and width % 2 == 0
    primes = primes_to(width - 3)
    nlarge = sum(p >= 101 for p in primes)
    geometry = {}
    # If a contains no smooth pair at distance one or two, there are at
    # most ceil(a/3) smooth positions. Each nonsmooth position needs a
    # different p>=101 present on both sides of the separation.
    for d in range(101, width - 4):
        for a in range(3, d + 1):
            if a - (a + 2) // 3 > nlarge:
                break
            for b in range(3, min(a, width - d - 2) + 1):
                if can_hide_all_pairs(d, a, b):
                    geometry[(d, a, b)] = anchor(d, a, b)

    sets = sorted({S for S, i in geometry.values()})
    print("width", width, "residual_geometries", len(geometry),
          "anchor_prime_sets", len(sets), "largest_anchor", max(map(len, sets), default=0),
          "squarefree_subsets", sum(2**len(S)-1 for S in sets),
          "largest_D", max((2*prod(S) for S in sets), default=0), flush=True)
    if preview:
        return
    baseline = (2, 3, 5, 7)
    twin = neighbors(sorted(set(sets) | {baseline}))
    assert len(twin[baseline]) == 23 and max(twin[baseline]) == 4374
    for S in sets:
        for u in twin[S]:
            assert block_support(u, 2, S) is not None
    matches = []
    checks = 0
    for (d, a, b), (S, i) in sorted(geometry.items()):
        for u in twin[S]:
            n = u - i
            if n < 1:
                continue
            checks += 1
            left = block_support(n, a, primes)
            if left is not None and left == block_support(n + d, b, primes):
                matches.append((n-1, n+d-1, a, b))
    bad = [z for z in matches if not any(prime(p) for p in range(z[0], z[1] + 1))]
    print("anchor_tests",checks)
    print("equal_support_pairs", sorted(matches))
    print("prime_free_pairs", sorted(bad))
    assert not bad


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--width", type=int, default=150)
    parser.add_argument("--preview", action="store_true")
    args = parser.parse_args()
    main(args.width, args.preview)
