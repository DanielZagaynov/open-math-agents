"""Exhaust equal-prime-support block configurations left by the smooth-pair census.

Run with Python 3.10+ and PARI/GP using python3 verify_308.py.
The optional GP_COMMAND environment variable specifies another GP invocation.
"""
import os
import shlex
import subprocess
from functools import cache
from itertools import combinations
from math import isqrt, prod


def primes_through(n):
    return tuple(p for p in range(2, n + 1)
                 if all(p % j for j in range(2, isqrt(p) + 1)))


PRIMES = primes_through(305)


@cache
def factors_of_difference(n):
    return frozenset(p for p in PRIMES if n % p == 0)


def nearby_pair(bits):
    return bool(bits & ((bits >> 1) | (bits >> 2)))


def removals_needed(bits):
    """Minimum deletions to leave positions spaced at least three apart."""
    remaining = bits
    retained = 0
    while remaining:
        first = remaining & -remaining
        retained += 1
        remaining &= ~(first | first << 1 | first << 2)
    return bits.bit_count() - retained


def can_lack_smooth_pair(d, a, b, large_primes):
    choices = []
    for p in large_primes:
        alignments = []
        for h in range((d - a + p) // p, (d + b - 1) // p + 1):
            # i in the earlier block and i+hp in the later block.
            for i in range(max(0, d - h*p), min(a, d + b - h*p)):
                alignments.append((1 << i, 1 << (i + h*p - d)))
        if alignments:
            choices.append(alignments)
    if a - (a + 2) // 3 > len(choices):
        return False
    choices.sort(key=len)
    count = len(choices)
    possible_left = [0] * (count + 1)
    possible_right = [0] * (count + 1)
    for j in reversed(range(count)):
        possible_left[j] = possible_left[j + 1]
        possible_right[j] = possible_right[j + 1]
        for left, right in choices[j]:
            possible_left[j] |= left
            possible_right[j] |= right

    @cache
    def visit(j, left, right):
        if not nearby_pair(left) and not nearby_pair(right):
            return True
        if j == count:
            return False
        if nearby_pair(left & ~possible_left[j]) or nearby_pair(right & ~possible_right[j]):
            return False
        if max(removals_needed(left), removals_needed(right)) > count - j:
            return False
        return any(visit(j + 1, left & ~i, right & ~v) for i, v in choices[j])

    return visit(0, (1 << a) - 1, (1 << b) - 1)


def anchor_family(d, a, b):
    """Select one family. At least one pair in it obeys its stated prime cap."""
    sets_at = {}
    blocks = [range(a), range(d, d + b)]
    for block, other in [(blocks[0], blocks[1]), (blocks[1], blocks[0])]:
        for i in block:
            sets_at[i] = frozenset.union(*(factors_of_difference(abs(i - j)) for j in other))
    pair_sets = {i: tuple(sorted(sets_at[i] | sets_at[i + 1]))
                 for block in blocks for i in range(block.start, block.stop - 1)}
    pos = min(pair_sets, key=lambda i: (prod(pair_sets[i]), len(pair_sets[i]), i))
    S = pair_sets[pos]
    # Each record gives (allowed primes, threshold, cap on primes above it, relative position).
    uncapped = [(S, 0, len(S), pos)]
    if 2 * prod(S) < 10**14:
        return uncapped

    alternatives = [(2 * prod(S), uncapped)]
    for block in blocks:
        for shift in [0, 1]:
            positions = range(block.start + shift, block.stop - 1, 2)
            if not positions:
                continue
            threshold = positions[-1] + 1 - positions[0]
            combined = set().union(*(pair_sets[i] for i in positions))
            cap = sum(p > threshold for p in combined) // len(positions)
            family = [(pair_sets[i], threshold, cap, i) for i in positions]
            largest_D = max(2 * prod(p for p in s if p <= threshold)
                            * prod(sorted((p for p in s if p > threshold), reverse=True)[:cap])
                            for s, _, _, _ in family)
            alternatives.append((largest_D, family))
    return min(alternatives, key=lambda candidate: candidate[0])[1]


def coefficients(s, threshold, cap):
    lower = [p for p in s if p <= threshold]
    upper = [p for p in s if p > threshold]
    products = {prod(x)*prod(y) for i in range(len(lower) + 1)
                for x in combinations(lower, i)
                for j in range(min(cap, len(upper)) + 1)
                for y in combinations(upper, j)}
    return sorted(2*q for q in products if q != 2)


GP = r"""
smooth(n,S) = { for(i=1,#S,while(n%S[i]==0,n/=S[i])); return(n==1); };
twins(id,S,ds) = {
  my(bound=max(12,(S[#S]+1)\2),D,f,x,y,X,Y,old);
  for(i=1,#ds,
    D=ds[i];
    f=quadunit(4*D); if(norm(f)==-1,f=f^2);
    x=component(f,2); y=component(f,3);
    if(x<=0 || y<=0 || x^2-D*y^2!=1,error("invalid positive Pell generator"));
    if(!smooth(y,S),next);
    X=x; Y=y;
    for(h=1,bound,
      if(X%2==1 && smooth(Y,S),print("T ",id," ",(X-1)\2));
      old=X; X=x*X+D*y*Y; Y=y*old+x*Y;
    );
  );
  print("END ",id);
};
"""


def smooth_neighbors(jobs):
    requests = [f"twins({j},{list(s)},{ds});" for j, (s, ds) in enumerate(jobs)]
    command = shlex.split(os.environ.get("GP_COMMAND", "gp -fq"))
    program = GP + "\n".join(requests) + "\nquit\n"
    result = subprocess.run(command, input=program, text=True, capture_output=True, check=True)
    if result.stderr.strip():
        raise RuntimeError(result.stderr)
    neighbors = [set() for job in jobs]
    finished = set()
    for line in result.stdout.splitlines():
        fields = line.split()
        if len(fields) == 3 and fields[0] == "T":
            neighbors[int(fields[1])].add(int(fields[2]))
        elif len(fields) == 2 and fields[0] == "END":
            finished.add(int(fields[1]))
        else:
            raise RuntimeError(line)
    assert finished == set(range(len(jobs)))
    return neighbors


def support_of_block(start, length, allowed):
    mask = 0
    for entry in range(start, start + length):
        n = entry
        for i, p in enumerate(allowed):
            if n % p == 0:
                mask |= 1 << i
                while n % p == 0:
                    n //= p
        if n != 1:
            return None
    return mask


def geometries(width):
    primes = primes_through(width - 3)
    large = [p for p in primes if p >= 101]
    configurations = {}
    for d in range(101, width - 4):
        for a in range(3, d + 1):
            if a - (a + 2) // 3 > sum((a+p-1)//p for p in large):
                continue
            if a > 100:
                raise ValueError("Multiple occurrences per block would require new handling")
            for b in range(3, min(a, width-d-2) + 1):
                if can_lack_smooth_pair(d, a, b, large):
                    configurations[d, a, b] = anchor_family(d, a, b)
    return primes, configurations


def search(width):
    primes, configurations = geometries(width)
    tasks = sorted({(s,t,h) for family in configurations.values() for s,t,h,_ in family})
    jobs = [(s,coefficients(s,t,h)) for s,t,h in tasks]
    twins = dict(zip(tasks, smooth_neighbors(jobs)))
    for (s,t,h), values in twins.items():
        assert all(support_of_block(u, 2, s) is not None for u in values)
    starts_checked = 0
    matches = []
    for (d, a, b), family in configurations.items():
        starts = {u-i for s,t,h,i in family for u in twins[s,t,h] if u>i}
        for n in starts:
            starts_checked += 1
            left = support_of_block(n, a, primes)
            if left is not None and left == support_of_block(n+d, b, primes):
                matches.append((n-1,n+d-1,a,b))
    statistics = (len(configurations),len(tasks),sum(len(ds) for _,ds in jobs),
                  max(max(ds) for _,ds in jobs),starts_checked,len(matches))
    print(f"G<={width}: configurations, tasks, Pell coefficients, maximum D, "
          f"positive starts, equal-support hits = {statistics}", flush=True)
    if matches:
        raise AssertionError(matches)
    return statistics


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python without -O to retain all verification checks")
    s = (2,3,5,7)
    sample, = smooth_neighbors([(s,coefficients(s,0,len(s)))])
    assert (len(sample),max(sample)) == (23,4374)
    print("Lehmer reference set: 23 pairs, largest start 4374", flush=True)
    assert search(200) == (67,42,7990,1373640848580,3846,0)
    assert search(308) == (409,209,180975,44079196941780,73501,0)
