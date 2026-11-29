"""Check the 4-full-triple restrictions using the three published complete tables."""
import argparse
import gzip
import hashlib
from math import gcd, isqrt, prod
from pathlib import Path


HEIGHT = 10**18
FILES = {
    "abc.gz": "8d40b46d6962aa14b2f4723eafcbaa68644a786a5b35db0d706a22ce51fd912c",
    "radical.txt": "c28a87a2015c987d6665647117094cab4e9072a7d23301c5d89f892d3d2b2fb3",
    "smooth.txt": "80f3cd4e2535285f9a5c5811d9646b60523f7caef6fb0506202af761a743da98",
}


def primes(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p*p::p] = b"\x00" * ((limit-p*p)//p + 1)
    return [p for p in range(2, limit + 1) if sieve[p]]


def four_full(limit):
    possible_primes = primes(isqrt(isqrt(limit)))
    values = set()

    def enumerate_from(n, first):
        values.add(n)
        for j in range(first, len(possible_primes)):
            p = possible_primes[j]
            child = n*p**4
            if child > limit:
                break
            while child <= limit:
                enumerate_from(child, j+1)
                child *= p

    enumerate_from(1, 0)
    return values


def check_height(path):
    full = four_full(HEIGHT)
    rows = partial = 0
    with gzip.open(path, "rb") as file:
        for line in file:
            c,a = map(int,line.split())
            assert 0 < a <= c-a < c < HEIGHT
            if c in full and a in full:
                partial += 1
                assert c-a not in full
            rows += 1
    assert (rows, partial) == (14482065, 66608)
    # ABC@home covers c strictly below HEIGHT. Directly test equality.
    endpoint_pairs = [(a, HEIGHT-a) for a in full if a <= HEIGHT//2
                      and gcd(a,HEIGHT)==1 and HEIGHT-a in full]
    assert HEIGHT in full and not endpoint_pairs
    print("ABC@home:", rows, "rows;", partial, "with a,c 4-full; zero triples")
    print("Endpoint:", HEIGHT, "has", len(endpoint_pairs), "coprime 4-full decompositions")


def check_s_units(path, expected, is_squarefree_and_allowed):
    rows = 0
    with path.open("rb") as file:
        for line in file:
            if line.startswith(b"#") or not line.strip():
                continue
            prefix,a,plus,b,equals,c,_ = line.split()
            assert prefix.endswith(b":") and plus == b"+" and equals == b"="
            r,a,b,c = map(int,(prefix[:-1],a,b,c))
            assert 0 < a <= b < c and a+b == c and gcd(a,b)==1
            n = a*b*c
            assert is_squarefree_and_allowed(r) and n % r == 0
            # r|n, r squarefree, and no prime of n is absent from r.
            leftover = n
            while leftover > 1:
                common = gcd(leftover, r)
                assert common > 1
                leftover //= common
            assert n % r**4 != 0
            rows += 1
    assert rows == expected
    print(path.name + ":", rows, "rows; radicals verified; zero 4-full triples")


def main(folder):
    for name,digest in FILES.items():
        sha = hashlib.sha256()
        with (folder / name).open("rb") as file:
            for chunk in iter(lambda: file.read(2**20), b""):
                sha.update(chunk)
        assert sha.hexdigest() == digest, ("unexpected source file", name)
    check_height(folder/"abc.gz")
    limit = 10**7
    squarefree = bytearray(b"\x01") * (limit+1)
    for p in primes(isqrt(limit)):
        pp = p*p
        squarefree[pp::pp] = b"\x00" * (limit//pp)
    check_s_units(folder/"radical.txt",432408,lambda r: 0<r<=limit and squarefree[r])
    allowed_product = prod(primes(53))
    check_s_units(folder/"smooth.txt",1663449,lambda r: r>0 and allowed_product%r==0)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python without -O to retain the verification checks")
    parser = argparse.ArgumentParser()
    parser.add_argument("data_folder",type=Path)
    main(parser.parse_args().data_folder)
