"""Verify a 15-label model for the same left five-chain and central 1000 packet."""
from itertools import combinations
from pathlib import Path
import sys

def verify(positive):
    points=range(15)
    labels=list(combinations(points,3))
    bits={label:bool((positive >> i)&1) for i,label in enumerate(labels)}
    assert positive < 2**len(bits)
    assert all(bits[p]==sign for p,sign in [
        ((6,7,8),True),((6,7,9),False),((7,8,9),False),
        ((0,1,2),False),((1,2,3),False),((2,3,4),False)])
    for Q in combinations(points,4):
        a,b,c,d=(bits[p] for p in combinations(Q,3))
        assert (a==b==c) or (a==b and c==d) or (b==c==d)
    def chain(S,sign):
        return all(bits[S[i:i+3]]==sign for i in range(len(S)-2))
    assert not any(chain(S,True) for S in combinations(points,5))
    assert not any(chain(S,False) for S in combinations(points,6))
    for a,b in combinations(points,2):
        mid=range(a+1,b)
        for x,y in [(2,2),(1,3)]:
            assert not (any(chain((a,*u,b),True) for u in combinations(mid,x)) and
                        any(chain((a,*v,b),False) for v in combinations(mid,y)))
    print(f'15 labels, {len(labels)} orientation signs, all 1365 packet conditions and all four forbidden families verified.')

if __name__=='__main__':
    verify(int(Path(__file__).with_name('witness15.hex').read_text().strip(),16))
