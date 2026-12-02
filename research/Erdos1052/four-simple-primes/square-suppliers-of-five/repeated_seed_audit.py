"""Audit two numerical seeds for the single-residual-cube local construction."""
from math import isqrt, prod
from pathlib import Path
import json

here=Path(__file__).resolve().parent
source=json.loads((here/'finite-pattern.json').read_text())
fixed=json.loads((here/'dual173-if17-certificate.json').read_text())['must']
odd={3,5,7,13,37,67}
S={p:e for p,e in source['selected'] if e%2==0 or p in odd}
assert S[23]==4
for side,parts in [('above',S),('below',{p:e for p,e in S.items() if p!=23})]:
    assert all(parts[int(p)]==e for p,e in fixed.items())
    assert {p for p,e in parts.items() if e==1}=={3,5,7,13}
    assert {p for p,e in parts.items() if e%2}==odd and parts[37]==parts[67]==3
    assert all(all(p%v for v in range(2,isqrt(p)+1)) for p in parts)
    P=prod(1+p**e for p,e in parts.items())
    Q=prod(p**e for p,e in parts.items())
    assert all(P%(p**(e+1)) for p,e in parts.items())
    assert P%9!=0 and P%3==0
    delta=(P-2*Q)*10**12//(2*Q)
    assert (delta>0)==(side=='above')
    print(side,len(parts),'floor(10^12*(sigma*(S)/(2*S)-1)) =',delta)
