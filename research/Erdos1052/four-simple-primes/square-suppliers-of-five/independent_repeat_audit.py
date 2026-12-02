"""Independently verify a capped-repeat preorder certificate using exact fractions."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import json,sys
import sympy as sp

SOURCE, OUTPUT = map(Path,sys.argv[1:])
CAP, LIMIT = 11, 1000
CORE = {3:1,5:1,7:1,13:1}
SUPPLIERS = [17,23,37,53,67,97,103,113,127,137,163,167,173,197]
PRIMES = [int(x) for x in sp.primerange(11,LIMIT+1) if x!=13]
def bump(d):return F(d+1,d)

@lru_cache(None)
def add_one(p,e):
 v=p**e+1
 fs={int(q):int(a) for q,a in sp.factorint(v).items()}
 x=1
 for q,a in fs.items():assert sp.isprime(q);x*=q**a
 assert x==v
 return fs

def check(case):
 r=case['supplier'];assert r in SUPPLIERS and case['cap']==CAP and case['open'] is None
 it=iter(case['preorder']);count=Counter();depth=0;mindef=None;minex=None;max_fixed=0;max_mand=0;max_bonus=0
 def walk(fixed,excluded,level):
  nonlocal depth,mindef,minex,max_fixed,max_mand,max_bonus
  depth=max(depth,level);max_fixed=max(max_fixed,len(fixed))
  row=next(it);op=row[0];count[op]+=1
  incoming=Counter()
  for p,e in fixed.items():incoming.update(add_one(p,e))
  if op=='valuation':
   p=row[1];assert p in fixed and incoming[p]>fixed[p];return
  # Every previously fixed contribution divides the positive balance 2n; the 2-adic count is not used.
  assert all(incoming[p]<=e for p,e in fixed.items())
  mandatory={p for p in fixed if p not in CORE}|{p for p,v in incoming.items() if p not in CORE and p!=2 and (p<2000000 or v>=2)}
  max_mand=max(max_mand,len(mandatory))
  if op=='count':
   assert mandatory==set(row[1]) and len(mandatory)>CAP;return
  assert len(mandatory)<=CAP
  exact=F(1)
  for p,e in fixed.items():exact*=bump(p**e)
  if op=='excess':
   delta=exact-2;assert delta>0
   minex=delta if minex is None else min(delta,minex);return
  # Source divisibility rules out this exponent for a still-undecided repeated p.
  def fails(p,e):return any((p**e+1)%(q**(a-incoming[q]+1))==0 for q,a in fixed.items())
  def min_allowed(p,history):
   e=2
   # Get the strongest exponent floor forced by the partial valuations and exact split history.
   e=max(e,incoming[p])
   while e in history or fails(p,e):
    e+=1
    if e>=max(2,incoming[p],max(history,default=1)+1)+6:break
   return e
  if op=='split':
   p,e=row[1:];assert sp.isprime(p) and p not in fixed
   assert e>=2 and all(j<incoming[p] or j in excluded.get(p,()) or fails(p,j) for j in range(2,e))
   walk(fixed|{p:e},excluded,level+1)
   walk(fixed,excluded|{p:set(excluded.get(p,()))|{e}},level+1)
   return
  assert op=='deficit'
  k=CAP-len(mandatory); upper=exact*bump(2**24)*bump(2000000)
  for p in mandatory-fixed.keys():upper*=bump(p**min_allowed(p,excluded.get(p,())))
  optional={p:p**min_allowed(p,excluded.get(p,())) for p in set(PRIMES)-mandatory-fixed.keys()}
  opts=sorted(list(optional.values())+[(LIMIT+1)**2]*k)[:k]
  if k:
   D=opts[-1];T=bump(D)
   small=[d for d in optional.values() if d<D]
   max_bonus=max(max_bonus,len(small))
   multiplier=T**k
   for d in small:multiplier*=bump(d)/T
   direct=F(1)
   for d in opts:direct*=bump(d)
   assert direct==multiplier
   upper*=multiplier
  delta=2-upper
  assert delta>0,(r,level,delta)
  mindef=delta if mindef is None else min(delta,mindef)
 fixed=CORE|{r:2,11:2}
 if r>=23:fixed[19]=2
 walk(fixed,{},0)
 assert next(it,None) is None
 assert sum(count.values())==case['stats']['nodes']
 return dict(supplier=r,nodes=sum(count.values()),leaves=sum(count.values())-count['split'],counts=dict(count),max_depth=depth,max_fixed=max_fixed,max_mandatory=max_mand,max_bonus=max_bonus,minimum_excess=float(minex) if minex else None,minimum_deficit=float(mindef) if mindef else None)
raw=SOURCE.read_bytes();cases=json.loads(raw);assert [c['supplier'] for c in cases]==SUPPLIERS
stats=[check(c) for c in cases]
result=dict(certificate_sha256=sha256(raw).hexdigest(),nodes=sum(c['nodes'] for c in stats),leaves=sum(c['leaves'] for c in stats),reports=stats)
OUTPUT.write_text(json.dumps(result,indent=2)+'\n');print(result['nodes'],result['leaves']);print(stats[:2])
