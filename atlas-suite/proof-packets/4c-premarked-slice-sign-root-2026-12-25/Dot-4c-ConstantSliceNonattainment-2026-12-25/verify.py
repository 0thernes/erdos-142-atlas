from itertools import product
from random import Random
from collections import Counter
from pathlib import Path
import json
r=Random(142);checks=Counter()
def sums(A,B,m):return {(a+b)%m for a in A for b in B}
def pre(A,m):return {x for x in range(2*m) if x%m in A}
for m in range(1,15):
 for _ in range(100):
  A={x for x in range(m) if r.randrange(2)};B={x for x in range(m) if r.randrange(2)};C={x for x in range(2*m) if r.randrange(2)}
  assert sums(pre(A,m),pre(B,m),2*m)==pre(sums(A,B,m),m)
  checks['full_preimage_sum']+=1
  assert pre(sums(A,B,m),m).isdisjoint(C)==sums(A,B,m).isdisjoint({x%m for x in C})
  checks['descent_disjointness']+=1
  U={x for x in range(2*m) if r.randrange(2)};V=U|{(x+m)%(2*m) for x in U}
  assert V==pre({x%m for x in U},m)
  checks['half_union']+=1
# All finite depths can retain 1/3 density at suitable modulus; do not infer finite contradiction.
depths=[]
for k in range(1,9):
 m=3*(2**k);S={x for x in range(m) if x%3==0}
 assert len(S)*3==m
 for j in range(1,k+1):
  d=m//(2**j);assert {(x+d)%m for x in S}==S
  checks['finite_depth_invariance']+=1
 depths.append({'modulus':m,'depth':k,'size':len(S)})
out={'status':'PASS','checks':dict(checks),'finite_depth_controls':depths,'scope':'finite group identities only; analytic argument uses circle measure'}
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+chr(10));print(json.dumps(out))
