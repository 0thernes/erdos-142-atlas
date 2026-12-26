"""Portable arithmetic demonstration of the encoded Bernstein criterion.
All fixtures here are newly invented public examples, NOT the 2,000
restricted source chart rows or a replay of those rows."""
from math import comb,factorial
from fractions import Fraction as Q
from copy import deepcopy
import json
def at(a,k):return a[k] if 0<=k<len(a) else 0
def expanded(b,k):
 n=len(b)-1
 return sum(at(b,j)*comb(n,j)*comb(n-j,k-j)*(-1)**(k-j) for j in range(k+1))
def expansion_ok(a,b):
 return len(a)>0 and len(a)==len(b) and all(expanded(b,k)==factorial(len(a)-1)*x for k,x in enumerate(a))
def row_ok(r):
 n,d,g,gb,db=[r[k] for k in ('N','D','G','GB','DB')]
 if not (r['scale']>0 and r['tden']>0 and n and d and len(g)==max(len(n),len(d)+1)):return False
 return (all(x==r['tden']*at(n,k)-r['t0']*at(d,k)-r['t1']*at(d,k-1) for k,x in enumerate(g)) and
         expansion_ok(g,gb) and expansion_ok(d,db) and min(gb)>=0 and min(db)>0)
def ev(a,v):return sum(x*v**k for k,x in enumerate(a))
def main():
 r={'scale':1,'tden':1,'t0':1,'t1':1,'N':[2,3],'D':[1,1],'G':[1,1,-1],'GB':[2,3,2],'DB':[1,2]}
 assert row_ok(r)
 for v in (Q(0),Q(1,3),Q(1,2),Q(2,3),Q(1)):
  assert ev(r['D'],v)>0
  assert Q(r['t0']+r['t1']*v,r['tden'])<=ev(r['N'],v)/ev(r['D'],v)
 bad=[]
 for key,ix,new in [('G',0,2),('DB',0,-1),('GB',1,0),('tden',None,0)]:
  a=deepcopy(r)
  if ix is None:a[key]=new
  else:a[key][ix]=new
  assert not row_ok(a)
  bad.append(key)
 print(json.dumps({'scope':'synthetic public comparator demonstration only','positive_fixtures':1,'rational_samples':5,'rejected_mutations':bad}))
if __name__=='__main__':main()
