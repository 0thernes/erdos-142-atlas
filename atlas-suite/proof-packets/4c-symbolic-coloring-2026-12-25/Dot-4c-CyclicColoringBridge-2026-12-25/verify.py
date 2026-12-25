from itertools import combinations
from fractions import Fraction
import json
from pathlib import Path
P=Path(__file__).parent

def edges(n,cyclic):
 return sorted({(1<<x)|(1<<y)|(1<<z) for x,y,z in combinations(range(n),3) if any(((a+c-2*b)%n==0 if cyclic else a+c==2*b) for a,b,c in ((x,y,z),(x,z,y),(y,x,z)))})
def independent(n,E):
 for k in range(n,-1,-1):
  for s in combinations(range(n),k):
   mask=sum(1<<v for v in s)
   if all(mask&e!=e for e in E):return set(s)
def cover(n,A):
 S=[{(a+t)%n for a in A} for t in range(n)];assert all(sum(v in s for s in S)==len(A) for v in range(n))
 U=set(range(n));C=[];charge={}
 while U:
  W=max((s&U for s in S),key=len);assert W
  for v in W:charge[v]=Fraction(1,len(W))
  C.append(sorted(W));U-=W
 H=sum((Fraction(1,j) for j in range(1,len(A)+1)),Fraction(0))
 assert sum(charge.values())==len(C)
 assert all(sum(charge[v] for v in s)<=H for s in S)
 assert len(C)<=Fraction(n,len(A))*H
 return C,H
rows=[];interval={}
for n in range(1,19):
 E=edges(n,False);A=independent(n,E);interval[n]=len(A)
 Ec=edges(n,True);B=independent(n,Ec);C,H=cover(n,B)
 assert interval[(n+1)//2]<=len(B)<=len(A)
 assert all(all(sum(1<<v for v in s)&e!=e for e in Ec) for s in C)
 assert len(C)*len(B)>=n
 rows.append(dict(n=n,interval=len(A),cyclic=len(B),witness=sorted(B),greedy_colors=len(C),cover=C,harmonic_bound=str(Fraction(n,len(B))*H),cyclic_edges=len(Ec)))
print(json.dumps({'rows':rows,'maxima_scope':'exhaustive combinations for n<=18','proof_scope':'finite checks; analytic all-N equivalence'},indent=2))
