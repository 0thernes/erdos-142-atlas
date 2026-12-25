from fractions import Fraction
from pathlib import Path
import json
rows=0;low=0;high=0;ties=0
for k in range(3,97):
 a=k-1;b=k-2;D=k*k-k+1
 for N in sorted(set(range(k+1,2049)) | {D-1,D,D+1}):
  if N<=k:continue
  m=b*N+1
  if N<=D:d,p,q=D,a*a,b*a;low+=1
  else:d,p,q=a**3*N,m*a*a,m*b*a;high+=1
  if N==D:ties+=1
  assert d>0 and 0<=q<=p<=d and 2*p<=d+q
  for hit in (0,1):
   assert hit*p+(k-hit)*q<=a*p
   assert (k-hit)*(p-q)<=a*(d-p)
  det=d*(N*q+p-q)-N*p*p
  assert det>=0
  if N<=D:assert det==a*(D-N)
  else:assert det==0 and d-m*D==N-D
  sa2=Fraction(a*a*N,D);lass=Fraction(b*N+1,a)
  assert Fraction(N*p,d)==min(sa2,lass)
  assert sa2-lass==Fraction(N-D,a*D)
  rows+=1
Path('general-replay.json').write_text(json.dumps({'scope':'Integer scalar witness inequalities for hit-count 0 or 1; does not assert existence of regular groups of arbitrary N. Universality follows from Lean theorem and actual regularity hypothesis.','checked':rows,'below_and_at':low,'above':high,'ties':ties,'k_range':[3,96]},indent=2))
print(rows,low,high,ties)
