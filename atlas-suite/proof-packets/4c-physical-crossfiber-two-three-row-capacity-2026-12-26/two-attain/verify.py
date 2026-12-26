from fractions import Fraction as F
from itertools import product
from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent
def T(u,k):
 for _ in range(k):u=(F(1,2)-2*u)%1
 return u
def f(u):return min(F(1,2),F(1,6)+u)
def g(v):return min(F(1,2),F(2,3)-2*v)
def classify(x,Q,k):
 a=T(F(3*x[0]+1,3*Q),k)
 if 0<a<F(1,2):bit=0; length=f(a)
 elif F(1,2)<a<F(3,4):bit=1; length=g(a-F(1,2))
 else:return None
 b=T(F(3*x[1]+1,3*Q),k+bit)
 if not F(1,2)<b<F(1,2)+length or b==F(3,4):return None
 return ((bit,int(b>F(3,4))),(a,b))
rows=[]
for Q in (12,16,24):
 for k in range(4):
    data={x:classify(x,Q,k) for x in product(range(Q),repeat=2)}
    data={x:r for x,r in data.items() if r is not None}
    n=two=0
    for x,y in product(data,repeat=2):
      z=tuple((2*b-a)%Q for a,b in zip(x,y))
      if z not in data:continue
      n+=1; two+=x==z and x!=y
      for j in range(2):
        labels=tuple(data[w][0][j] for w in (x,y,z))
        defect=data[x][1][j]+data[z][1][j]-2*data[y][1][j]
        assert defect.denominator==1
        if len(set(labels))>1:
            assert defect>=0
            break
        assert defect==0
    rows.append({'Q':Q,'k':k,'accepted':len(data),'APs':n,'repeated_nonconstant':two})
# Scalar strict negative relations ruled out at all interval endpoints by exact open range.
controls=0
for i in range(1,72):
 for j in range(1,72-i):
    u,w=F(i,144),F(j,144);v=(u+w)/2
    assert f(u)+f(w)+g(v)<=1
    controls+=1
assert F(7,36)+F(7,72)==F(7,24)>F(1,4)
assert F(7,24)<F(580518528116805469012,10**21)**2
# Archived exact predecessor fingerprints (validated privately).
# Portable replay does not open absent predecessor files.
pins={'Dot-C07-CorrelatedHeadCapacity-2026-12-26': 'de35a69879b5f9b6779566cf009ca9026a90d4c27700a8d21316fd351bfb572e', 'Dot-C07-TwoRowCorrelatedCap-2026-12-26': '2aa42226b3e4f57e48ae133f6b0c48532f4f5691ed4d49fef0b4b424198a79df'}
print(json.dumps({'rows':rows,'AP_total':sum(r['APs'] for r in rows),'repeated_total':sum(r['repeated_nonconstant'] for r in rows),'scalar_controls':controls,'source_manifests':pins},indent=2,sort_keys=True))
