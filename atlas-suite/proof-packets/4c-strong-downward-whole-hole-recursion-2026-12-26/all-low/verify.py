from fractions import Fraction as F
from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent
controls=seams=0
for j in range(1,9):
 N=2**j;m=(-2)**j
 for a in (F(0),F(1,4),F(1,6),F(2,3)):
  for z in [F(i,31) for i in range(31)]:
    pts=[(-z+l)/m%1 for l in range(N)]
    assert len(set(pts))==N
    halfopen=sum(0<=(t-a)%1<F(1,2) for t in pts)
    opened=sum(0<(t-a)%1<F(1,2) for t in pts)
    assert halfopen==N//2
    boundary=any((t-a)%1 in (F(0),F(1,2)) for t in pts)
    assert opened==N//2-int(boundary)
    seams+=boundary;controls+=1
h=F(1,288);c=F(7,24)
a1=h/(16*c*c);assert a1==F(1,392) and h/c==F(1,84)
A=F(84,83)*a1
assert (1+A)**2<(1+a1)**3
V=c;old=c;prev=None
for n in range(1,21):
    C=h**n/F(4)**(n-1);oldC=h**n/F(4)**(n*(n-1)//2)
    a=C/(16*c**(n+1))
    if prev is not None:assert a/prev==F(1,336)
    prev=a
    if n==2:assert V==old==F(131,1536)
    if n==3:assert V==old
    if n>=4:assert V>old
    assert c**n<=V<=c**n*(1+A)
    V=c*V+C/16;old=c*old+oldC/16
# Archived predecessor fingerprints; original bytes verified before staging.
pins={'Dot-C07-DownwardRepair-StrongGate-2026-12-26': 'b33659095e14c0164f72dbe02aa663502cb0651689518f66e03f41b022bcd2d3', 'Dot-C07-WholeHoleRecursiveRepair-2026-12-26': '855e03bf8ca24d95040a5699e3884cb01ae55ef0fc21260806409af21336a368'}
print(json.dumps({'half_arc_preimage_controls':controls,'null_seam_controls':seams,'recurrence_controls':20,'a1':str(a1),'full_hole_relative_upper':str(A),'source_manifests':pins},indent=2,sort_keys=True))
