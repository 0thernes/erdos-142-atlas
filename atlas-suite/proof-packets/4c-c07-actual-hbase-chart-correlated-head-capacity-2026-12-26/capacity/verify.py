from fractions import Fraction as F
from itertools import product
from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent
Q=16
def f(i): return F(3*i+1,3*Q)
def T(u,k):
    for j in range(k): u=(F(1,2)-2*u)%1
    return u
def shift(A): return (F(0),F(1,6),F(1,4))[(len(A)+sum(A))%3]
def classify(x,full=False):
    A=[]; reps=[]
    for i in x:
        u=T(f(i),sum(A)); a=shift(A)
        if a+(F(0) if full else F(1,4))<u<a+F(1,2): A.append(0)
        elif a+F(1,2)<u<a+F(3,4): A.append(1)
        else: return None
        reps.append(u)
    return tuple(A),tuple(reps)
def bad(x,y,z,data):
    for j in range(len(x)):
        bits=[data[w][0][j] for w in (x,y,z)]
        defect=data[x][1][j]+data[z][1][j]-2*data[y][1][j]
        assert defect.denominator==1
        if len(set(bits))>1: return defect==-1
        assert defect==0
    return False
def scan(d,full):
    data={x:classify(x,full) for x in product(range(Q),repeat=d)}
    data={x:a for x,a in data.items() if a is not None}
    ctr=badctr=two=0
    counts={k:0 for k in range(d+1)}
    for A,reps in data.values(): counts[sum(A)]+=1
    for x,y in product(data,repeat=2):
        z=tuple((2*b-a)%Q for a,b in zip(x,y))
        if z in data:
            ctr+=1
            if bad(x,y,z,data):
                badctr+=1
                if x==z: two+=1
    return len(data),counts,ctr,badctr,two
# A half-width safe block is mixed-count. State history changes suffix shift.
rows=[]
for d in (1,2,3):
    n,counts,ctr,badctr,two=scan(d,False)
    assert n==(Q//2)**d and badctr==two==0
    assert counts=={k:(Q//4)**d*__import__('math').comb(d,k) for k in range(d+1)}
    rows.append((d,n,counts,ctr))
# Restore forbidden lower quarter: negative first split appears in actual grid.
full=scan(2,True); assert full[3]>0 and full[4]>0
# Exact predecessor manifest fingerprints verified in the archived private replay.
# This standalone arithmetic replay does not reopen those private source files.
pins={'Dot-C07-PhysicalTerminalFubini-2026-12-26': 'c066a9e54a9ed7a64ad261ec000359175d6b8d309a83949f8597267825fb74be', 'Dot-C07-PrefixShift-ConstructiveBlock-2026-12-26': 'fd8732384e9019002975853cefc1fd9a7900bbe8319288bd3dfc46274478e7db'}
print(json.dumps({'mixed_reset_rows':rows,'restored_lower_quarter_mutation':full,'source_manifests':pins},indent=2,sort_keys=True))
