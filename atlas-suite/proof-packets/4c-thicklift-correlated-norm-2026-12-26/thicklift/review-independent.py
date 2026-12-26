from itertools import permutations
from collections import Counter
from math import gcd
from functools import reduce
import json
from pathlib import Path
path=json.loads(Path('balanced-M2.json').read_text())['path']; data=json.loads(Path('result.json').read_text())
T={0,1,10,11,15,18,23,33,38,41};U={6,8,13,17,23,27,32,36,42};D=(T,U)
def algebra(path):
    coef=[0]*(len(path)+1);state=[0,0,0];carry=0
    for i,row in enumerate(path):
        a=[u[0] for u in row];b=[u[1] for u in row]
        assert all(x in D[s] for s,x in zip(state,a)) and all(0<=u<=1 for u in b)
        A=a[0]+a[2]-2*a[1];B=b[0]+b[2]-2*b[1]
        coef[i]+=45**i*B;coef[i+1]+=45**i*A
        assert B+carry==0 and A%45==0;carry=A//45
        state=[int(x in ({23,33} if s==0 else {23,27,32,36})) for s,x in zip(state,a)]
    assert not any(coef) and carry==0 and state==[0,0,0]
    assert len(set(tuple(tuple(x) for x in r) for r in zip(*path)))==3
    return len(coef)
n=algebra(path);algebra([[(0,0),(23,0),(1,0)],[(1,1),(6,0),(11,0)]])
assert all(Counter(map(tuple,row))==Counter(map(tuple,list(zip(*path))[0])) for row in zip(*path))
A=[[r[i][j]-r[1][j] for r in path] for i in (0,2) for j in (0,1)]
def det(C):
 n=len(C);out=0
 for p in permutations(range(n)):
    s=(-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n));v=s
    for i,j in enumerate(p):v*=C[i][j]
    out+=v
 return out
C=[r[:4] for r in A];D0=det(C);assert D0==315
basis=[]
for j in range(4,35):
    v=[0]*35; v[j]=D0
    for k in range(4):
        c=[r[:] for r in C]
        for i in range(4):c[i][k]=-A[i][j]
        v[k]=det(c)
    g=reduce(gcd,v);v=[x//g for x in v]
    assert all(sum(x*y for x,y in zip(r,v))==0 for r in A)
    basis.append(v)
assert basis==data['integer_basis']
S=max(sum(abs(v[i]) for v in basis) for i in range(35));assert S==867
assert all(sum(r)==0 for r in A)
print(json.dumps(dict(symbolic_AP_coefficients=n,rank4_det=D0,free_integer_vectors=len(basis),row_l1=S,
                      distinct_histogram_symbols=len(Counter(map(tuple,list(zip(*path))[0]))),status='PASS')))
