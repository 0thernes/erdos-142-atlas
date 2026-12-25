from itertools import combinations,product
from fractions import Fraction as F

B=10
Ds=[(0,2,7),(0,2,5)]
names=("x","y","z","c","cprime")
# Count rows in every cut flattening over Q or Fp.
def tensor_entries(D):
    vals=[*([D]*3),(-1,0,1),(-1,0,1)]
    return [idx for idx in product(range(3),repeat=5)
            if vals[0][idx[0]]+vals[2][idx[2]]-2*vals[1][idx[1]]+vals[3][idx[3]]
            ==B*vals[4][idx[4]]]
def flat(entries,cut):
    oth=tuple(i for i in range(5) if i not in cut)
    M=[[0]*(3**len(oth)) for _ in range(3**len(cut))]
    for t in entries:
        i=sum(t[p]*3**j for j,p in enumerate(cut)); k=sum(t[p]*3**j for j,p in enumerate(oth)); M[i][k]=1
    return M
def rank(M,p=0):
    M=[list(map(F,row)) if p==0 else [x%p for x in row] for row in M];n=len(M);m=len(M[0])
    r=0
    for k in range(m):
        piv=next((i for i in range(r,n) if M[i][k]),None)
        if piv is None:continue
        M[r],M[piv]=M[piv],M[r]
        if p:
            u=pow(M[r][k],-1,p)
            M[r]=[u*x%p for x in M[r]]
            for i in range(r+1,n):
                v=M[i][k]
                if v:M[i]=[(a-v*b)%p for a,b in zip(M[i],M[r])]
        else:
            v=M[r][k];M[r]=[x/v for x in M[r]]
            for i in range(r+1,n):
                v=M[i][k]
                if v:M[i]=[a-v*b for a,b in zip(M[i],M[r])]
        r+=1
        if r==n:break
    return r
e=[tensor_entries(D) for D in Ds]
print("nonzero entries",*(len(a) for a in e))
for k in (1,2):
    for cut in combinations(range(5),k):
        mm=[flat(a,cut) for a in e]
        ranks=[tuple(rank(M,p) for p in (0,2,3,5,7)) for M in mm]
        print(tuple(names[i] for i in cut),ranks,"DIFF" if ranks[0]!=ranks[1] else "")

