from itertools import combinations,product
from math import gcd
from collections import defaultdict
from functools import reduce

def transfer(B,D):
    m=[[0]*3 for _ in range(3)]
    for x,y,z in product(D,repeat=3):
        delta=x+z-2*y
        for c in (-1,0,1):
            n=delta+c
            if n%B==0:
                k=n//B
                assert -1<=k<=1
                m[c+1][k+1]+=1
    return m

def det3(a):
    return a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])-a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])+a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0])

def smith3(a):
    d1=reduce(gcd,(abs(x) for row in a for x in row),0)
    d2=reduce(gcd,(abs(a[i][j]*a[k][l]-a[i][l]*a[k][j]) for i,k in combinations(range(3),2) for j,l in combinations(range(3),2)),0)
    d3=abs(det3(a))
    if d1==0:return ()
    if d2==0:return (d1,)
    assert d2%d1==0
    if d3==0:return (d1,d2//d1)
    assert d3%d2==0
    return (d1,d2//d1,d3//d2)

def countAP(M,n):
    v=[0,1,0]
    for _ in range(n):v=[sum(v[i]*M[i][j] for i in range(3)) for j in range(3)]
    return v[1]

def words(B,D,n):
    return [sum(d*B**i for i,d in enumerate(ds)) for ds in product(D,repeat=n)]
def witness(B,D,n):
    A=set(words(B,D,n))
    for x,z in combinations(sorted(A),2):
        if (x+z)%2==0 and (x+z)//2 in A:return x,(x+z)//2,z

def no_ap(D):
    s=set(D)
    return all((x+z)%2 or (x+z)//2 not in s for x,z in combinations(D,2))

for B in range(3,21):
    groups={}
    for k in range(2,min(6,B+1)):
        for D in combinations(range(B),k):
            if not no_ap(D):continue
            M=transfer(B,D)
            assert M[1][1]==k
            c=countAP(M,2)-k*k
            key=(k,smith3(M),sum(x*x for row in M for x in row))
            old=groups.get(key)
            if old is not None and bool(old[2]) != bool(c):
                P,N=(old,(D,M,c)) if old[2]==0 else ((D,M,c),old)
                print("B",B,"k",k,"Smith",key[1],"Frobenius²",key[2])
                print("safe n2",P,"bad n2",N)
                print("safe witnesses n=3,",witness(B,P[0],3),"bad witness",witness(B,N[0],2))
                raise SystemExit
            groups[key]=(D,M,c)
print("none")

