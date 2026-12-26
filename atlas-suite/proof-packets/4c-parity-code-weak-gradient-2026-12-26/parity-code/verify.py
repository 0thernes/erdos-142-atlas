from itertools import product,combinations
from fractions import Fraction
import json
ap_tests=0; inject_tests=0
examples=[]
for B,n in [(2,5),(4,3),(6,3),(10,2),(14,2)]:
    M=B//2
    words=list(product(range(B),repeat=n))
    centers=[Fraction(B-1,2),Fraction(B,2)]
    for m in centers:
        Qvals=sorted(set(sum((Fraction(a)-m)**2 for a in x) for x in words))
        for Q in Qvals:
            # deterministically greedy code, exact threshold for both gates
            den=(B-1)**2 if M%2 else max(1,B-2)**2
            C=[]
            for c in product(range(2), repeat=n):
                if all(Fraction(sum(a!=b for a,b in zip(c,d)))>16*Q/den for d in C):
                    C.append(c)
            T=[x for x in words if tuple(a%2 for a in x) in C and sum((Fraction(a)-m)**2 for a in x)<=Q]
            shift=(M+1)//2 if M%2 else M//2
            keys=[tuple((a//2+shift*(a%2))%M for a in x) for x in T]
            assert len(keys)==len(set(keys)) and len(T)<=M**n
            inject_tests+=len(T)
            S=[sum(a*B**i for i,a in enumerate(x)) for x in T if sum((Fraction(a)-m)**2 for a in x)==Q]
            Sset=set(S)
            assert all((x+z)%2 or (x+z)//2 not in Sset for x,z in combinations(S,2))
            ap_tests+=len(S)*(len(S)-1)//2
            if len(C)>1 and len(T)>0: examples.append([B,n,str(m),str(Q),len(C),len(T)])
result={'injectivity_checked_points':inject_tests,'AP_endpoint_pairs_checked':ap_tests,'multilabel_positive_controls':examples[:12],'status':'PASS'}
# Additional independent checks of arithmetic and radius packing.
from random import Random
rng=Random(20261226)
simplex=0; ratios=0; spheres=0
for M in range(10,1001,2):
    assert 8*(M-1)**2>=7*(Fraction(M)-Fraction(1,2))**2
    ratios+=1
for _ in range(3000):
    n=rng.randrange(1,100)
    V=[[rng.randrange(-30,31) for _ in range(n)] for _ in range(3)]
    d2=lambda x,y:sum((a-b)**2 for a,b in zip(x,y))
    lhs=sum(d2(x,y) for x,y in combinations(V,2))
    rhs=3*sum(sum(a*a for a in v) for v in V)-sum(sum(v[i] for v in V)**2 for i in range(n))
    assert lhs==rhs
    simplex+=1
# Verify circle representation scaling on rational centers and independent determinant reconstruction.
for B in (5,8,12):
    for _ in range(40):
        m=Fraction(rng.randrange(-20,21),rng.randrange(1,9))
        n=Fraction(rng.randrange(-20,21),rng.randrange(1,9))
        g={}
        for x,y in product(range(B),repeat=2):g.setdefault((x-m)**2+(y-n)**2,[]).append((x,y))
        for pts in g.values():
            if len(pts)<3:continue
            (x,y),(u,v),(a,b)=pts[:3]
            D=4*((u-x)*(b-y)-(v-y)*(a-x))
            R=u*u+v*v-x*x-y*y
            S=a*a+b*b-x*x-y*y
            A=2*(R*(b-y)-S*(v-y)); C=2*((u-x)*S-(a-x)*R)
            assert D and Fraction(A,D)==m and Fraction(C,D)==n
            vals={(D*i-A)**2+(D*j-C)**2 for i,j in pts}
            assert len(vals)==1
            spheres+=1
result.update({'simplex_exact_checks':simplex,'ratio_exact_checks':ratios,'circle_scale_groups':spheres}); print(json.dumps(result,indent=2))
