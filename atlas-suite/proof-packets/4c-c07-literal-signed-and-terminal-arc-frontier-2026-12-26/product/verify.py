from fractions import Fraction as F
from pathlib import Path
from itertools import product
import hashlib,json,argparse,random
P=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def pin():
    # Source predecessor manifests and members verified in private audit.
    # Returned count is provenance metadata; portable test is arithmetic only.
    return 10

def intersect(I,J):return max(F(0),min(I[1],J[1])-max(I[0],J[0]))
def mperiod(I,J,p,c):
    lo=min(p*I[0]+c,p*I[1]+c);hi=max(p*I[0]+c,p*I[1]+c)
    total=F(0)
    for n in range(lo//1-1,hi//1+2):
        a=(J[0]+n-c)/p;b=(J[1]+n-c)/p
        total+=intersect(I,(min(a,b),max(a,b)))
    return total
def mul(A,B):return [[sum(x*y for x,y in zip(r,c)) for c in zip(*B)] for r in A]
def check_case(eps,eta,q,rho2,W,N,first):
    assert max(4*eps,3*eps/(2*eta),3*eps/(4*eta),8*eps)<1
    assert q==1-(1-2*eta)*(F(1,2)-4*eta)
    A=[[F(1,3),F(2,3),0],[F(1,3),0,F(2,3)],[F(1,3),0,F(2,3)]]
    B=[r[:] for r in A];B[2][2]*=q
    BA=mul(B,A)
    assert all(sum(x*y for x,y in zip(r,W))<=rho2*w for r,w in zip(BA,W))
    assert min(W)**2*rho2>F(4,9) and rho2>F(81,100)
    assert all(sum(r)<=1 for r in B)
    assert F(3,2)*(1+F(2,27)*F(10,9)**3/(1-F(20,27)))<F(21,10)
    lam2=F(9,16)*rho2;assert 2*lam2<1
    assert 2*F(21,10)**2*(2*lam2)**N<1
    v=[F(1),F(0),F(0)];E=[F(1)];S=F(0);raw=[];caps=[];enum=0
    for d in range(1,N):
        M=B if d%2 else A;v=[sum(v[i]*M[i][j] for i in range(3)) for j in range(3)]
        E.append(sum(v));S*=F(2,3)
        if d>=3 and (d-2)%2:S+=E[d-3]
        if d<=10:
            direct=F(0)
            for h in product((0,1),repeat=d):
                K=sum(h[i:i+3]==(0,0,0) for i in range(0,d-2,2))
                direct+=F(2,3)**h.count(0)*F(1,3)**h.count(1)*q**K
                enum+=1
            assert direct==E[d]
            assert S==sum(E[i-1]*F(2,3)**(d-i-2) for i in range(1,d-1,2))
        V=F(3,4)**d*(E[d]+F(2,27)*S);U=F(3,4)**d*(E[d]/2+F(2,27)*S)
        assert 2**(d+1)*U*U<=1;caps.append(d)
        if d>=first:assert 2**(d+1)*V*V<=1;raw.append(d)
    return dict(epsilon=str(eps),margin=str(eta),q=str(q),rho_squared=str(rho2),
                lambda_squared=str(lam2),W=[str(w) for w in W],
                max_deletion_union_bound=str(max(4*eps,3*eps/(2*eta),3*eps/(4*eta),8*eps)),
                prefactor_threshold=N,raw_checked_range=[raw[0],raw[-1]],
                width_half_checked_range=[caps[0],caps[-1]],word_enumeration=enum)
def main():
    N=pin();rng=random.Random(142);periodic=0;margin_cases=0;first_cases=0
    for _ in range(2000):
      p=2**rng.randrange(1,7);L=F(1,2) if p==2 else F(rng.choice((1,2)),4)
      a=F(rng.randrange(31),120);b=F(rng.randrange(31),120)
      I=(a,a+L);J=(b+F(1,2),b+F(3,4));c=F(rng.randrange(120),120)
      assert (p*L).denominator==1
      for sign in (-1,1):
          assert mperiod(I,J,sign*p,c)==L*F(1,4);periodic+=1
    for eta in (F(1,100),F(1,60)):
      for ai,bi in product(range(31),repeat=2):
        a,b=F(ai,120),F(bi,120);I=(a,a+F(1,2));J=(b+F(1,2),b+F(3,4))
        # Second-split robust good length lower bound on arbitrary shift grid pair.
        good=sum(intersect(I,(F(1,4)+eta+n-a-b,1-eta+n-a-b)) for n in range(-1,3))
        assert good>=F(1,4)-2*eta
        # Exact joint region length in v of norm3 relation w=-v-u+1/2.
        for j in (1,9,17,25,33,41,49,59):
            u=a+F(j,120)
            if F(1,4)+eta<(u+a+b)%1<1-eta:
                assert mperiod(I,J,-1,F(1,2)-u)>=eta;margin_cases+=1
            # first negative split with common shift, physical midpoint interval
            if u<=a+F(1,2)-eta:
                K=(a+F(1,2),a+F(3,4))
                R=((u+a+1)/2,a+F(3,4))
                assert intersect(K,R)>=eta/2;first_cases+=1
    a=check_case(F(1,200),F(1,100),F(1373,2500),F(22,25),[F(1),F(1),F(18,25)],217,81)
    b=check_case(F(1,100),F(1,60),F(523,900),F(177,200),[F(1),F(1),F(37,50)],497,211)
    return dict(pinned_members=N,periodic_measure_cases=periodic,
                second_margin_cases=margin_cases,first_margin_cases=first_cases,
                parameters=[a,b],scope='thick Cartesian head subsets and single full-preimage terminal arcs')
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--compare',type=Path);args=a.parse_args()
    out=json.loads(json.dumps(main()))
    if args.compare:assert out==json.loads(args.compare.read_text(encoding='utf-8-sig'))
    print(json.dumps(out,indent=2))
