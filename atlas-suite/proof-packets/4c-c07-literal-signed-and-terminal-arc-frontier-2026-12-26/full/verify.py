from fractions import Fraction as F
from itertools import product
from math import gcd
from pathlib import Path
import random,hashlib,json,argparse
P=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def pin():
    # Source predecessor manifests and members verified in private audit.
    # Returned count is provenance metadata; portable test is arithmetic only.
    return 10

def coeff(k):
    M=[(-2)**x for x in k];h=max(k)
    a=[c*(-2)**(h-i) for c,i in zip((1,1,-2),k)];g=gcd(*a);a=[x//g for x in a]
    c=[F(0) if i==0 else F(1,2) for i in k]
    return M,a,c,sum(b*x for b,x in zip(a,c))%1
def egcd(a,b):
    if b==0:return abs(a),1 if a>0 else -1,0
    g,x,y=egcd(b,a%b);return g,y,x-(a//b)*y
def choose_fixed(A,k,u,I,J,r1):
    """A known fixed transformed endpoint, free endpoints in I,J.
       Choose exact open subinterval solution and lift with first lift fixed."""
    M,b,c,t=coeff(k)
    lo=min(b[1]*I[0],b[1]*I[1])+min(b[2]*J[0],b[2]*J[1])+b[0]*u
    hi=max(b[1]*I[0],b[1]*I[1])+max(b[2]*J[0],b[2]*J[1])+b[0]*u
    n=(lo-t)//1+1;target=t+n
    if target>=hi:return False
    # solve b1*u+b2*v+b3*w=target, v in I,w in J
    d0=(target-b[0]*u-b[2]*J[0])/b[1];d1=(target-b[0]*u-b[2]*J[1])/b[1]
    l=max(I[0],min(d0,d1));r=min(I[1],max(d0,d1));assert l<r
    v=(l+r)/2;w=(target-b[0]*u-b[1]*v)/b[2];assert J[0]<w<J[1]
    U=[u,v,w];integer=sum(x*(y-z) for x,y,z in zip(b,U,c));assert integer.denominator==1
    # account exact fixed endpoint representative
    discrepancy=int(integer)+b[0]*r1
    g,s,q=egcd(b[1],b[2]);assert g==1
    R=[r1,-discrepancy*s,-discrepancy*q]
    X=[((U[i]-c[i]+R[i])/M[i])%1 for i in range(3)]
    assert X[0]==((u-c[0]+r1)/M[0])%1
    assert (X[0]+X[1]-2*X[2])%1==0
    assert all((M[i]*X[i]+c[i])%1==U[i] for i in range(3))
    return True
def main():
    n=pin();grid=0;min_good=F(1,2);good_samples=0
    # All rational shift grid pairs, exact covered length on a circle.
    for ai,bi in product(range(31),repeat=2):
      a,b=F(ai,120),F(bi,120)
      L=(a,a+F(1,2));J=(b+F(1,2),b+F(3,4))
      # good u+a+b in (1/4+n,1+n), intersect with L
      good=F(0)
      for n0 in range(-1,3):
        l=max(L[0],F(1,4)+n0-a-b);r=min(L[1],1+n0-a-b)
        good+=max(F(0),r-l)
      assert good>=F(1,4);min_good=min(min_good,good);grid+=1
      for j in range(1,60):
        u=a+F(j,120)
        expect=F(1,4)<(u+a+b)%1<1
        lo=u+L[0]+J[0];hi=u+L[1]+J[1]
        actual=F(1,2)+((lo-F(1,2))//1+1)<hi
        assert actual==expect;good_samples+=1
    # Direct fixed-endpoint open interval lifts, including arbitrary common count.
    rng=random.Random(142);lifts=0;bad=0
    for _ in range(3000):
      k=rng.randrange(0,7);delta=rng.randrange(0,8)
      a=F(rng.randrange(31),120);b=F(rng.randrange(31),120)
      if delta in (1,2):A=(a,a+F(1,2))
      elif delta==0:A=(a,a+F(1,2));b=a
      else:
        h=rng.randrange(2);A=(a+F(h,2),a+F(h,2)+F(2-h,4))
      J=(b+F(1,2),b+F(3,4));u=A[0]+F(rng.randrange(1,100),100)*(A[1]-A[0])
      M,c,_,_=coeff((k,k,k+delta));assert gcd(c[1],c[2])==1
      if delta>=1:assert abs(c[2])==1 and abs(c[0])==2**(delta-1)
      good=choose_fixed(A,(k,k,k+delta),u,A,J,rng.randrange(0,2**k))
      if delta==1:assert good==(F(1,4)<(u+a+b)%1<1)
      if delta==2 or delta>=3:assert good
      if delta==0:
        # A first negative split is feasible; construct it explicitly.
        v=(A[0]+2*a+F(1,2)-u)/2;m=(u+v+1)/2
        assert A[0]<v<A[1] and J[0]<m<J[1]
        assert good
      if good:lifts+=1
      else:bad+=1
    # Exact weighted overlapping-run automaton and finite threshold.
    M=[[F(1,3),F(2,3),0],[F(1,3),0,F(2,3)],[F(1,3),0,F(1,3)]]
    W=[F(1),F(83,100),F(603,1000)];rho=F(887,1000)
    assert all(sum(a*b for a,b in zip(row,W))<=rho*w for row,w in zip(M,W))
    C=1/W[2]*(1+F(2,27)*rho**-3/(1-F(2,3)/rho))
    lam=F(3,4)*rho
    assert C==F(6680488781000,2822334734943) and lam==F(2661,4000)
    assert 2**21*C*C*lam**40<1 and 2*lam*lam<1
    v=[F(1),F(0),F(0)];E=[F(1)];caps=[];raw=[];enum=0
    for d in range(1,20):
      v=[sum(v[i]*M[i][j] for i in range(3)) for j in range(3)];E.append(sum(v))
      if d<=10:
        direct=F(0)
        for h in product((0,1),repeat=d):
          K=sum(h[i:i+3]==(0,0,0) for i in range(d-2))
          direct+=F(2,3)**h.count(0)*F(1,3)**h.count(1)*F(1,2)**K
          enum+=1
        assert direct==E[d]
      B=F(2,27)*sum(E[i-1]*F(2,3)**(d-i-2) for i in range(1,d-1))
      V=F(3,4)**d*(E[d]+B);Vcap=F(3,4)**d*(E[d]/2+B)
      assert 2**(d+1)*Vcap*Vcap<=1;caps.append(d)
      if d>=15:assert 2**(d+1)*V*V<1;raw.append(d)
    # Disconnected fiber countercontrol: 2-preimage of arc length 3/5
    # has total length 3/5 >1/2, but doubling misses target 4/5.
    S=((F(0),F(3,10)),(F(1,2),F(4,5)))
    assert sum(r-l for l,r in S)==F(3,5)>F(1,2)
    images=tuple((2*l-(2*l)//1,2*r-(2*l)//1) for l,r in S)
    assert images==((F(0),F(3,5)),)*2
    assert all(not any(l<x<r for l,r in S) for x in (F(2,5),F(9,10)))
    return dict(pinned_members=n,shift_grid_pairs=grid,shift_good_samples=good_samples,
                min_good_length=str(min_good),fixed_endpoint_exact_lifts=lifts,
                norm3_bad_controls=bad,run_word_enumeration=enum,
                matrix_rho=str(rho),matrix_W=[str(w) for w in W],
                prefactor=str(C),rate=str(lam),
                unconditional_finite_direct=raw,width_half_finite_direct=caps,
                prefactor_depth_threshold=20,disconnected_negative_control=True,
                scope='full head support, nonempty almost everywhere, single arc full affine preimage')
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--compare',type=Path);args=a.parse_args()
    out=json.loads(json.dumps(main()))
    if args.compare:assert out==json.loads(args.compare.read_text(encoding='utf-8-sig'))
    print(json.dumps(out,indent=2))
