from fractions import Fraction as F
from math import comb,gcd
from itertools import product,combinations
from pathlib import Path
import json,hashlib,argparse
P=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def archived_source_receipt_counts():
    # Historical private replay validated 22 predecessor members and 14
    # immutable primary source copies. This portable arithmetic run does
    # not re-read the external source files or validate their proof.
    return 22,14
def radical_lt(q,T):
    if q<3:return F(q)<T
    d=T*T-(3*q-4)
    return d>0 and d*d>8*(q-2)*(q-1)
def count_comparator(r,end,allow_onehot):
    out={}
    for L in range(1,end+1):
      methods={}
      for k in range(L+1):
        q=comb(L,k);T=r**L*2**(L+k)
        if F(q)<T:m='trivial'
        elif radical_lt(q,T):m='interpolation'
        elif allow_onehot and k==1 and q>=3 and F(2*q,3)<T:m='ternary restriction'
        else:raise AssertionError(('not excluded',L,k,q))
        methods[m]=methods.get(m,0)+1
      out[str(L)]=methods
    return out
def main():
    pinned,srcs=archived_source_receipt_counts();r=F(580518528116805469012,10**21)
    # Source-reported BHL theorem comparator, using exact q.
    possible=[];maxsq=(None,None)
    for L in range(1,48):
      for k in range(L+1):
        q=comb(L,k);B=min(F(q*q),F(36*q),F(4*q*q,9) if q>=3 else F(q*q))/2**(2*(L+k))
        if B>r**(2*L):possible.append((L,k))
    assert max(L for L,k in possible)==25
    assert 36*F(5,16)**48<r**96 and F(5,16)<r*r
    assert 36*F(5,8)**8<1
    for L in range(1,8):
      assert all(F(comb(L,k),2**(L+k))**2<F(1,2)**L for k in range(L+1))
    # Published NS entropy bound for every L>=6.
    assert 3**3<2**5 and F(1,8)<F(3,8)**2
    assert F(14641,131072)<F(1,8)
    assert 2*3**9*r**20<1 and 3**91>2**144
    # New interpolation theorem rate comparisons.
    assert 2<F(3,2)**2 # sqrt2 <3/2, hence 1+sqrt2<5/2
    assert F(25,4)*F(5,16)**25<r**50
    uniform=count_comparator(r,24,True)
    target=F(59,100);assert F(25,4)*F(5,16)**17<target**34
    mixed=count_comparator(target,16,False)
    # Local interpolation tensor exact values and decomposition.
    tensor_cases=0
    for q in range(3,9):
      V=[F(i*i+i+1,i+1) for i in range(q)]
      assert len(set(V))==q
      for x,y,z in product(V,repeat=3):
        p=F(0) if x==y else (z-y)/(x-y)
        T=F(x==z)+(int(x==y)-1)*p
        assert (T!=0)==(len({x,y,z}) in (1,3))
        if x==y==z:assert T==1
        tensor_cases+=1
    # Exact balance/product counting for rational optimizing t examples.
    # For q=3,10,51, sqrt(2/((q-1)(q-2))) is rational.
    weight_controls=[]
    for Q,T in [([3,10],[F(1),F(1,6)]),([3,10,51],[F(1),F(1,6),F(1,35)]),
                ([10,10,3],[F(1,6),F(1,6),F(1)])]:
      from math import prod
      n=len(Q);A=prod(1+t*(q-1) for q,t in zip(Q,T));B=prod(2+t*(q-2) for q,t in zip(Q,T))
      R=prod(1/t for t in T);cut2=R*B/A
      # e^Bcut=sqrt(cut2), e^(W-Bcut)=R/sqrt(cut2)
      Y=Z=0;cover=0
      for mask in range(1<<n):
        S=[i for i in range(n) if mask>>i&1];w=prod(1/T[i] for i in S)
        lowy=w*w<=cut2;lowz=w*w<=R*R/cut2
        if lowy:Y+=prod(Q[i]-1 for i in S)
        if lowz:Z+=prod((Q[i]-2) if i in S else 2 for i in range(n))
        wcomp=R/w;assert lowy or wcomp*wcomp<R*R/cut2
        cover+=1
      assert Y*Y<=A*B*R and Z*Z<=A*B*R
      weight_controls.append(dict(q=Q,t=[str(x) for x in T],y_count=Y,z_count=Z,balanced_squared=str(A*B*R),subset_cover_cases=cover))
    # Exact equal-count repeated endpoint macro physical blockers.
    def coeff(k):
      h=max(k);a=[c*(-2)**(h-i) for c,i in zip((1,1,-2),k)];g=gcd(*a);a=[x//g for x in a]
      return a,sum(x for x,i in zip(a,k) if i>0)%2
    def feasible(k,h):
      a,t=coeff(k);I=[(2+6*b,2+6*b+6-3*b) for b in h]
      lo=sum(min(x*l,x*r) for x,(l,r) in zip(a,I));hi=sum(max(x*l,x*r) for x,(l,r) in zip(a,I))
      return 6*t+12*((lo-6*t)//12+1)<hi
    pairs=rows=0
    for L in range(1,9):
      for k in range(L+1):
        H=[x for x in product((0,1),repeat=L) if sum(x)==k]
        for a,b in combinations(H,2):
          delta=0;first=False;blocked=False;cnt=[0,0,0]
          for x,y in zip(a,b):
            if x!=y and not first:assert x==0 and y==1;first=True
            if first and delta==1 and x==1 and y==0:
              assert not feasible(cnt,(x,x,y));blocked=True
            cnt=[cnt[0]+x,cnt[1]+x,cnt[2]+y];delta+=y-x;rows+=1
          assert blocked and delta==0;pairs+=1
    # Sunflower orientation controls, including repeated admissible triples.
    sun=0;repeated=0
    for q in (3,4,5):
      H=list(product(range(q),repeat=2))
      for a,b,c in combinations(H,3):
        if all(len(set(z)) in (1,3) for z in zip(a,b,c)):
          f=next(j for j,z in enumerate(zip(a,b,c)) if len(set(z))>1)
          assert a[f]<b[f]<c[f]
          assert not any(x==y<z for x,y,z in zip(a,b,c));sun+=1
      for a,b in combinations(H,2):
        assert any(len(set(z))==2 for z in zip(a,a,b));repeated+=1
    return dict(archived_predecessor_members=pinned,archived_primary_source_copies=srcs,
                ns_no_sub2_exact=True,bhl_above_incumbent_possible_pairs=possible,
                bhl_max_possible_L=25,bhl_large_L_threshold=48,
                uniform_incumbent_finite_table=uniform,uniform_large_L_threshold=25,
                mixed_59_finite_table=mixed,mixed_large_L_threshold=17,
                interpolation_tensor_cases=tensor_cases,weighted_basis_controls=weight_controls,
                equal_count_pairs=pairs,physical_rows_checked=rows,
                ordered_sunflower_controls=sun,repeated_tuple_controls=repeated,
                scope='sufficient ordered outer code over equal-count inner macros; uniform incumbent excluded; mixed <.59; no unrestricted claim')
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--compare',type=Path);args=a.parse_args()
    out=json.loads(json.dumps(main()))
    if args.compare:assert out==json.loads(args.compare.read_text(encoding='utf-8-sig'))
    print(json.dumps(out,indent=2))
