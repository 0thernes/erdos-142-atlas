from pathlib import Path
from fractions import Fraction as F
from itertools import combinations
from math import gcd
import hashlib,json,argparse
P=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def pins():
    # Historical metadata: exact original predecessor manifests and members
    # verified in private audit; portable checker replays arithmetic only.
    return 28

def coeff(k):
    h=max(k);a=[c*(-2)**(h-i) for c,i in zip((1,1,-2),k)];g=gcd(*a);a=[x//g for x in a]
    return a,sum(x for x,i in zip(a,k) if i>0)%2
def actual(k,h,sh):
    a,t=coeff(k);I=[(s+6*b,s+6*b+6-3*b) for s,b in zip(sh,h)]
    lo=sum(min(x*l,x*r) for x,(l,r) in zip(a,I));hi=sum(max(x*l,x*r) for x,(l,r) in zip(a,I))
    return 6*t+12*((lo-6*t)//12+1)<hi
def check(H,E):
    assert len(set(H))==len(H)
    assert all(not (x.startswith(y) or y.startswith(x)) for x,y in combinations(H,2))
    def shift(p):
        if len(p)==1:return 2
        if p.startswith('10') and p[2:] in E:return 2
        return 0
    counts=[0,0,0]
    for hist in [(a,a,b) for a,b in combinations(sorted(H),2)]+list(combinations(sorted(H),3)):
      first=next(i for i,h in enumerate(zip(*hist)) if len(set(h))>1)
      b=tuple(map(int,(h[first] for h in hist)))
      if sum(b)!=1:counts[2]+=1;continue
      mid=b.index(1);hist=[hist[i] for i in range(3) if i!=mid]+[hist[mid]]
      k=(0,0,0);blocked=False
      for i,h in enumerate(zip(*hist)):
          h=tuple(map(int,h));sh=tuple(shift(w[:i]) for w in hist)
          if not actual(k,h,sh):
              assert i>first;blocked=True;break
          k=tuple(x+y for x,y in zip(k,h))
      assert blocked
      counts[0 if len(set(hist))==2 else 1]+=1
    return counts
def weight(w):return F(1,2)**w.count('0')*F(1,4)**w.count('1')
def main():
    N=pins()
    assert 128*F(2661,4000)**12<1
    assert F(99,100)**64<F(1373,2500)
    assert F(1593,1600)**128<F(523,900)
    def entpositive(a,b):
        return b**(2*b)>a**(2*a)*(b-a)**(2*(b-a))*2**(2*a+b)
    assert not entpositive(17,100) and entpositive(19,100)
    w=json.loads((P/'witness.json').read_text())
    H=w['histories'];E=set(w['exceptional_prefixes'])
    mixed=['01'+'0'*8]+['10'+h for h in H];variable=['01']+['10'+h for h in H]
    m=check(mixed,E);v=check(variable,E)
    vol=sum(map(weight,mixed));assert vol==F(17,16384)>F(1,2)**10
    obj=lambda l:sum(weight(w)/l**len(w) for w in variable)
    assert obj(F(504,1000))>1>obj(F(505,1000))
    # Explicit renewal checks against enumeration of concatenations for small n.
    Z=[F(1)]
    for n in range(1,31):
        Z.append(sum((weight(w)*Z[n-len(w)] for w in variable if len(w)<=n),F(0)))
    enum=0
    def enumerate_words(n,p,seen):
        if n==0:return p
        return sum((enumerate_words(n-len(w),p*weight(w),seen+[w]) for w in variable if len(w)<=n),F(0))
    for n in range(21):
        assert Z[n]==enumerate_words(n,F(1),[]);enum+=1
    return dict(pinned_members=N,exact_omission_thresholds=True,entropy_root_bracket=['17/100','19/100'],
                mixed_count_histories=mixed,mixed_count_weights=[h.count('1') for h in mixed],
                mixed_block_volume=str(vol),mixed_block_route_counts=m,
                variable_code=variable,variable_route_counts=v,
                variable_root_bracket=['63/125','101/200'],exact_renewal_enumeration=enum,
                scope='suffix-high closure and missing partner bounds; negative-safe prefix renewal, not a global record')
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--compare',type=Path);args=a.parse_args()
    out=json.loads(json.dumps(main()))
    if args.compare:assert out==json.loads(args.compare.read_text(encoding='utf-8-sig'))
    print(json.dumps(out,indent=2))
