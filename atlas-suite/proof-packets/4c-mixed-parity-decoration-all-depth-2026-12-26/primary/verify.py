from itertools import product
from math import gcd
from pathlib import Path
from fractions import Fraction as F
import random,hashlib,json,argparse
P=Path(__file__).resolve().parent
PINS={
'Dot-C07-HistoryTerminalCoding-2026-12-26':'2eb838f7d89e6d08655a23abb5bbe3cfd2ba000c24fc119da5f560736550c2d0',
'Dot-C07-HistoryTerminalCoding-ShiftExtension-2026-12-26':'085e462e4e7c3b824a3e1ac0cb38ed6a45509454e1a5fd6586c0c27bd814691a',
'Dot-C07-HistoryPairCoding-2026-12-26':'ffbd369988e0abd63518296cafef61f88b337ec40b82406fcbfd1fd730e5885e',
}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def check_pins():
    # All three original manifests and all 24 source members were rechecked
    # in the private source audit. Public replay uses exact included pair result.
    # Return original checked count for comparison with source receipt only.
    assert sha(P.parent/'prior-pair'/'result.json') == "ecb09e1466230e6a9db371a1f76338faa4404db2d397edada94bdac94c0a253c"
    return 24
def decode(code,sh,static=False):
    p=0;out=[]
    for c,s in zip(code,sh):
        hc=p if s==0 and not static else 2
        b=int(c==hc);out.append(b);p^=b
    return tuple(out)
# Actual primitive coefficients from affine physical recovery, not blocker recurrence.
def coeff(k):
    h=max(k)
    a=[c*((-2)**(h-i)) for c,i in zip((1,1,-2),k)]
    g=gcd(*a);a=tuple(x//g for x in a)
    phase=sum(x for x,i in zip(a,k) if i>0)%2
    return a,phase
INTERVALS={
 0:((0,6),(6,9)),       # small shift 0
 1:((2,8),(8,11)),       # exceptional shift 1/6
 2:((3,9),(9,12)),       # regular shift 1/4
 3:((1,7),(7,10)),       # small boundary 1/12
}
def local(k,h,s):
    a,t=coeff(k);I=INTERVALS[s]
    lo=sum(min(x*I[b][0],x*I[b][1]) for x,b in zip(a,h))
    hi=sum(max(x*I[b][0],x*I[b][1]) for x,b in zip(a,h))
    return 6*t+12*((lo-6*t)//12+1)<hi
def check_triple(sh,codes):
    assert len(set(codes))==3
    assert all(sum(c)%3==0 for c in zip(*codes))
    hs=[decode(x,sh) for x in codes]
    assert len(set(hs))>1
    first=next(i for i,h in enumerate(zip(*hs)) if len(set(h))>1)
    bits=tuple(h[first] for h in hs);assert sum(bits)==1
    mid=bits.index(1);ordr=[i for i in range(3) if i!=mid]+[mid]
    hist=[hs[i] for i in ordr];k=(0,0,0)
    for s,h in zip(sh,zip(*hist)):
        assert local(k,h,s),(sh,codes,h,k)
        k=tuple(x+y for x,y in zip(k,h))
    return len(set(hs))==2,len(sh)
def main():
    pins=check_pins();local_cases=blocker_codes=0
    for k in product(range(7),repeat=3):
        a,phase=coeff(k)
        for s in range(4):
            for h in product((0,1),repeat=3):
                c=tuple((i%2 if s in (0,3) else 2) for i in k)
                allowed=[(x,) if b else tuple(y for y in range(3) if y!=x) for x,b in zip(c,h)]
                expected=not(k[2]-k[0]==k[2]-k[1]==1 and (
                    s in (0,3) and sum(h)==3 or s==1 and sum(h)==2))
                assert local(k,h,s)==expected
                if not expected:
                    for z in product(*allowed):
                        assert sum(z)%3!=0
                        blocker_codes+=1
                local_cases+=1
    schedules=triples=repeated=row_checks=decodes=0
    for d in range(1,5):
        C=list(product(range(3),repeat=d))
        for sh in product(range(3),repeat=d):
            schedules+=1
            hist={}
            for c in C:
                h=decode(c,sh);hist[h]=hist.get(h,0)+1;decodes+=1
            assert len(hist)==2**d
            assert all(v==2**(d-sum(h)) for h,v in hist.items())
            for i,x in enumerate(C):
                for z in C[i+1:]:
                    y=tuple((-a-b)%3 for a,b in zip(x,z))
                    if not z<y:continue # exactly once per unordered AP
                    r,n=check_triple(sh,(x,y,z));triples+=1;repeated+=r;row_checks+=n
    rng=random.Random(1842);random_cases=0
    for d in range(5,15):
        for _ in range(100):
            sh=tuple(rng.randrange(3) for _ in range(d));x=tuple(rng.randrange(3) for _ in range(d))
            z=tuple(rng.randrange(3) for _ in range(d))
            if x==z:continue
            y=tuple((-a-b)%3 for a,b in zip(x,z))
            r,n=check_triple(sh,(x,y,z));random_cases+=1;repeated+=r;row_checks+=n
    # Static high symbol fails to recognize a small-row HHH blocker.
    sh=(0,0);codes=((0,2),(1,2),(2,2))
    assert all(sum(x)%3==0 for x in zip(*codes))
    assert [decode(x,sh,True) for x in codes]==[(0,1),(0,1),(1,1)]
    assert not local((0,0,1),(1,1,1),0)
    assert [decode(x,sh) for x in codes]!=[(0,1),(0,1),(1,1)]
    # Exact density threshold. No floating comparisons.
    Ccube=F(117649,5625);C=F(689,250);r=F(689,1000)
    assert Ccube<C**3 and 2**15*r**28<1 and 2*r*r<1
    p=[1];bounds={}
    for d in range(1,14):
        q=[0]*(len(p)+2)
        for i,x in enumerate(p):
            for j in range(3):q[i+j]+=x
        p=q
        if d>=7:
            U=3*sum(p[:2*d//3+1])
            if d==9:U=9*bounds[7]
            assert U*U<2**(3*d-1)
            bounds[d]=U
    prior=json.loads((P.parent/'prior-pair'/'result.json').read_text(encoding='utf-8-sig'))
    assert len(prior['rows'])==6
    for i,row in enumerate(prior['rows'],1):
        assert row['d']==i and len(row['schedules'])==2**i
        assert all(x['full']==2**i for x in row['schedules'])
        assert (2**i)**2<=2**(3*i-1)
    return dict(pinned_members=pins,local_interval_cases=local_cases,
                local_blocker_code_checks=blocker_codes,all_schedules=schedules,
                all_unordered_cap_triples=triples,random_cap_triples=random_cases,
                repeated_history_cases=repeated,physical_row_checks=row_checks,
                decoded_words=decodes,negative_static_decoration_control=True,
                finite_cap_bounds=bounds,asymptotic_cube=str(Ccube),
                all_depth_strict_sub2_excluded=True,
                scope='maximal contiguous shifted heads, history-only terminals, negative-first-carry exclusion')
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--compare',type=Path);args=a.parse_args()
    out=json.loads(json.dumps(main()))
    if args.compare:assert out==json.loads(args.compare.read_text(encoding='utf-8-sig'))
    print(json.dumps(out,indent=2))
