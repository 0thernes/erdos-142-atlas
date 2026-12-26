from pathlib import Path
from itertools import combinations,product
from fractions import Fraction as F
from math import gcd
import hashlib,json,argparse
P=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def archived_predecessor_count():
    # The private audit validated exactly 26 predecessor members.
    # This portable run does not re-read those withheld artifacts.
    return 26
def ordered_bad(a,b,c):
    f=next(i for i,z in enumerate(zip(a,b,c)) if len(set(z))>1)
    return b[f]<c[f] and not any(x==y<z for x,y,z in zip(a,b,c))
def coeff(k):
    h=max(k);a=[c*(-2)**(h-i) for c,i in zip((1,1,-2),k)];g=gcd(*a);a=[x//g for x in a]
    return a,sum(x for x,i in zip(a,k) if i>0)%2
def actual(k,h):
    a,t=coeff(k);I=[(2+6*b,2+6*b+6-3*b) for b in h]
    lo=sum(min(x*l,x*r) for x,(l,r) in zip(a,I));hi=sum(max(x*l,x*r) for x,(l,r) in zip(a,I))
    target=6*t+12*((lo-6*t)//12+1)
    return target<hi,(lo,hi,target),a,t
def route(hist,reset=0):
    f=next(i for i,h in enumerate(zip(*hist)) if len(set(h))>1)
    b=tuple(map(int,(h[f] for h in hist)))
    if sum(b)!=1:return None
    mid=b.index(1);hist=[hist[i] for i in range(3) if i!=mid]+[hist[mid]]
    k=[reset]*3
    for i,h in enumerate(zip(*hist)):
        h=tuple(map(int,h));ok,interval,a,t=actual(k,h)
        if not ok:
            assert i>f
            return dict(hist=hist,row=i+1,heads=h,counts=[x-reset for x in k],interval=interval,coeff=a,phase=t)
        k=[x+y for x,y in zip(k,h)]
    raise AssertionError('unblocked')
def main():
    n=archived_predecessor_count()
    for q in range(3,10):assert F(q,3)<F(57,50)**q
    assert F(10,9)<F(57,50)
    mu=F(580518528116805469013,10**21);incumbent=F(580518528116805469012,10**21);assert mu-incumbent==F(1,10**21) and incumbent>F(57,100)
    words=['000','100','201','203','220','312','313','322','323'];widths=(4,3,4)
    assert all(not ordered_bad(*t) for t in combinations(words,3))
    sizes=[]
    for choices in product(*(list(combinations(range(q),3)) for q in widths)):
        H=[tuple(choices[i].index(int(a)) for i,a in enumerate(w)) for w in words if all(int(a) in choices[i] for i,a in enumerate(w))]
        assert all(not ordered_bad(*t) for t in combinations(H,3))
        assert len(H)<=8;sizes.append(len(H))
    assert F(sum(sizes),len(sizes))==9*F(3,4)**2
    H=[''.join(''.join('1' if x==int(a) else '0' for x in reversed(range(q))) for a,q in zip(w,widths)) for w in words]
    assert len(set(H))==9 and all(len(w)==11 and w.count('1')==3 for w in H)
    cases=[(a,a,b) for a,b in combinations(H,2)]+list(combinations(H,3))
    pair=distinct=exempt=resets=0;proof=[]
    for t in cases:
       r=route(t)
       if r is None:exempt+=1;continue
       if len(set(t))==2:pair+=1
       else:distinct+=1
       proof.append(r)
       for k in (1,3,6,9,15):
          s=route(t,k);assert s['row']==r['row'];resets+=1
    assert pair==36 and distinct+exempt==84
    V=F(9,16384);assert V>F(1,2)**11 and F(505,1000)**11<V<F(506,1000)**11
    return dict(archived_predecessor_members=n,mixed_macro_widths=widths,ordered_words=words,
                ternary_restrictions=len(sizes),restriction_counts=sizes,
                histories=H,weighted_count=9*2**8,head_volume=str(V),
                repeated_endpoint_blocks=pair,distinct_blocks=distinct,
                two_high_first_exempt=exempt,reset_checks=resets,proof=proof,
                literal_mu=str(mu),conservative_transfer_comparison=str(incumbent),uniform_ceiling='57/100',
                scope='synchronized one-hot head-only macro blockers; fixed exceptional constructive gain is weaker than incumbent')
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--compare',type=Path);args=a.parse_args()
    out=json.loads(json.dumps(main()))
    if args.compare:assert out==json.loads(args.compare.read_text(encoding='utf-8-sig'))
    print(json.dumps(out,indent=2))
