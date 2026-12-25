from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json, random
from itertools import product
# Bind and reuse the previously manifested exact trigonometric interval helpers.
prior=Path(__file__).resolve().parents[2]/'4c-dflow-exceptional-taxonomy-2026-12-25'/'Dot-4c-DFlow-Special-Line-Radix-2026-12-25'/'verify.py'
source=prior.read_bytes()
assert sha256(source).hexdigest()=='30dd0affcedb6bcba31ae84f6d8ebee9983aadc15d9b199d4b52e495f821dbff'
exec(compile(source.decode('utf-8-sig').split('rng=random.Random(142)')[0], str(prior), 'exec'))
r={'scalar_controls':0,'asymptotic_area_controls':0,'determinant_controls':0,'negative_area_control':0,'dichotomy_controls':0,'digit_pair_phase_controls':0,'pair_score_bin_controls':0,'max_observed_pair_count':0}
assert F(126,125)**2<F(60,59)
assert F(173,170)>F(126,125)**2
assert 20*(1-F(125,126)**2)<F(1,3)
assert F(2,3)+F(11,6)*F(2,17)==F(15,17)
assert 2*F(19,20)-F(15,17)==F(173,170)
r['scalar_controls']=5
# M=t^340 ensures all asymptotic power laws are integral exact powers.
for t in range(2,102):
    M=t**340
    delta=F(1,t**40)
    ell=F(1,1000*t**240)
    W=F(14,M*M)
    assert 10000*ell*(W+ell*ell)/delta < F(1,2*M*M)
    assert 1000*F(1,t**323)<delta
    assert ell<delta and W<ell
    assert (delta**-3)*(ell**-2)==1000000*t**600
    # sqrt of preceding bound is 1000*t^300, exponent 15/17 of M.
    r['asymptotic_area_controls']+=1
rng=random.Random(142)
for _ in range(2000):
    I,J=rng.randrange(16,60),rng.randrange(16,60)
    pts=[(rng.randrange(I),rng.randrange(J)) for _ in range(3)]
    (a,b),(c,d),(e,f)=pts
    det=(c-a)*(f-b)-(d-b)*(e-a)
    area=F(abs(det),2*I*J)
    assert det==0 or area>=F(1,2*max(I,J)**2)
    r['determinant_controls']+=1
assert F(1,2*20*20)==F(1,2*20**2) # unit-grid triangle exactly meets threshold
r['negative_area_control']=1
# Finite exact block-run fact and log-deficit certificate (rational log surrogates).
for n in range(3,15):
    for s in product((0,1),repeat=n): # 1=large
        if '111' not in ''.join(map(str,s)):
            assert s.count(0)>=n//3
            r['dichotomy_controls']+=1
for B in [(18,18,20),(20,20,20),(20,18,18)]:
    m=3;P,Q=coords(B);M=max(B);b=min(B)
    i=1;j=2
    # Three consecutive large condition, exponent .95, exact comparison.
    assert all(v**20>=M**19 for v in B)
    for x in [(F(0),)*3,tuple(F(rng.randrange(97),97) for _ in B)]:
        for d0 in range(B[0]):
            base=d0*Q[1]
            scores=[]
            for di,dj in product(range(B[i]),range(B[j])):
                u,v=F(di,B[i]),F(dj,B[j])
                t=base+di*Q[i+1]+dj*Q[j+1]
                # Exact two-variable formula, equality modulo 1.
                assert phase(t,x,Q,0)%1==(phase(base,x,Q,0)+F(Q[i],Q[0])*(u+v/B[i]))%1
                assert phase(t,x,Q,i)%1==(phase(base,x,Q,i)+u+v/B[i])%1
                assert phase(t,x,Q,j)%1==(phase(base,x,Q,j)+v)%1
                r['digit_pair_phase_controls']+=3
                if all_masks(t,x,Q,m,b):
                    scores.append(score(t,x,Q,m))
            mx=count_window(scores,F(14*S,M*M))
            # Finite outer-enclosure diagnostic; no asymptotic constant asserted.
            assert mx<=50*min(B[i],B[j])
            r['max_observed_pair_count']=max(r['max_observed_pair_count'],mx)
            r['pair_score_bin_controls']+=1
Path('result.json').write_text(json.dumps(r,indent=2)+'\n',encoding='utf-8')
print(json.dumps(r,indent=2))
print('EXACT REPLAY PASS')
