import json, math
from fractions import Fraction
from pathlib import Path
p=65537;m=p//4
assert all(p%d for d in range(2,math.isqrt(p)+1))
c=json.loads(Path("search.json").read_text(encoding="utf-8-sig"))
w=[max(0,m-min(r,p-r)) for r in (pow(x,2,p) for x in range(p))]
v=[2*a-m for a in w]
s=sum(a*b for a,b in zip(w,v))
assert (sum(w),sum(a*a for a in w),s)==(c["weight_sum"],c["weight_square_sum"],c["score_numerator"])
assert Fraction(s,2*m*m*p)>Fraction(1,32)
L=c["max_length"]
assert sum(v[c["a"]+i*c["q"]] for i in range(L))==c["witness_signed_sum"]>0
# Independent upper certificate: for every AP of length >= L+1, the prefix
# starting index is <= end-(L+1). Compare to minimum of all eligible prefixes.
# If any positive segment exists, certificate fails.
qs=(p-1)//L
checked=0
for q in range(1,qs+1):
    for a in range(q):
        prefix=[0]
        for z in range(a,p,q):prefix.append(prefix[-1]+v[z])
        lo=0
        for end in range(L+1,len(prefix)):
            lo=min(lo,prefix[end-L-1])
            assert prefix[end]<=lo,(q,a,end,prefix[end],lo)
            checked+=1
assert qs==c["q_scanned"]
# Falsification control: the alleged smaller maximum L-1 is false by witness.
assert c["witness_signed_sum"]>0 and c["max_length"]>L-1
# A high-density quadratic cell, not an AP, retains many more points.
hist=[0]*(m+1)
for a in w:hist[a]+=1
count=mass=0; best=None
for j in range(m,0,-1):
    count+=hist[j];mass+=hist[j]*j
    score=2*mass-m*count
    if best is None or score>best[0]:best=(score,j,count,mass)
score,j,count,mass=best
assert m*score>=s and score>0
out=dict(prime_trial_divisions=math.isqrt(p)-1,upper_endpoint_checks=checked,
    max_length=L, witness=dict(a=c["a"],q=c["q"],length=L,signed_sum=c["witness_signed_sum"]),
    full_mean=str(Fraction(sum(w),m*p)),score=str(Fraction(s,2*m*m*p)),
    cell=dict(threshold=j,count=count,weight_sum=mass,mean=str(Fraction(mass,m*count)),
              signed_score=score,retained_fraction=str(Fraction(count,p)),
              layers_checked=m),
    negative_control="claimed maximum L-1 rejected by length-L exact witness")
Path("independent.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
print(json.dumps(out,indent=2))
