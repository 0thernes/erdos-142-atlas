# SPDX-License-Identifier: Apache-2.0
"""Grok seat lab G5: the full limit set of c(N)/N^alpha, alpha=log_3 2, where
c(N)=#{0<=n<N: base-3 digits of n in {0,1}} (Salem-Spencer/greedy 3-AP-free set).
Atlas rows C26/N1/FO12 say 'two subsequential limits (1 and 1.2915)'; Neon C14 says the
limsup is 2^alpha.  Claim checked here: the limit set is the whole interval [1, 2^alpha]
(max jump between consecutive N is 1/N^alpha -> 0, so every value between liminf and
limsup is a subsequential limit)."""
import math, json
a=math.log(2,3)
def scan(j):
    lo,hi,c=9,0,0; argmin=argmax=None; maxjump=0; prev=None
    n=0
    # c(N) for N in [3^j, 3^(j+1)]; count elements below N incrementally
    c=2**j  # c(3^j)
    for N in range(3**j,3**(j+1)+1):
        if N>3**j:
            m=N-1; ok=True
            while m:
                if m%3==2: ok=False;break
                m//=3
            if ok: c+=1
        r=c/N**a
        if prev is not None: maxjump=max(maxjump,abs(r-prev))
        prev=r
        if r<lo: lo,argmin=r,N
        if r>hi: hi,argmax=r,N
    return {"j":j,"min":lo,"argmin":argmin,"max":hi,"argmax":argmax,"max_step":maxjump}
res=[scan(j) for j in (8,10,12,13)]
res.append({"2^alpha":2**a,"2^(1-alpha)":2**(1-a)})
json.dump(res,open("g5_salem_spencer_limitset.json","w"),indent=1)
for r in res: print(r)
