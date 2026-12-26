from fractions import Fraction as F
from pathlib import Path
import json,hashlib
p=Path(__file__).parent;src=p.parent/'correlated-reachability'
pins={'reachable-local.json':'2a1e31a457190c400daab9ac607004ba7f252552dd2cc22261fb8dc3bb90f4f0','candidate-local.json':'1b44f5d238913058db02e6091207d1b4530d8ed27e02233dd9baa67b2f17f722','candidate.json':'71272aab004246824d9cf5ece7008fa93f7371bb32de77d9a93f5c1a3973923f'}
assert all(hashlib.sha256((src/n).read_bytes()).hexdigest()==h for n,h in pins.items())
r=json.loads((src/'reachable-local.json').read_text());c=json.loads((src/'candidate-local.json').read_text());o=json.loads((src/'candidate.json').read_text())
cert=json.loads(Path('result.json').read_text())
N=r['N'];L=F(-1,2);U=F(1);dx=(U-L)/N;z=[L+(i+F(1,2))*dx for i in range(N)]
grid=[L+i*dx for i in range(N+1)];g=F(-1,6);tau=F(1,2);ell=list(map(F,r['l']));W=c['W'];pre=list(map(F,o['b']));up=[min(a+F(3,4),1,b+F(1,100)) for a,b in zip(ell,pre)]
R=r['R']
def mass(a,b):
    return sum(w*max(F(0),min(y,b)-max(x,a)) for x,y,w in zip(grid,grid[1:],W)) if a<b else F(0)
# Recompute via raw mapped child ranges and integrate directly, not inverse segment construction.
def row(i,b):
    a=ell[i];h=a+F(1,2);b=min(b,up[i]);x=z[i]
    low=lambda w:g*x+2*w-2*tau/3
    high=lambda w:-2*g*x-4*w+2+4*tau/3
    return (mass(max(L,low(a)),min(U,low(min(b,h))))/2
          +mass(max(L,high(b)),min(U,high(h)))/4)
mx=[row(i,b)/W[i] for i,b in enumerate(up)];lam=min(mx);idx=mx.index(lam)
assert idx==6 and lam==F(cert['exact_optimum'])==F(211712309355044417,367614752850000000)
B=list(map(F,cert['exact_caps']));assert len(B)==N and B[idx]==up[idx]
assert all(b<=u and row(i,b)==lam*W[i] for i,(b,u) in enumerate(zip(B,up)))
# Each β must be minimal. For arbitrary cap smaller than β, monotonicity + a positive
# slope immediately to the left suffices. Compute small exact distance to preceding
# milestone (low and high inverse grid points, lower, seam, and upper).
for i,b in enumerate(B):
    a=ell[i];h=a+F(1,2);x=z[i]
    milestones=[a,h,up[i]]
    milestones += [(y-g*x+2*tau/3)/2 for y in grid]
    milestones += [(-2*g*x+2+4*tau/3-y)/4 for y in grid]
    prior=max(v for v in milestones if v<b)
    t=(prior+b)/2
    assert row(i,t)<row(i,b)
val,t=max((sum(B[i] for i in t),tuple(t)) for t in R)
assert t==tuple(cert['tightest_triple'])==(14,41,41)
assert F(3,2)-val==F(cert['tightest_triple_slack'])
assert F(575908087,10**9)<=lam<F(575908088,10**9)
print(json.dumps(dict(exact_rows=N,minimum_cap_checks=N,limiting_row=idx,exact_lambda=str(lam),
                      tightest_relation=t,slack=str(F(3,2)-val),status='PASS')))
