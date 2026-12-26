from fractions import Fraction as F
from pathlib import Path
from math import lcm
from bisect import bisect_left,bisect_right
import json,hashlib
raw=Path('lower-cert.json').read_bytes();cc=Path('correlated-cap.json').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='9b773016f1684ee8f4f226c6607d028fab7c1b81c32e13a44572e9bf6a30d89c'
assert hashlib.sha256(cc).hexdigest()=='112dca7a9fd800113cc009e2ce8e587f0c0dea70ae755c3e0dd8fb475025321c'
c=json.loads(raw);caps=list(map(F,json.loads(cc)['cap_values']));ell=list(map(F,c['l']))
N=len(caps);L=F(-1,2);U=F(1);dx=(U-L)/N;g=F(c['g']);tau=F(c['tau']);grid=[L+i*dx for i in range(N+1)]
def rs(i,l,b,L,U):
    z=(grid[i]+grid[i+1])/2;u=min(b,l+F(3,4),1);h=l+F(1,2)
    f=lambda w:g*z+2*w-2*tau/3
    t=lambda w:-2*g*z-4*w+2+4*tau/3
    return ((max(L,f(l)),min(U,f(min(u,h)))),(max(L,t(u)),min(U,t(h))))
# Independent interval overlap sweep for entire image (bisect grid cuts).
def image(indices):
    out=set()
    for i in indices:
        for lo,hi in rs(i,ell[i],caps[i],L,U):
            if lo>=hi:continue
            j=bisect_right(grid,lo)-1;k=bisect_left(grid,hi)
            assert j>=0 and k<=N
            out.update(range(j,k))
    return out
core=image(range(N));a=min(core);b=max(core);n=len(core)
assert core==set(range(325,3958)) and image(core)==core and n==3633
Jlo=grid[a];Jhi=grid[b+1];G=grid[a:b+2]
source=json.loads(Path('result.json').read_text())
old=caps[a:b+1];new=list(map(F,json.loads(Path('core-caps.json').read_text())))
T=N-3*a
def capcheck(A):
    D=lcm(2,*(x.denominator for x in A));v=[int(x*D)for x in A]
    mx=[None]*(2*n-1)
    for i,x in enumerate(v):
      for j in range(i,n):
        s=i+j;val=x+v[j];mx[s]=val if mx[s] is None else max(mx[s],val)
    slack=[]
    for i,x in enumerate(v):
        z=mx[max(0,T-3-i):min(2*n-2,T-i)+1]
        m=F(3*D//2-x-max(z),D) if z else None
        assert m is None or m>=0;slack.append(m)
    return slack
old_s=capcheck(old);new_s=capcheck(new)
actual=[min(x,l+F(3,4),1) for x,l in zip(old,ell[a:b+1])]
assert all(y==min(x+(sl if sl is not None else 10)/3,l+F(3,4),1) and y>=v for x,y,sl,l,v in zip(old,new,old_s,ell[a:b+1],actual))
assert sum(y>x for x,y in zip(actual,new))==690 and max(y-x for x,y in zip(actual,new))==F(1190551,28800000000)
def bracket(cap,l,W):
    assert len(W)==len(l)==n and min(W)>0
    def mass(x,y):
        if x>=y:return F(0)
        i=bisect_right(G,x)-1;j=bisect_right(G,y)-1
        if i==j:return W[i]*(y-x)
        return W[i]*(G[i+1]-x)+dx*sum(W[i+1:j])+(W[j]*(y-G[j]) if j<n else 0)
    r=[]
    for i,(low,b,w)in enumerate(zip(l,cap,W)):
        A,B=rs(a+i,low,b,Jlo,Jhi);r.append((mass(*A)/2+mass(*B)/4)/w)
    return min(r),max(r)
op=json.loads(Path('lower-optimized.json').read_text())
cases=[('baseline',old,ell[a:b+1],json.loads(Path('eigen-candidate.json').read_text())['W']),
       ('expanded_caps',new,ell[a:b+1],json.loads(Path('eigen-expanded.json').read_text())['W']),
       ('optimized_l',new,list(map(F,op['l'])),op['W'])]
out=[]
for name,cap,l,W in cases:
    lo,hi=bracket(cap,l,W); rec=source[name]
    assert (lo,hi)==(F(rec['min_ratio']),F(rec['max_ratio'])) and hi<F(4535301,7812500)
    out.append([name,str(lo),str(hi)])
print(json.dumps(dict(core=n,core_range=[a,b],new_increased_caps=sum(y>x for x,y in zip(actual,new)),
                      max_increase=str(max(y-x for x,y in zip(actual,new))),cap_states_checked=2*n,ratios=out,status='PASS')))
