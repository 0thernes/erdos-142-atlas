"""Generate an upper certificate in the reflection and dilation quotient. Exploratory only."""
import os
for key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[key]='1'
import numpy as np
import sys, math, itertools as it, time
from functools import lru_cache

@lru_cache(None)
def key(t):
    if len(t)<2: return t if not t else (0,)
    if any(x+z==2*y for x,y,z in it.combinations(t,3)): return None
    g=math.gcd(*(x-t[0] for x in t))
    u=tuple((x-t[0])//g for x in t)
    return min(u,tuple(u[-1]-x for x in u[::-1]))

def solve(n,cycles,step=1.):
    inds=[s for k in range(3) for s in it.combinations(range(n),k)]
    lookup={None:0,():1,(0,):2}
    m=len(inds)
    ids=np.array([lookup.setdefault(k,len(lookup)) for a in inds for b in inds
              for k in [key(tuple(sorted(set(a+b))))]])
    ref=np.array([inds.index(tuple(n-1-i for i in s[::-1])) for s in inds])
    l=np.flatnonzero(ref > np.arange(m))
    right=ref[l]
    f=np.flatnonzero(ref==np.arange(m))
    ix=np.r_[f,l]
    jx=ref[ix]
    norm=np.where(ix==jx,0.5,0.5**.5)
    def pospart(z):
        d=z[np.ix_(l,l)]-z[np.ix_(l,right)]
        a=(z[np.ix_(ix,ix)]+z[np.ix_(ix,jx)])*(2*norm[:,None]*norm[None,:])
        e,u=np.linalg.eigh(a)
        p=e>0
        b=u[:,p]*np.sqrt(e[p])
        e,u=np.linalg.eigh(d)
        p=e>0
        c=u[:,p]*np.sqrt(0.5*e[p])
        w=b.shape[1]
        h=np.zeros((m,w+c.shape[1]))
        h[ix,:w]=b*(norm[:,None]*np.where(ix==jx,2,1)[:,None])
        h[right,:w]=h[l,:w]
        h[l,w:]=c
        h[right,w:]=-c
        return h
    count=np.bincount(ids).astype(float)
    print(n,m,len(count),flush=True)
    z=np.zeros((m,m))
    best=999.
    start=time.time()
    for i in range(cycles+1):
        h=pospart(z)
        x=h@h.T
        y=2*x-z
        y[0,0]-=step
        r=np.bincount(ids,y.ravel())
        r[:2]=0
        r[2]+=1
        y-= (r/count)[ids].reshape(m,m)
        z+=1.55*(y-x)
        z=(z+z[ref,:][:,ref])*.5
        if i%100==0 or i==cycles:
            a=np.bincount(ids,x.ravel())
            a[2]+=1
            ub=a[1]+sum(abs(a[2:]))
            if ub<best:
                np.save('factor%d.npy'%n,h)
                best=ub
            if i%500==0 or i==cycles:
                print(i,round(time.time()-start,2),h.shape[1],x[0,0],ub,best,flush=True)
            if ub-x[0,0]<1e-9: break

if __name__=='__main__': solve(int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]))
