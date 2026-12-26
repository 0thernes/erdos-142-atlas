import numpy as np,json
from fractions import Fraction as F
from pathlib import Path
source=json.loads(Path('result.json').read_text())
out=[]
for cert in source['certificates']:
    lam=F(cert['lambda_']);M=cert['potential_grid'];Q=cert['width_grid'];n=cert['iterations']
    a=np.arange(1,3*Q//4+1,dtype=np.int64)[:,None]
    b=np.minimum(3*Q//4,3*Q//2-2*(a-1))
    x=np.arange(M+1,dtype=np.int64)[None,:]
    y=np.full(M+1,M,dtype=np.int64); trace=[]
    # Explicit Euclidean division with nonzero remainder instead of bias+floor.
    def step(w,v):
        val=lam.denominator*(np.minimum(w,Q//2)*v+np.maximum(0,w-Q//2)*M)
        assert val.min()>=0 and int(val.max())<=lam.denominator*Q*M<2**63
        q,r=np.divmod(val,lam.numerator*Q)
        return np.minimum(M,q+(r!=0))
    U=step(a,x)
    for _ in range(n):
        V=step(b,y[None,:]); z=np.zeros(M+1,dtype=np.int64)
        np.maximum.at(z,U.ravel(),V.ravel())
        y=np.minimum(y,np.maximum.accumulate(z[::-1])[::-1])
        assert np.all(y[:-1]>=y[1:])
        trace.append(int(np.max(2*x.ravel()+y)))
    assert y.tolist()==cert['final_frontier'] and trace==cert['trace']
    bound=F(trace[-1],M);assert bound<4*lam and bound==F(cert['upper_pair_score'])
    out.append(dict(lambda_=str(lam),bound=str(bound),rectangle_checks=int(U.size)*n))
assert F(3,8)>F(271,500)**2 and F(3,2)<F(9,4)
print(json.dumps(dict(certificates=out,status='PASS')))
