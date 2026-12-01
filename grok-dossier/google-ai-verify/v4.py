# SPDX-License-Identifier: Apache-2.0
import numpy as np, time, sys
from scipy.optimize import milp, LinearConstraint, Bounds
def cap(p):
    rows=set()
    for a in range(p):
        for d in range(1,p):
            t=tuple(sorted({a,(a+d)%p,(a+2*d)%p}))
            if len(t)==3: rows.add(t)
    A=np.zeros((len(rows),p))
    for i,t in enumerate(rows):
        for x in t: A[i,x]=1
    # symmetry: fix 0 in set (translation invariance)
    lb=np.zeros(p); lb[0]=1
    r=milp(-np.ones(p),constraints=LinearConstraint(A,-np.inf,2),integrality=np.ones(p),bounds=Bounds(lb,np.ones(p)),options={'time_limit':1500})
    return -r.fun, r.status, r.message
for p in map(int,sys.argv[1:]):
    t=time.time(); print(p,cap(p),round(time.time()-t,1),flush=True)
