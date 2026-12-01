# SPDX-License-Identifier: Apache-2.0
# numpy reference for the Eshkol QAOA run: direct diagonal phase e^{-i g C}, mixer e^{-i b X} per qubit
import numpy as np, sys
N=int(sys.argv[1]); g=float(sys.argv[2]); b=float(sys.argv[3])
aps=[(a,a+d,a+2*d) for d in range(1,N) for a in range(N-2*d)]
dim=2**N
bits=lambda x,q:(x>>(N-1-q))&1
C=np.array([sum(bits(x,q) for q in range(N))-2*sum(1 for t in aps if all(bits(x,q) for q in t)) for x in range(dim)],float)
psi=np.full(dim,1/np.sqrt(dim),complex)*np.exp(-1j*g*C)
rx=np.array([[np.cos(b),-1j*np.sin(b)],[-1j*np.sin(b),np.cos(b)]])
psi=psi.reshape([2]*N)
for q in range(N): psi=np.moveaxis(np.tensordot(rx,psi,axes=([1],[q])),0,q)
p=np.abs(psi.reshape(-1))**2
print(dict(N=N,r3=C.max(),nopt=int((C==C.max()).sum()),exp=float(p@C),popt=float(p[C==C.max()].sum())))
