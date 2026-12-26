from fractions import Fraction as F
from math import lcm
from pathlib import Path
from bisect import bisect_right
import json,hashlib
source=Path('lower-cert.json').read_bytes()
assert hashlib.sha256(source).hexdigest()=='9b773016f1684ee8f4f226c6607d028fab7c1b81c32e13a44572e9bf6a30d89c'
c=json.loads(source); caps=list(map(F,json.loads(Path('correlated-cap.json').read_text())['cap_values']))
W=c['W'];ell=list(map(F,c['l']));N=len(W);assert N==4608 and all(type(x)==int and x>0 for x in W)
L=F(-1,2);U=F(1);dx=(U-L)/N;g=F(c['g']);tau=F(c['tau'])
E=3*dx/(2*(1-abs(g)));assert E==F(3,5120)
D=lcm(2,*(x.denominator for x in caps));assert D==19200000000
A=[int(x*D) for x in caps];P=[None]*(2*N-1)
# exact diagonal pair maxima, independent pure Python integers
for i,x in enumerate(A):
 for j in range(i,N):
    s=i+j;v=x+A[j];P[s]=v if P[s] is None else max(P[s],v)
margins=[]
for i,x in enumerate(A):
    margin=3*D//2-x-max(P[max(0,N-3-i):min(2*N-2,N-i)+1])
    assert margin>=0;margins.append(margin)
assert min(margins)==0
grid=[L+i*dx for i in range(N+1)]
def mass(a,b):
    if b<=a:return F(0)
    assert L<=a<b<=U
    j=bisect_right(grid,a)-1;k=bisect_right(grid,b)-1
    if j==k:return W[j]*(b-a)
    return W[j]*(grid[j+1]-a)+dx*sum(W[j+1:k])+(W[k]*(b-grid[k]) if k<N else 0)
rows=[];widths=[];rates=[]
for i in range(N):
    z=(grid[i]+grid[i+1])/2;l=ell[i];u=min(caps[i],l+F(3,4),1);h=l+F(1,2)
    f=lambda w:g*z+2*w-2*tau/3
    t=lambda w:-2*g*z-4*w+2+4*tau/3
    lo,hi=max(L,f(l)),min(U,f(min(u,h)))
    a,b=max(L,t(u)),min(U,t(h))
    rows.append((lo,hi,a,b))
    rates.append((mass(lo,hi)/2+mass(a,b)/4)/W[i])
    widths.append(max(0,hi-lo)/2+max(0,b-a)/4)
assert min(rates)==F(94767642434384381951,163289309619840000000)>F(580366483,10**9)
i,j,k=1537,2819,3581
lo,hi,a,b=rows[i]
low=(min(hi,grid[j+1])-max(lo,grid[j]))/2
high=(min(b,grid[k+1])-max(a,grid[k]))/4
assert low==F(1,6144) and high==F(95013,6400000000)
assert widths[j]==widths[k]==F(3,4)
S=(grid[j]+grid[j+1])+(grid[k]+grid[k+1])/2
assert S==F(3075,2048)>E
assert 2*widths[j]+widths[k]==F(9,4)>F(3,2)
print(json.dumps(dict(all_state_rows=N,exact_pair_diagonals=len(P),min_rate=str(min(rates)),lambda_cert='580366483/1000000000',
                      cap_min=str(min(margins)),low_edge=str(low),high_edge=str(high),outside_R=str(S),status='PASS')))
