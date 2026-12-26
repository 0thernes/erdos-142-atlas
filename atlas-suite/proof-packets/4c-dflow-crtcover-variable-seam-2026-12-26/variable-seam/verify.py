from fractions import Fraction as F
from pathlib import Path
from decimal import Decimal,localcontext
import json,hashlib,math,numpy as np
p=Path(__file__).parent;cand=json.loads((p/'seam-candidate.json').read_text());src=p/cand['source_path']
sha=hashlib.sha256(src.read_bytes()).hexdigest(); assert sha=='9b773016f1684ee8f4f226c6607d028fab7c1b81c32e13a44572e9bf6a30d89c'
assert cand['source_hash']==sha
c=json.loads(src.read_text())
imin,imax,S=c['state_grid'];R=c['refinement'];N=(imax-imin)*R;assert N==c['all_state_cells'];L=F(imin,S);U=F(imax,S);dx=(U-L)/N;g=F(c['g']);tau=F(c['tau']);assert tau==F(1,2) and L<=0<=U
B=list(map(F,c['B']));W=cand['W'];ll=list(map(F,c['l']));assert len(B)==imax-imin+1 and len(W)==len(ll)==N and min(W)>0 and min(ll)>=0
checks=0
for i in range(imin,imax+1):
 for j in range(i,imax+1):
  k=-i-j
  if j<=k<=imax and k>=imin:
   assert B[i-imin]+B[j-imin]+B[k-imin]<=1+tau;checks+=1
D=math.lcm(*(v.denominator for v in ll));a=np.array([int(v*D) for v in ll],dtype=np.int64);assert D==cand['l_denominator']
target=-3*L/dx;assert target==N
# Pair sum minima computed independently by diagonal slices, not the discovery convolution.
mins=[]
for s in range(2*N-1):
 j0=max(0,s-(N-1));j1=min(N-1,s)
 mins.append(int(np.min(a[j0:j1+1]+a[s-j1:s-j0+1][::-1])))
H=[];K=cand['grid'];assert K==128 and len(cand['index'])==N
for i in range(N):
 slack=int(a[i])+min(mins[max(0,N-3-i):min(2*N-2,N-i)+1]);assert slack==cand['slack'][i]
 j=cand['index'][i];assert 0<=j<=K
 hm=max(F(0),tau-F(slack,D));h=hm+(tau-hm)*F(j,K)
 assert 0<h<=F(1,2) and h+F(slack,D)>=tau
 H.append(h)
def cap(i):
 k=min(i//R,len(B)-2); t=F(i-k*R,R)
 return (1-t)*B[k]+t*B[k+1]
P=[0]
for w in W:P.append(P[-1]+w)
def integral(lo,hi):
 if lo>=hi:return F(0)
 assert L<=lo<hi<=U
 def prim(x):
  t=(x-L)/dx;k=min(t.numerator//t.denominator,N-1)
  return dx*(P[k]+(t-k)*W[k])
 return prim(hi)-prim(lo)
rat=[]
for i,(l,h) in enumerate(zip(ll,H)):
 z0=L+i*dx;z1=z0+dx;b0=cap(i);b1=cap(i+1)
 low_lower=[L]+[g*z+2*l-2*tau/3 for z in (z0,z1)]
 low_upper=[U]+[g*z+2*w-2*tau/3 for z,b in [(z0,b0),(z1,b1)] for w in [l+h,b,l+(1+h)/2,F(1)]]
 high_lower=[L]+[-2*g*z-4*w+2+4*tau/3 for z,b in [(z0,b0),(z1,b1)] for w in [b,l+(1+h)/2,F(1)]]
 high_upper=[U]+[-2*g*z-4*(l+h)+2+4*tau/3 for z in (z0,z1)]
 rat.append((integral(max(low_lower),min(low_upper))/2+integral(max(high_lower),min(high_upper))/4)/W[i])
mr=min(rat);lam=F((mr*10**12).__floor__(),10**12);assert lam>F(c['min_ratio'])
with localcontext() as ctx:
 ctx.prec=50;v=Decimal(lam.numerator)/Decimal(lam.denominator);coef=(8*(1/v).ln()/Decimal(2).ln()).sqrt()
 out={'status':'PASS','source_sha256':sha,'lambda':str(lam),'lambda_decimal':str(v),'minimum_exact_ratio':str(mr),'all_state_cells':N,'distinct_seams':len(set(H)),'changed_actual_seam_cells':sum(h!=tau for h in H),'positive_weights':min(W)>0,'zero_sum_grid_triples':checks,'closed_cell_slack_checks':N,'pair_diagonals':len(mins),'C4c_upper_expression':f'sqrt(8 log2({lam.denominator}/{lam.numerator}))','C4c_upper_decimal':str(coef),'scope':'analytic all-N construction; weaker than source benchmark; no record'}
(p/'result.json').write_text(json.dumps(out,indent=2)+chr(10));print(json.dumps(out))
