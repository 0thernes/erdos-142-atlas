from fractions import Fraction as F
from pathlib import Path
from decimal import Decimal,localcontext
import json
p=Path(__file__).parent;c=json.loads((p/'lower-cert.json').read_text())
imin,imax,S=c['state_grid'];R=c['refinement'];N=(imax-imin)*R;assert N==c['all_state_cells'];L=F(imin,S);U=F(imax,S);dx=(U-L)/N;g=F(c['g']);tau=F(c['tau']);assert 0<tau<=F(1,2) and L<=0<=U
B=list(map(F,c['B']));W=c['W'];ll=list(map(F,c['l']));assert len(B)==imax-imin+1 and len(W)==len(ll)==N and min(W)>0 and min(ll)>=0
checks=0
for i in range(imin,imax+1):
 for j in range(i,imax+1):
  k=-i-j
  if j<=k<=imax and k>=imin:
   assert B[i-imin]+B[j-imin]+B[k-imin]<=1+tau;checks+=1
assert checks==c['exact_zero_sum_triples']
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
lam=F(c['lambda']);rat=[]
for i,l in enumerate(ll):
 # Direct independent expansion into affine bounds. Current z-cell closed endpoints.
 z0=L+i*dx;z1=z0+dx;b0=cap(i);b1=cap(i+1)
 low_lower=[L]+[g*z+2*l-2*tau/3 for z in (z0,z1)]
 low_upper=[U]+[g*z+2*w-2*tau/3 for z,b in [(z0,b0),(z1,b1)] for w in [l+tau,b,l+(1+tau)/2,F(1)]]
 high_lower=[L]+[-2*g*z-4*w+2+4*tau/3 for z,b in [(z0,b0),(z1,b1)] for w in [b,l+(1+tau)/2,F(1)]]
 high_upper=[U]+[-2*g*z-4*(l+tau)+2+4*tau/3 for z in (z0,z1)]
 r=(integral(max(low_lower),min(low_upper))/2+integral(max(high_lower),min(high_upper))/4)/W[i]
 assert r>=lam;rat.append(r)
assert min(rat)==F(c['min_ratio'])
with localcontext() as ctx:
 ctx.prec=50;v=Decimal(lam.numerator)/Decimal(lam.denominator);coef=(8*(1/v).ln()/Decimal(2).ln()).sqrt()
 out={'status':'PASS','lambda':str(lam),'lambda_decimal':str(v),'minimum_exact_ratio':str(min(rat)),'all_state_cells':N,'positive_weights':min(W)>0,'zero_sum_triples':checks,'C4c_upper_expression':f'sqrt(8 log2({lam.denominator}/{lam.numerator}))','C4c_upper_decimal':str(coef),'scope':'analytic all-N construction; weaker than source benchmark'}
(p/'result.json').write_text(json.dumps(out,indent=2)+chr(10));print(json.dumps(out))
