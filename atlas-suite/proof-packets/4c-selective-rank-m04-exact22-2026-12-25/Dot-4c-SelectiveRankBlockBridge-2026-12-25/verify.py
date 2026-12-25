from fractions import Fraction as F
from decimal import Decimal,localcontext
from itertools import product
from pathlib import Path
import json
p=Path(__file__).parent;c=json.loads((p/'source-lower-cert.json').read_text());lam=F(c['lambda']);W=c['W'];C=F(max(W),min(W));D=10**12
rates=[]
for B in [16,32,64,128]:
 t=lam**B-C*F(1,2)**B
 if t<=0:continue
 lo=0;hi=D
 while hi-lo>1:
  mid=(lo+hi)//2
  if F(mid,D)**B<=t:lo=mid
  else:hi=mid
 rho=F(lo,D);assert rho**B<=t<F(lo+1,D)**B
 with localcontext() as ctx:
  ctx.prec=45;v=Decimal(rho.numerator)/Decimal(rho.denominator);coef=(8*(1/v).ln()/Decimal(2).ln()).sqrt()
 rates.append({'B':B,'rank_horizon':2*B-1,'rho':str(rho),'rho_decimal':str(v),'coefficient_upper':str(coef),'exact_power_margin':str(t-rho**B)})
checks=0
for B in range(1,6):
 # two full blocks and any partial final block; suffix of arbitrary initial block with valid high flag
 for suffix in range(B):
  for tail in range(B):
   n=suffix+2*B+tail
   if n>16:continue
   for word in product(range(2),repeat=n):
    if not all(any(word[j:j+B]) for j in [suffix,suffix+B]):continue
    run=0;mx=0
    for bit in word:run=0 if bit else run+1;mx=max(mx,run)
    assert mx<=2*B-2;checks+=1
out={'status':'PASS','source_lambda':str(lam),'C':str(C),'exact_rates':rates,'low_run_checks':checks,'scope':'actual finite-rank all-N transfer below source; no improved coefficient'}
(p/'result.json').write_text(json.dumps(out,indent=2)+chr(10));print(json.dumps({**out,'exact_rates':[{k:v for k,v in x.items() if k!='exact_power_margin'} for x in rates]}))
