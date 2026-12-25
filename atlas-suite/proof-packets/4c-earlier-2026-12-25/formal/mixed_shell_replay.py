from itertools import product
from collections import Counter
from decimal import Decimal as D,getcontext
from math import prod
from pathlib import Path
import json
getcontext().prec=80
c=(D(3)/2).ln();total=0;points=0;worst=None
for n in range(1,6):
 for ms in product(range(2,5),repeat=n):
  bs=tuple(2*m-1 for m in ms[:-1])+(ms[-1],);N=prod(bs);M=max(ms);P=prod(ms)
  for weights in ((1,)*n,tuple(i+1 for i in range(n))):
   C=Counter(sum(w*x*x for w,x in zip(weights,xs)) for xs in product(*(range(m) for m in ms)))
   points+=P; total+=len(C)
   for K in C.values():
    if K*M>P: raise ValueError('fiber injectivity count')
    L=(D(N)/K).ln();H=D(N).ln(); gap=L*L+4*c*L-4*c*H
    if gap<0: raise ValueError('loss wall violated')
    if worst is None or gap<worst:worst=gap
result={'families':sum(3**n*2 for n in range(1,6)), 'shells':total,'grid_points':points,'min_high_precision_wall_slack':str(worst),'natural_log_asymptotic_floor':str(2*c.sqrt()),'binary_log_asymptotic_floor':str(2*(c/D(2).ln()).sqrt()),'scope':'exact combinatorial count, high-precision numerical wall regression; not asymptotic numerical proof'}
Path(__file__).with_name('regression.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8');print(result)
