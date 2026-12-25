import json,hashlib,math
from fractions import Fraction
from pathlib import Path
r=[]
for K in (3,4,8,16,32,64,128,256,1024):
 if K&(K-1)==0:
  eta=Fraction(1,8*(K.bit_length()-1)-1)
  r.append({'K':K,'eta_exact':str(eta),'eta_approx':float(eta)})
 else:
  r.append({'K':K,'eta_low':str(Fraction(1000,11680)),'eta_high':str(Fraction(1000,11672)),'eta_approx':1/(8*math.log2(K)-1)})
assert 2**1584<3**1000<2**1585 and 2**19<3**12
assert Fraction(1000,11672)<Fraction(3,35)
# Exact formula on powers of 2; bound decreases as t grows.
for t in range(1,4097):
 assert Fraction(1,8*(t+1)-1)<Fraction(1,8*t-1)
Path('rate-table.json').write_text(json.dumps(r,indent=2))
print('4096 exact monotonicity comparisons; pinned log bracket certified; approximate decimals illustrative')
