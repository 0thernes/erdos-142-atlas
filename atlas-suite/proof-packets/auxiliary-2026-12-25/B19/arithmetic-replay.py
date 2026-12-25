from fractions import Fraction
from math import ceil
from random import Random
from pathlib import Path
import json
rng=Random(142)
count=passcount=floorfail=0
for _ in range(20000):
 p=rng.choice([2,3,5,7,11]); n=rng.randrange(0,12); z=rng.randrange(1,p**n+1); a=rng.randrange(0,80); q=rng.randrange(1,14)
 c=a//q+bool(a%q); assert c==ceil(Fraction(a,q)); assert a<=q*c; assert c==0 or q*(c-1)<a
 powered=(p**n)**q<=p**a*z**q
 integer=p**n<=p**c*z
 assert not powered or integer
 count+=1;passcount+=powered;floorfail+=bool(powered and p**n>p**(a//q)*z)
assert (3**4)**2 <= 3**3*25**2 and 3**4>3*25
assert floorfail>0
res={'seed':142,'exactCases':count,'satisfiedPoweredWitnesses':passcount,'floorInvalidCases':floorfail,'explicitFloorCounterexample':{'p':3,'n':4,'z':25,'a':3,'q':2,'poweredLHS':(3**4)**2,'poweredRHS':3**3*25**2,'floorRHS':3*25,'integerLHS':3**4,'ceilRHS':3**2*25},'scope':'Supplementary exact arithmetic regression; not mathematical proof of universal implication (Lean handles it).'}
Path('arithmetic-replay.json').write_text(json.dumps(res,indent=2)+'\n',encoding='utf8');print(json.dumps(res))
