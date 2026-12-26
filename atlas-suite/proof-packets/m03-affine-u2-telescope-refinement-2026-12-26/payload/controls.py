from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
import json
# Primary all-slot telescope coefficients specialized, nonnegative roots.
assert F(51,50)**8>F(111,100)
assert F(103,100)**8>F(31,25)
assert F(11,10)**2*F(9,8)<F(117,100)**2
c0=3*F(51,50)+F(11,10);c1=3*F(103,100)+F(117,100)
assert c0==F(104,25) and c1==F(213,50)
assert c0/42==F(52,525)<F(1,10)
assert c0/41>F(1,10)
gap=F(339,625)-F(1,2);lower=gap*F(24,25)
reserve=lambda D:(D*lower)**2-c1*c1*F(26,25)**3
assert reserve(111)==F(10566,244140625)>0 and reserve(110)<0
# Exact alpha exponent and ceiling source argument; no float roots used.
# xi^8 = alpha^20 * nu^12 / D^8 (relative) or nu=1 absolute.
checks=0
for den in range(1,20):
 for num in range(1,den+1):
  alpha=F(num,den)
  for D,d in [(42,0)]+[(111,k) for k in range(1,6)]:
   nu=F(1,5**d);xi8=alpha**20*nu**12/D**8;M=(xi8.denominator+xi8.numerator-1)//xi8.numerator
   assert M*xi8>=1 and (M-1)*xi8<1
   checks+=1
print(json.dumps(dict(status='PASS',empty_constant=str(c0),relative_constant=str(c1),empty_residual=str(c0/42),empty_margin_above_half=str(F(3,5)-F(1,2)-c0/42),relative_squared_reserve=str(reserve(111)),relative_previous_squared_deficit=str(reserve(110)),ceil_controls=checks,scope='Same hypotheses, minimal integer denominators for these particular upper coefficients and sufficient thresholds, not global optimality or improved inverse exponent'),indent=2))
