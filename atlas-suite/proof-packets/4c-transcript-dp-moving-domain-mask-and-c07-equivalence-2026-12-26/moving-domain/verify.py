from fractions import Fraction as F
import json
cases=[]
# gamma=2-2a/b, k=m^a,h=m^-b. Exact integer m powers, no float.
for a,b in [(3,4),(1,2),(1,4),(19,20),(99,100),(1,40)]:
 gamma=F(2)-F(2*a,b);assert 0<gamma<2
 for m in range(8,61):
  k=m**a;h=F(1,m**b);phase=k*h
  assert phase<=F(1,8)
  # exact rational identities, raised to powers avoiding fractional exponent evaluation
  assert k**b*h**a==1
  assert k**(2*b)*h**(2*a)==1
  E=F(1,3)-2*phase;assert E>0
  # intersection of the period-normalized interval [1/3,2/3] and +/- phase translates
  lo=max(F(1,3),F(1,3)-phase,F(1,3)+phase)
  hi=min(F(2,3),F(2,3)-phase,F(2,3)+phase)
  assert hi-lo==E
  # For t=pi*phase<=pi/2, sine amplitude lower=16 k^2 h^(2-gamma)=16.
  # This uses exact identity above; pi^2 upper can be bounded by 16 via pi<4.
  cases.append(dict(a=a,b=b,m=m,gamma=str(gamma),k=str(k),h=str(h),supported_measure=str(E),perimeter=str(2*k),amplitude_lower=16,amplitude_upper_strict=64))
print(json.dumps(dict(cases=cases,count=len(cases)),sort_keys=True,indent=2))
