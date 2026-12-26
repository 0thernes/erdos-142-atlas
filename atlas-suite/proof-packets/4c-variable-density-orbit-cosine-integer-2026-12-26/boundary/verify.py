from fractions import Fraction as F
from random import Random
import json
rng=Random(142160);cases=0;trunc=0
for n in range(3,40):
 for _ in range(16):
  K={i for i in range(n) if rng.randrange(3)};h=rng.randrange(1,n);E={i for i in K if (i+h)%n in K and (i-h)%n in K}
  omega=lambda S,t:F(len(S ^ {(i+t)%n for i in S}),n)
  assert F(len(E),n)>=F(len(K),n)-2*omega(K,h)
  for t in range(n):assert omega(E,t)<=3*omega(K,t);cases+=1
  g=[F(rng.randrange(-10,11),3) for _ in range(n)];M=F(rng.randrange(1,8),2)
  # Nonnegative averaging kernel, exact cyclic indicator smoothing.
  weights=[F(1,3)]*3;phi=[sum(w*((i-j)%n in E) for j,w in enumerate(weights)) for i in range(n)]
  err=abs(sum(g[i]*((i in E)-phi[i]) for i in range(n))/n)
  rhs=M*sum(abs((i in E)-phi[i]) for i in range(n))/n+sum(abs(a) for a in g if abs(a)>M)/n
  assert err<=rhs;trunc+=1
# Scaling check gamma=1, h=m^-2, density=1/q^2, B*C_d/c=1/4, epsilon=q/m.
scales=0
for q in range(1,12):
 for m in range(8*q+1,8*q+21):
  h=F(1,m*m);nu=F(1,q*q);eps=F(q,m)
  assert h<=eps<F(1,4) and F(1,4)*h/eps**2==nu/4
  delta=nu/10;assert delta/eps==F(m,10*q**3);scales+=1
print(json.dumps(dict(translation_controls=cases,truncation_controls=trunc,scaling_controls=scales),sort_keys=True,indent=2))
