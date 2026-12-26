import random,json,itertools
from fractions import Fraction as F
rng=random.Random(142)
counts={'adjoint_identity':0,'constant_sum_zero':0,'support_intersection_bound':0,'pointwise_approximation_bound':0,'uniform_Lp_holder_finite':0}
for dims in ((3,),(5,),(7,),(4,5),(3,3,4)):
    G=list(itertools.product(*(range(n) for n in dims)))
    def shift(x,h,s=1): return tuple((a+s*b)%n for a,b,n in zip(x,h,dims))
    for _ in range(120):
      f={x:F(rng.randrange(-20,21),rng.randrange(1,10)) for x in G}; phi={x:F(rng.randrange(-10,11),rng.randrange(1,10)) for x in G}
      h=tuple(rng.randrange(n) for n in dims)
      def delta(v,x): return v[shift(x,h)]+v[shift(x,h,-1)]-2*v[x]
      assert sum(delta(f,x)*phi[x] for x in G)==sum(f[x]*delta(phi,x) for x in G); counts['adjoint_identity']+=1
      assert sum(delta(f,x) for x in G)==0;counts['constant_sum_zero']+=1
      K={x for x in G if rng.randrange(2)}; Km={x for x in G if rng.randrange(2)}
      E={x for x in Km if shift(x,h) in Km and shift(x,h,-1) in Km}
      Kp={x for x in G if shift(x,h) in K}; Kn={x for x in G if shift(x,h,-1) in K}
      assert len(E^K)<=3*len(Km^K)+len(Kp^K)+len(Kn^K);counts['support_intersection_bound']+=1
      eps=F(1,4); psi={x:F(rng.randrange(5),4) for x in G}; bad={x for x in G if abs(int(x in K)-psi[x])>eps};
      assert abs(sum((int(x in K)-psi[x])*delta(f,x) for x in G))<=eps*sum(abs(delta(f,x)) for x in G)+sum(abs(delta(f,x)) for x in bad);counts['pointwise_approximation_bound']+=1
      assert sum(abs(delta(f,x)) for x in bad)**2<=len(bad)*sum(delta(f,x)**2 for x in G);counts['uniform_Lp_holder_finite']+=1
print(json.dumps({'status':'PASS','checks':counts,'scope':'Exact finite identities and inequalities, not continuous weak convergence or an asymptotic theorem verification.'},indent=2))
