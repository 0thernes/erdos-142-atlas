import itertools
count=0; vcount=0; mcount=0
for L in range(2,7):
 for n in range(2,L+1):
  for es in itertools.product(range(5),repeat=n):
   s=sum(L**e for e in es)
   for E in range(7):
    assert (s<=L**E)==all(e<E for e in es);count+=1
 for n in range(0,6):
  for es in itertools.product(range(4),repeat=n):
   for a in range(4):
    for b in range(4):
     if n<=L**b and all(e<=a for e in es):
      assert sum(L**e for e in es)<=L**(a+b);vcount+=1
 for a,b,E in itertools.product(range(8),repeat=3):
  assert (L**a*L**b<=L**E)==(a+b<=E);mcount+=1
neg={'additive_max_only':[2,[3,3],3,16,8],'too_many_phases':[2,[2,2,2],3,12,8],'zero_coefficient':[0,2,100,1]}
assert sum(2**e for e in neg['additive_max_only'][1])>2**3
assert sum(2**e for e in neg['too_many_phases'][1])>2**3
assert 0*2**100<=1<2**100
assert (count,vcount,mcount)==(170625,21032,2560)
print(count,vcount,mcount)
