import random,json
rng=random.Random(20261226)
def val(w,B):return sum(a*B**i for i,a in enumerate(w))
def tup(x,B,r):return tuple((x//B**i)%B for i in range(r))
checks=0
for B in (2,4,6,10,14,20):
  for r in range(1,8):
    for _ in range(20):
      S=set(rng.sample(range(B),rng.randrange(B//2+1,B+1)))
      a=next(a for a in S if a+B//2 in S);u=next(u for u in S if u+1 in S)
      p=tuple(rng.choice(tuple(S)) for _ in range(r-1))
      A=val(p+(a,),B);C=A+B**r//2
      U=val((u,)+p,B);V=U+1
      D=((C,U,A,V),(A,V,C,U),(C,V,A,U))
      assert len({tuple(sorted(w)) for w in D})==1
      words=[sum((tup(x,B,r) for x in w),()) for w in D]
      assert all(set(w)<=S for w in words)
      x,y,z=[val(w,B) for w in words]
      assert x+z==2*y and x!=z
      checks+=1
print(json.dumps({'actual_block_APs':checks,'width_max':7,'status':'PASS'},indent=2))
