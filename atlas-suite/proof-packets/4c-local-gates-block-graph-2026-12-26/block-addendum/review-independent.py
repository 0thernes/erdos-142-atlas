from itertools import combinations
from collections import Counter
import json
count=0
for B in (2,4,6,8):
 for size in range(B//2+1,B+1):
  for S in combinations(range(B),size):
   a=next(x for x in S if x+B//2 in S);u=next(x for x in S if x+1 in S)
   for r in (1,2,3,6,12):
    Q=B**r
    A=a*B**(r-1)+sum(S[-1]*B**j for j in range(r-1)); C=A+Q//2
    U=u+sum(S[0]*B**j for j in range(1,r));V=U+1
    X,Y,Z,W=(C,U,A,V),(A,V,C,U),(C,V,A,U),(A,U,C,V)
    assert all(Counter(t)==Counter(X) for t in (Y,Z,W))
    assert all((x//B**i)%B in S for x in (A,C,U,V) for i in range(r))
    val=lambda w:sum(x*Q**j for j,x in enumerate(w))
    vals=list(map(val,(Z,Y,X,W))); assert [v-u for u,v in zip(vals,vals[1:])]==[(Q**3-Q)//2]*3
    # Arbitrary nonlinear block function as lookup; weak scores equal by matching multisets.
    f=lambda w:sum((x*x+x)%11 for x in w)
    assert len({f(t) for t in (X,Y,Z,W)})==1
    count+=1
print(json.dumps(dict(exhaustive_dense_alphabet_width_pairs=count,max_width=12,status='PASS')))
