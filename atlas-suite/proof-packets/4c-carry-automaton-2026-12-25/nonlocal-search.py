from itertools import combinations_with_replacement,permutations,combinations
import math

def edges(B):
 k=B//2;E=set()
 if B%2:
  for i in range(k):E|={frozenset((i,i+1,i+k+1)),frozenset((i,i+k,i+k+1))}
 else:
  for i in range(k-1):E|={frozenset(t) for t in combinations((i,i+1,i+k,i+k+1),3)}
 return E
for B in (5,6,7,8,9,10,11,12,13,15):
 E=edges(B);found=False
 for d in range(3,6):
  passed=0
  for h in combinations_with_replacement(range(B),d):
   Z=set(h)
   if any(a<=Z for a in E):continue
   passed+=1
   g={sum(x*B**i for i,x in enumerate(v)):v for v in set(permutations(h))}
   for a,c in combinations(sorted(g),2):
    if (a+c)%2==0 and (a+c)//2 in g:
     b=(a+c)//2
     print('nonlocal',B,d,h,a,b,c,g[a],g[b],g[c],flush=True);found=True;break
   if found:break
  if found:break
  print('checked',B,d,passed,flush=True)
