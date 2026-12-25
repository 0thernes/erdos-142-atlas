from itertools import product
for B in [3,6,9,12]:
 for d in range(2,6):
  if B**d>100000:continue
  def digs(n):return tuple(n//B**i%B for i in range(d))
  groups={}
  for n in range(B**d):groups.setdefault(sum(v*v for v in digs(n)),[]).append(n)
  for s,g in groups.items():
   S=set(g)
   for a in g:
    for c in g:
     if c<=a or (a+c)%2:continue
     b=(a+c)//2
     if b not in S:continue
     D=[digs(n) for n in (a,b,c)]
     tags=[tuple(x%3 for x in v) for v in D]
     if len(set(tags))==3 and any(sum(t)%3 for t in zip(*tags)):
      print(B,d,s,a,b,c,D,tags);quit()
