import itertools,json
def rows(w,r):
 Q=1<<w;M=1<<r
 return [(x,y,z,d,(x%M+z%M-2*(y%M)+d)//M) for x in range(Q) for y in range(Q) for z in range(x,Q) for d in (-1,0,1) if (x+z-2*y+d)%Q==0 and abs((x+z-2*y+d)//Q)<=1]
def contradiction(A,R,Q):
    A=set(A);p={x:x for x in A}
    def find(x):
        while p[x]!=x:x=p[x]
        return x
    def join(x,y):
        x=find(x);y=find(y)
        if x!=y:p[x]=y
    for x in A:
        for y in ((x+1)%Q,(x+Q//2)%Q):
            if y in A:join(x,y)
    rr=[(find(x),find(y),find(z),c) for x,y,z,d,c in R if x in A and y in A and z in A]
    if any(x==y==z and c for x,y,z,c in rr):return 1
    V=set(map(find,A)); reach={(x,x) for x in V};strict=set()
    for x,y,z,c in rr:
        if x==z:a=x
        elif x==y:a=z
        elif z==y:a=x
        else:continue
        if c:strict.add((a,y))
        reach.add((a,y))
    for k in V:
      for i in V:
       for j in V:
        if (i,k) in reach and (k,j) in reach:reach.add((i,j))
    if any((y,x) in reach for x,y in strict):return 2
    return 0
for w in range(2,5):
 Q=1<<w
 for r in range(1,w):
  R=rows(w,r);counts=[0,0,0];example=None
  for A in itertools.combinations(range(Q),Q//2+1):
   k=contradiction(A,R,Q);counts[k]+=1
   if not k and example is None: example=A
  print(json.dumps({'w':w,'r':r,'counts_unknown_sameCC_strictcycle':counts,'unknown_example':example}),flush=True)
