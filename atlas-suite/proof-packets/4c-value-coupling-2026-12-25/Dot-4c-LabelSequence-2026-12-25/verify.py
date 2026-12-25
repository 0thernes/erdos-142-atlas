from pathlib import Path
import json,itertools,random,hashlib
P=Path(__file__).parent
s=json.loads((P/'shells.json').read_text(encoding='utf8'))['shells']
S={int(k):set(v) for k,v in s.items()}
D=json.loads((P/'result.json').read_text(encoding='utf8'))
M=15**6
W={}
for row in D:
 a,b=row['pair']
 for i,j,k in [(a,b,'AAB'),(b,a,'BBA')]:
  x,y,z=row[k]
  assert x in S[i] and y in S[i] and z in S[j]
  assert x+y>=0 and x+z==2*y and x!=y
  W[i,j]=(x,y,z)
assert len(W)==30 and set(W)==set(itertools.permutations(S,2))
def construct(l,r):
  assert len(l)==len(r) and l!=r
  blocks=[W[i,j] if i!=j else (min(S[i]),)*3 for i,j in zip(l,r)]
  X,Y,Z=map(list,zip(*blocks))
  a,b,c=(sum(w*M**k for k,w in enumerate(v)) for v in (X,Y,Z))
  assert a+c==2*b and a!=b
  assert all(x in S[i] and y in S[i] and z in S[j] for x,y,z,i,j in zip(X,Y,Z,l,r))
  return dict(labels_l=l,labels_r=r,blocks=[X,Y,Z],integers=[a,b,c])
L=[355,367,367,355];R=[367,355,355,367]
assert sorted(L)==sorted(R)
assert sum(i*x for i,x in enumerate(L))==sum(i*x for i,x in enumerate(R))
chk=construct(L,R)
chk['checksum']=sum(i*x for i,x in enumerate(L))
rng=random.Random(142)
tests=0
labels=sorted(S)
for n in range(1,17):
 for _ in range(80):
  l=[rng.choice(labels) for _ in range(n)]
  r=[rng.choice(labels) for _ in range(n)]
  if l!=r:construct(l,r);tests+=1
out={'ordered_label_pair_witnesses':len(W),'random_distinct_label_cells':tests,'checksum_counterexample':chk,'shells_sha256':hashlib.sha256((P/'shells.json').read_bytes()).hexdigest(),'scope':'fixed B15 six tested shells, union of complete label product cells only'}
(P/'verification.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8',newline='\n')
print(json.dumps(out))
