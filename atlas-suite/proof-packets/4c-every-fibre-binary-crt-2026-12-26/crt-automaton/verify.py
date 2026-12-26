"""Independent replay: normalize factor masks by 3/5 isolation as previous packet."""
import itertools,json,math
from pathlib import Path
D=Path(__file__).resolve().parent
def ck(ok,msg):
 if not ok:raise ValueError(msg)
def rotate(a,k,m):
 k%=m;return ((a>>k)|(a<<(m-k)))&((1<<m)-1)
def cyc_safe(a):
 return all(not(a&rotate(a,d,45)&rotate(a,2*d,45)) for d in range(1,19))
def build(m):
 out=[]
 # Deliberately generate conditional fibre choices, not enumerate whole bitmasks.
 opts=[[tuple(t) for r in range(3) for t in itertools.combinations(range(s,m,3),r)]for s in range(3)]
 for pieces in itertools.product(*opts):
  if not any(pieces):continue
  s=set(itertools.chain.from_iterable(pieces))
  out.append((tuple(map(len,pieces)),sum(1<<i for i in range(45) if i%m in s)))
 return out
F,G=build(9),build(15)
sets=set()
for c,A in F:
 for f,B in G:
  if sum(x*y for x,y in zip(c,f))>=7:
   S=A&B
   if S not in sets and cyc_safe(S):sets.add(S)
ck(len(sets)==36630,'alphabet count')
def relation(s):
 pairs={x+z for x in s for z in s};distinct={x+z for x,z in itertools.combinations(s,2)}
 # Exact all possible second differences via endpoint sumsets, not triple enumeration.
 return {c:frozenset(r for r in (-1,0,1) if any((45*r+2*y-c) in (distinct if c==r==0 else pairs) for y in s))for c in (-1,0,1)}
profiles=set();maxEdge={}
for S in sets:
 s=[i for i in range(45) if S>>i&1];rel=relation(s);profiles.add(tuple(rel[c] for c in (-1,0,1)))
 for U in [frozenset(),frozenset({-1}),frozenset({1}),frozenset({-1,1})]:
  V=rel[0].union(*(rel[c] for c in U))
  if 0 in V:continue
  # potential scaled as 5 for empty,4 for nonempty
  ck(len(s)*(5 if not V else 4)<=8*(5 if not U else 4),'potential fails')
  key=(tuple(sorted(U)),tuple(sorted(V)));maxEdge[key]=max(len(s),maxEdge.get(key,0))
ck(len(profiles)==191,'profile count')
for u in [0,1]:
 for v in [0,1]:
  ck(6*(4 if v else 5)<=8*(4 if u else 5),'small alphabet bound')
# Exact sharp witness 10, then 8.
s=[2,7,9,17,24,28,29,37,43,44];t=[1,6,16,23,28,36,38,43]
ck(tuple(relation(s)[0])==(-1,),'first')
r=relation(t);ck(not r[0] and r[-1]==frozenset({-1}),'stable')
ck(sum(1<<x for x in s) in sets and sum(1<<x for x in t) in sets,'witness architecture')
# Independent two-state automaton closure
T=(0,1,10,11,15,18,23,33,38,41);U=(6,8,13,17,23,27,32,36,42)
rows=[T,U];f=lambda i,x:int(x in ({23,33} if i==0 else {23,27,32,36}))
for i,(a,b) in enumerate([(103,3339),(369,12612)]):
 S=[x for x in range(45) if a>>(x%9)&1 and b>>(x%15)&1]
 ck(tuple(S)==rows[i] and cyc_safe(sum(1<<x for x in S)),'two-state alphabet')
checks=0;allowed=[]
for i,j,k,c in [(0,0,0,0),(1,1,1,0),(0,1,0,-1)]:
 for x,y,z in itertools.product(rows[i],rows[j],rows[k]):
  a=x+z-2*y+c;checks+=1
  if a%45:continue
  nxt=(f(i,x),f(j,y),f(k,z))
  if c==0 and x==y==z:
   ck(a==0 and nxt[0]==nxt[1]==nxt[2],'diagonal')
  else:
   ck(a==-45 and nxt==(0,1,0),'flag closure')
   allowed.append((i,j,k,c,x,y,z))
ck(len(allowed)==12,'flag transitions')
# Actual integer words to depth three enumerated independently (low-digit first).
v={0:0};size=[1]
for n in range(1,4):
 v={x+d*45**(n-1):f(i,d) for x,i in v.items() for d in rows[i]}
 size.append(len(v));S=set(v)
 ck(all((x+z)%2 or (x+z)//2 not in S for x,z in itertools.combinations(S,2)),'integer AP')
ck(size==[1,10,98,956],'counts')
# Separate finite size100 conditional two-layer construction.
A=T
E=(1,3,11,12,18,22,27,31,37,38);M=(0,1,5,8,13,23,28,31,35,36)
S100={x+45*y for x in A for y in (M if x in (23,33) else E)}
ck(len(S100)==100 and all((x+z)%2 or (x+z)//2 not in S100 for x,z in itertools.combinations(S100,2)),'size100')
out={'uniqueAlphabetsGE7':len(sets),'profiles':len(profiles),'edgeMaxima':[(k,v)for k,v in sorted(maxEdge.items())],'sharpIndependentProduct':'10*8^(n-1)','twoStateTransitionChecks':checks,'properOrFlaggedAllowed':allowed,'wordSizes':size,'twoStateMatrix':[[8,2],[5,4]],'fixedBaseGrowth':'6+sqrt(14)','separateSize100':sorted(S100)}
(D/'direct-replay.json').write_text(json.dumps(out,indent=2)+'\n','utf8')
print({k:v for k,v in out.items() if k not in ['properOrFlaggedAllowed','separateSize100','edgeMaxima']})
