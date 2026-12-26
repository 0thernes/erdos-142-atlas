import itertools,json,collections
from pathlib import Path
P=Path(__file__).resolve().parent
def ck(t,msg):
 if not t:raise ValueError(msg)
def digits(x,b,n):
 return tuple((x//b**i)%b for i in range(n))
def features(x,b,n,r=2):
 d=digits(x,b,n)
 return tuple(d[i:i+r] for i in range(n-r+1)) if n>=r else (d,)
def peel(rows):
 rem=list(range(len(rows)));pivots=[]
 while rem:
  found=None
  for j in range(len(rows[0])):
   groups=collections.defaultdict(list)
   for i in rem:groups[rows[i][j]].append(i)
   for v,ii in groups.items():
    if len(ii)==1:
     found=(ii[0],j,v);break
   if found:break
  if not found:return None
  pivots.append(found);rem.remove(found[0])
 return pivots
def rank(rows,q):
 # finite field only q prime
 keys=sorted({(j,v)for row in rows for j,v in enumerate(row)})
 A=[[int(row[j]==v) for j,v in keys] for row in rows];k=0
 for j in range(len(keys)):
  pivot=next((i for i in range(k,len(A)) if A[i][j]%q),None)
  if pivot is None:continue
  A[k],A[pivot]=A[pivot],A[k];s=pow(A[k][j],-1,q)
  A[k]=[(v*s)%q for v in A[k]]
  for i in range(len(A)):
   if i==k:continue
   t=A[i][j];A[i]=[(a-t*b)%q for a,b in zip(A[i],A[k])]
  k+=1
  if k==len(A):break
 return k
controls=[]
for b,n in [(2,3),(2,5),(3,3),(3,4),(4,3),(4,4),(5,3),(5,4),(6,3)]:
 N=b**n;F=[features(x,b,n)for x in range(N)]
 aps=[];shared=collections.defaultdict(list)
 for a in range(N):
  for d in range(1,(N-1-a)//2+1):
   t=(a,a+d,a+2*d);aps.append(t)
   for pair in itertools.combinations(t,2):shared[pair].append(t)
 count4=0;overlap=set()
 for a in range(N):
  for step in range(1,(N-1-a)//3+1):
   t=(a,a+step,a+2*step,a+3*step)
   ck(peel([F[x]for x in t]) is not None,'4AP singleton')
   count4+=1
 for ts in shared.values():
  for A,B in itertools.combinations(ts,2):
   t=tuple(sorted(set(A)|set(B)))
   if len(t)==4:overlap.add(t)
 for t in overlap:ck(peel([F[x]for x in t]) is not None,'two vertex overlap')
 # Additional all fourth vertices containing AP exhaustively for small N.
 any4=set()
 if N<=81:
  for A in aps:
   for x in range(N):
    if x not in A:any4.add(tuple(sorted(A+(x,))))
  for t in any4:ck(peel([F[x]for x in t]) is not None,'arbitrary fourth')
 for t in aps:ck(peel([F[x]for x in t]) is not None,'3AP hash')
 controls.append(dict(base=b,length=n,ordinary3AP=len(aps),ordinary4AP=count4,overlapTwo=len(overlap),allAPplusFourth=len(any4)))
# original additive rectangle: rank 3 for unary, full 4 for adjacent
w=(6,36,66,96);f1=[features(x,4,4,1)for x in w];f2=[features(x,4,4,2)for x in w]
ck(peel(f1) is None and peel(f2) is not None,'rectangle boundary')
ck(all(rank(f1,q)==3 and rank(f2,q)==4 for q in [2,3,5,7]),'field rank')
# general overlap-one rank deficiency for every local width r.
counter=[]
for b in range(3,11):
 for r in range(1,9):
  n=r+1;hi=b**r;w=(0,2+2*hi,2,2*hi,1+hi)
  F=[features(x,b,n,r)for x in w]
  for j in range(len(F[0])):ck(collections.Counter([F[0][j],F[1][j]])==collections.Counter([F[2][j],F[3][j]]),'local rectangle')
  ck(w[0]+w[1]==w[2]+w[3]==2*w[4],'AP equality')
  for q in [2,3,5,7]:ck(rank(F,q)==4,'five rank')
  counter.append({'base':b,'width':r,'words':w})
# For actual uniformity over composite m, enumerate hash on selected integral pivot columns only.
rows=[features(x,4,4,2)for x in (6,36,66,96)]
pv=peel(rows);cols=[(j,v)for _,j,v in pv]
for m in [2,3,4,6,8,9]:
 hist=collections.Counter()
 for a in itertools.product(range(m),repeat=4):
  h=tuple(sum(x for x,(j,v) in zip(a,cols)if row[j]==v)%m for row in rows)
  hist[h]+=1
 ck(len(hist)==m**4 and set(hist.values())=={1},'composite modulus uniform')
# Explicit square-shell AP with exceptional linear rank at p=2.
shell=(7,11,15);ds=[digits(x,3,3)for x in shell]
ck(all(sum(y*y for y in a)==5 for a in ds),'shell')
lin=0
for v in itertools.product(range(2),repeat=3):
 for t in range(2):
  lin+=all(sum(a*b for a,b in zip(x,v))%2==t for x in ds)
ck(lin==4,'linear exceptional volume')
# Exact finite expected retention, AP incidence, and mixed moment with one-hot hash.
from fractions import Fraction
def exactmom(vals,base,n,width,m):
 F=[features(x,base,n,width)for x in vals]
 keys=sorted({(j,v)for row in F for j,v in enumerate(row)})
 ids=[[keys.index((j,v))for j,v in enumerate(row)]for row in F]
 ed=[(i,j,k) for i,j,k in itertools.combinations(range(len(vals)),3) if vals[i]+vals[k]==2*vals[j]]
 tot=cnt=ap=prod=0
 for coeff in itertools.product(range(m),repeat=len(keys)):
  keep=[sum(coeff[i]for i in idx)%m==0 for idx in ids]
  v=sum(keep);t=sum(keep[i] and keep[j] and keep[k] for i,j,k in ed)
  tot+=1;cnt+=v;ap+=t;prod+=v*t
 S=len(vals);T=len(ed)
 ck(Fraction(cnt,tot)==Fraction(S,m),'expected size')
 ck(Fraction(ap,tot)==Fraction(T,m**3),'expected AP')
 ck(Fraction(prod,tot)==Fraction(T*(3*m+S-3),m**4),'exact mixed moment')
 return {'values':vals,'width':width,'modulus':m,'assignments':tot,'sizeExpectation':str(Fraction(cnt,tot)),'APExpectation':str(Fraction(ap,tot)),'mixedExpectation':str(Fraction(prod,tot))}
moments=[exactmom(shell,3,3,1,2),exactmom((6,36,66,96),4,4,2,2)]
out={'scope':'ordinary AP plus arbitrary fourth; any base, any modulus via integral peeling; overlap-one counterexample for local width below word length','controls':controls,'aggregate':{k:sum(r[k]for r in controls)for k in ['ordinary3AP','ordinary4AP','overlapTwo','allAPplusFourth']},'widthCounterexamples':counter,'compositePivotChecks':[2,3,4,6,8,9],'exceptionalLinearShellAP':{'words':shell,'linearMonoCount':lin,'linearAssignments':16},'exactMoments':moments}
(P/'replay.json').write_text(json.dumps(out,indent=2)+'\n','utf8');print(out['aggregate'],len(counter))
