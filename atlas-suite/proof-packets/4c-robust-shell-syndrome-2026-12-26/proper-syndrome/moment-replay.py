from pathlib import Path
import itertools,random,json,collections
P=Path(__file__).resolve().parent
def ck(ok,msg):
 if not ok:raise ValueError(msg)
blocks=[]
for L in range(2,11):
 cnt=[0]*4
 for c in itertools.product((-1,0,1),repeat=L):
  if not any(c):continue
  nz=[a for a in c if a];changes=sum(a!=b for a,b in zip(nz,nz[1:]))
  for h in range(4):
   if all(sum(a*j**r for j,a in enumerate(c))==0 for r in range(h+1)):
    ck(changes>=h+1 and len(nz)>=h+2,'oscillation')
    cnt[h]+=1
 blocks.append((L,cnt))
def val(w,B):return sum(d*B**i for i,d in enumerate(w))
def sq(w):return sum(d*d for d in w)
def valid(w,B):
 p=0
 for x in w:
  lo=B//4 if p else 0
  if not lo<=x<lo+3*B//4:return False
  p=x%2
 return p==0
M=4096;B=4*M;m=8;g=[32]*m;y=[3*M-128]*m;S=sum(z*z for z in g);D=2*S//M
a=2*(M//6);b=a+B//2;d=M;pe=M;po=M+1
X=[a+D,b,b+1,d]+[v+2*z for v,z in zip(y,g)]+[v-2*z for v,z in zip(y,g)]
Y=[b+D,a,b+1,d]+y+y
Z=[a+D,b+1,b,d]+[v-2*z for v,z in zip(y,g)]+[v+2*z for v,z in zip(y,g)]
pos=[[pe]+v+[pe]for v in (X,Y,Z)];neg=[[po]+[B-1-x for x in v]+[pe]for v in (X,Y,Z)]
for W in (pos,neg):
 ck(all(valid(w,B)for w in W)and len(set(map(sq,W)))==1 and val(W[0],B)+val(W[2],B)==2*val(W[1],B)and val(W[0],B)!=val(W[2],B),'reflected family')
K=len(pos[0]);R=16;rng=random.Random(14220261226);results=[]
for q,k in [(2,1),(3,1),(3,2),(5,1)]:
 weights=[[rng.randrange(q)for _ in range(K*R)]for i in range(k)]
 sig=[]
 for slot in range(R):
  start=slot*K;v=[]
  for endpoint in (0,2):
   v.extend(sum(weights[j][start+i]*(pos[endpoint][i]-pos[1][i])for i in range(K))%q for j in range(k))
  sig.append(v)
 bins={};best=None
 for mask in range(1<<R):
  lab=tuple(sum(sig[i][j]for i in range(R)if mask>>i&1)%q for j in range(2*k))+(mask.bit_count(),)
  if lab not in bins:bins[lab]=mask
  else:
   u=bins[lab];dist=(u^mask).bit_count()
   if best is None or dist>best[0]:best=(dist,u,mask)
 ck(best and best[0]>0,'collision')
 count,u,v=best;W=[[],[],[]];signs=[]
 for i in range(R):
  sign=(u>>i&1)-(v>>i&1);signs.append(sign)
  block=pos if sign==1 else neg if sign==-1 else [[pe]*K]*3
  for j in range(3):W[j]+=block[j]
 ck(sum(signs)==0 and sum(bool(t)for t in signs)==count,'balanced')
 ck(all(valid(w,B)for w in W)and len(set(map(sq,W)))==1 and val(W[0],B)+val(W[2],B)==2*val(W[1],B)and val(W[0],B)!=val(W[2],B),'actual AP')
 cols=[tuple(sum(a*b for a,b in zip(row,w))%q for row in weights)for w in W]
 ck(len(set(cols))==1,'actual full checksum equality')
 results.append(dict(q=q,groupDimensions=k,slots=R,active=count,positive=signs.count(1),negative=signs.count(-1),equalChecksum=list(cols[0]),signs=signs))
out={'momentZeroPatterns':blocks,'actualReflectiveJointChecksumCollision':results,'scope':'finite controls, no selected-fibre universal incidence bound'}
(P/'moment-replay.json').write_text(json.dumps(out,indent=2)+'\n','utf8');print(results)
