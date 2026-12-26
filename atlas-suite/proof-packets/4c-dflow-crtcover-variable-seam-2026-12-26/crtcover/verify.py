"""Independent pruned replay. No dependency on state-search implementation/data."""
from pathlib import Path
import json,itertools,math
def ck(ok,msg):
 if not ok:raise ValueError(msg)
def rot(a,d,m):
 d%=m
 return ((a<<d)|(a>>(m-d)))&((1<<m)-1)
def apmask(a,m,d):return a&rot(a,d,m)&rot(a,2*d,m)
def first(a,m):
 return next(d for d in range(1,m+1) if apmask(a,m,d))
def lift(a,m,P):
 return sum(a<<j for j in range(0,P,m))
def bits(a,m):return [i for i in range(m) if a>>i&1]
def counts(a,m,g):return tuple(sum((a>>i)&1 for i in range(s,m,g)) for s in range(g))
def E(a,m):return sum(1<<d for d in range(m) if apmask(a,m,d))
def W(a,m,g,d):
 # AP start residues: use negative shifts to get x,x+d,x+2d
 w=apmask(a,m,-d);return sum(1<<s for s in range(g) if any(w>>x&1 for x in range(s,m,g)))
def make(m,g):
 out=[]
 for a in range(1,1<<m):
  c=counts(a,m,g)
  if max(c)<=2:out.append((a,c,E(a,m),lift(a,m,45)))
 return out
F,G=make(9,3),make(15,3)
cnt=0; maxima={d:0 for d in range(18,22)}; coarse={d:0 for d in maxima}
wits={};cwits={}
# Any D>=18-safe global product may be normalized by erasing unused state fibers.
# Steps 15,9,18 force each occupied conditional A fiber <=2 in Z3,
# and each conditional B fiber cyclic-AP-free <=2 in Z5. Thus max count>=9 only
# among this candidate list; no loss for upper proof.
for a,c,e,A in F:
 for b,f,z,B in G:
  size=sum(x*y for x,y in zip(c,f))
  if size<9:continue
  cnt+=1
  S=A&B
  ck(S.bit_count()==size,'density')
  q=first(S,45)-1
  naive=next(d for d in range(1,46) if e>>(d%9)&1 and z>>(d%15)&1)-1
  for d in maxima:
   if q>=d and size>maxima[d]:maxima[d]=size;wits[d]=(a,b,bits(S,45))
   if naive>=d and size>coarse[d]:coarse[d]=size;cwits[d]=(a,b)
ck(all(x==10 for x in maxima.values()),'state max')
ck(all(x==0 for x in coarse.values()),'no naive size >=9')
a,b=27,27;S=lift(a,9,45)&lift(b,15,45)
ck(S.bit_count()==8,'coarse size')
ck(all(not(apmask(a,9,d) and apmask(b,15,d)) for d in range(1,45)),'coarse witness all D<45')
a,b=103,3339;S=lift(a,9,45)&lift(b,15,45)
ck(S.bit_count()==10 and first(S,45)==22,'strong actual')
Dcases=[]
for d in range(1,46):
 projected=W(a,9,3,d)&W(b,15,3,d)
 direct=apmask(S,45,-d)
 ck(bool(projected)==bool(direct),'join')
 ck(projected==sum(1<<s for s in range(3) if any(direct>>x&1 for x in range(s,45,3))),'exact shared witness states')
 Dcases.append([d,W(a,9,3,d),W(b,15,3,d),projected])
# Same unlabelled masks, density by state, but actual first bad distinct:
pairs=[(7,103),(49,916)];masks=[]
for a,b in pairs:
 S=lift(a,6,30)&lift(b,10,30)
 masks.append((counts(a,6,2),counts(b,10,2),E(a,6),E(b,10),S.bit_count(),first(S,30)-1,bits(S,30)))
ck(masks[0][:5]==masks[1][:5] and [r[5] for r in masks]==[0,4],'collision')
# Exact local cap size for q3,5.
caps={}
for q in [3,5]:
 good=[a for a in range(1<<q) if all(not apmask(a,q,d) for d in range(1,q))]
 caps[q]=max(a.bit_count() for a in good)
ck(caps=={3:2,5:2},'small caps')
# independent explicit tuple check on every d for three representative products
for a,b,m,n in [(103,3339,9,15),(27,27,9,15),(7,103,6,10),(49,916,6,10)]:
 P=math.lcm(m,n);S={x for x in range(P) if a>>(x%m)&1 and b>>(x%n)&1}
 for d in range(1,P+1):
  explicit={x for x in S if (x+d)%P in S and (x+2*d)%P in S}
  ck(bool(explicit)==bool(apmask(sum(1<<x for x in S),P,-d)),'tuple control')
out={'eligibleFactorCounts':[len(F),len(G)],'normalizedPairsSizeAtLeast9':cnt,'actualMax':maxima,'naiveMax':{d:8 for d in maxima},'witnesses':wits,'fixedStrongWitness':{'A':bits(103,9),'B':bits(3339,15),'S':bits(lift(103,9,45)&lift(3339,15,45),45),'actualD':21,'naiveD':7,'witnessStates':Dcases},'collision':masks,'smallCyclicCaps':caps,'scope':'fixed (9,15) intersecting-period products, not all period45 words or beta3(D)'}
p=Path(__file__).with_name('direct-replay.json');p.write_text(json.dumps(out,indent=2)+'\n','utf8')
print(json.dumps({k:v for k,v in out.items() if k not in ['fixedStrongWitness','witnesses','collision']},indent=2))
