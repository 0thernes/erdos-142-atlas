import json,itertools,numpy as np
from pathlib import Path
here=Path(__file__).parent
p=here.parent/'Dot-4c-Complete-Histogram-2026-12-25'
S={int(k):np.array(v,dtype=np.int64) for k,v in json.loads((p/'shells.json').read_text())['shells'].items()}
M=15**6
lookup={k:np.zeros(M,dtype=np.bool_) for k in S}
for k,A in S.items():lookup[k][A]=True
def witness(a,b,c):
 for x in S[a]:
  y=S[b];z=2*y-x;valid=(z>=0)&(z<M)&(x!=y)
  iy=np.flatnonzero(valid)
  if len(iy):
   hits=iy[lookup[c][z[iy]]]
   if len(hits):
    i=int(hits[0]);return list(map(int,(x,y[i],z[i])))
 return None
out=[]
for a,b in itertools.combinations(sorted(S),2):
 w1=witness(a,a,b);w2=witness(b,b,a)
 out.append({'pair':[a,b],'AAB':w1,'BBA':w2})
 print(a,b,w1,w2,flush=True)
print('all',all(x['AAB'] and x['BBA'] for x in out))
(here/'result.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
