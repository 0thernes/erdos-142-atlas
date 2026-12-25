"""Independent certificate checker: recomputes literal modular AP supports;
proves refutation by local checks in topological order, not SAT/search.
Malformed certificates are errors, never successful via disabled asserts."""
import gzip,json,glob,hashlib,copy,math

def require(cond,where):
 if not cond:raise ValueError(where)

def verify(q):
 n=q['n']; k=q['upper']; e=[]
 require(type(n) is int and 5<=n<=100 and type(k) is int and 0<k<n,'domain')
 # Distinct support iff additive order of d >= 5. Recompute via gcd.
 e=sorted({tuple(sorted((a+j*d)%n for j in range(5))) for a in range(n) for d in range(1,n) if n//math.gcd(d,n)>=5})
 w=q['witness']; W=set(w);require(len(w)==len(W)==k and all(type(x) is int and 0<=x<n for x in w),'witness cardinality')
 require(all(not set(F)<=W for F in e),'witness contains AP')
 nodes=q['nodes']; full=(1<<len(e))-1; parsed=[]; kinds={}
 for nid,(hs,b,r) in enumerate(nodes):
  s=int(hs,16);require(0<s<=full and type(b) is int and 0<=b<n,'state')
  kind=r[0];kinds[kind]=kinds.get(kind,0)+1
  if kind=='zero': require(len(r)==1 and b==0,'zero-budget leaf')
  elif kind=='pack':
   require(len(r)==2 and len(r[1])>b,'packing insufficient'); U=set()
   for i in r[1]:
    require(type(i) is int and 0<=i<len(e) and (s>>i)&1,'packing edge invalid')
    F=set(e[i]);require(not F&U,'packing not disjoint');U|=F
  elif kind=='branch':
   require(len(r)==3 and b>0,'branch shape');i=r[1];cs=r[2]
   require(type(i) is int and 0<=i<len(e) and (s>>i)&1 and len(cs)==5,'branch edge invalid')
   for x,c in zip(e[i],cs):
    require(type(c) is int and 0<=c<nid,'child order')
    # Independently remove all hit edges using literal endpoint tests.
    next_s=sum(1<<j for j,F in enumerate(e) if ((s>>j)&1) and x not in F)
    require(parsed[c]==(next_s,b-1),'child state mismatch')
  else:raise ValueError('unknown node')
  parsed.append((s,b))
 require(type(q['root']) is int and 0<=q['root']<len(nodes),'root index')
 require(parsed[q['root']]==(full,n-k-1),'wrong root')
 return {'n':n,'exact':k,'edges':len(e),'nodes':len(nodes),'kinds':kinds}

results=[]; negative=[]
for fn in sorted(glob.glob('proof-n*.json.gz')):
 q=json.load(gzip.open(fn,'rt',encoding='utf8')); z=verify(q);z['sha256']=hashlib.sha256(open(fn,'rb').read()).hexdigest();results.append(z);print(z,flush=True)
 # Each changed bound must be rejected: root and witness no longer match.
 q['upper']-=1
 try:verify(q)
 except ValueError:negative.append({'n':q['n'],'control':'false smaller bound rejected'})
 else:raise RuntimeError('bad certificate accepted')
json.dump({'results':results,'negative_controls':negative},open('proof-check-results.json','w'),indent=2)
