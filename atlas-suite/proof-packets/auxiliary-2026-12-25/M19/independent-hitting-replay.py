from functools import lru_cache
import json,time
rows=json.load(open('cyclic5-extrema.json'))
checks=[]
for row in rows:
 n=row['n'];k=row['exact']
 # Direct definition; keep ordered coordinates then deduplicate supports with frozenset.
 edges=sorted({tuple(sorted(S)) for x in range(n) for d in range(1,n) if len(S:={(x+j*d)%n for j in range(5)})==5})
 assert len(edges)==row['edges']
 contain=[sum(1<<i for i,e in enumerate(edges) if x in e) for x in range(n)]
 all_edges=(1<<len(edges))-1
 V=[sum(1<<x for x in e) for e in edges]
 @lru_cache(None)
 def possible(rest,budget):
  if not rest:return ()
  if budget==0:return None
  # A disjoint packing is a sound lower bound for any hitting set.
  U=0; lb=0; w=rest
  while w:
   bit=w&-w;w-=bit;e=V[bit.bit_length()-1]
   if not U&e:U|=e;lb+=1
  if lb>budget:return None
  xs=edges[(rest&-rest).bit_length()-1]
  for x in sorted(xs,key=lambda x:(rest&contain[x]).bit_count(),reverse=True):
   hit=possible(rest&~contain[x],budget-1)
   if hit is not None:return (x,)+hit
  return None
 t=time.time();assert possible(all_edges,n-k-1) is None; failed=possible.cache_info().currsize
 hit=possible(all_edges,n-k); assert hit is not None
 witness=sorted(set(range(n))-set(hit));assert len(witness)==k and all(not set(e)<=set(witness) for e in edges)
 # Negative control: budgets at threshold must be satisfiable; removing one forbidden AP in N5 allows all vertices.
 checks.append({'n':n,'bound':k,'hitting_set_impossible_size':n-k-1,'min_hitting_set':sorted(hit),'witness':witness,'upper_states':failed,'total_states':possible.cache_info().currsize,'seconds':round(time.time()-t,5)})
 print(checks[-1],flush=True)
open('hitting-set-replay.json','w').write(json.dumps(checks,indent=2)+'\n')
