from pathlib import Path
import json,itertools,random,math
def decode(v,bases):
 out=[]
 for b in reversed(bases):v,d=divmod(v,b);out.append(d)
 assert v==0
 return tuple(reversed(out))
def enc(ds,bases):
 v=0
 for x,b in zip(ds,bases):v=v*b+x
 return v
def apfree(A):
 S=set(A)
 return not any(2*y-x in S for x in S for y in S if x<y)
R3={}
for N in range(1,13):
 R3[N]=max(len(A) for k in range(N+1) for A in itertools.combinations(range(N),k) if apfree(A))
# True one-pass graph paths, with possibly multiple paths per accepted word.
# State set width s and digit labels.
rng=random.Random(159160)
nfagraphs=0;apfree_cases=0;block_checks=0;multi_paths=0
for bases in ((2,2,2),(2,3,2),(3,2,2),(2,2,3)):
 for _ in range(1500):
  s=3
  edges=[{(a,d,b) for a,d,b in itertools.product(range(s),range(B),range(s)) if rng.random()<.19} for B in bases]
  states={0};paths={(0,())}
  for es in edges:
   paths={(b,ds+(d,)) for a,ds in paths for aa,d,b in es if aa==a}
  accepted={enc(ds,bases) for b,ds in paths if b in (0,1)}
  n=sum(1 for b,ds in paths if b in (0,1))
  multi_paths+=n>len(accepted)
  nfagraphs+=1
  if not apfree(accepted):continue
  apfree_cases+=1
  # Need reachable entry and co-reachable exit; calculate independently.
  reach=[{0}]
  for es in edges:reach.append({b for a,d,b in es if a in reach[-1]})
  co=[set() for _ in range(len(bases)+1)];co[-1]={0,1}
  for i in range(len(bases)-1,-1,-1):co[i]={a for a,d,b in edges[i] if b in co[i+1]}
  for i in range(len(bases)):
   for j in range(i+1,len(bases)+1):
    Q=math.prod(bases[i:j])
    for a in reach[i]:
     pp={(a,())}
     for es in edges[i:j]:pp={(b,ds+(d,)) for aa,ds in pp for a1,d,b in es if aa==a1}
     for b in co[j]:
      words={enc(ds,bases[i:j]) for bb,ds in pp if bb==b}
      assert apfree(words) and len(words)<=R3[Q]
      block_checks+=1
# Periodic no-short-AP suffix bridge exact examples.
periodic=0;suffix_checks=0
for bases in ((2,2,2),(2,3,2),(3,3),(2,2,3)):
 P0=math.prod(bases)
 for D in range(1,P0):
  Q=1
  for b in reversed(bases):
   if Q*b>2*D+1:break
   Q*=b
  for mask in range(1,1<<P0):
   A={x for x in range(P0) if mask>>x&1}
   if any((x+d)%P0 in A and (x+2*d)%P0 in A for x in A for d in range(1,D+1)):continue
   periodic+=1
   for prefix in range(P0//Q):
    S={x-prefix*Q for x in A if prefix*Q<=x<(prefix+1)*Q}
    assert apfree(S)
    suffix_checks+=1
# Integral greedy block accounting (abstract log weights).
greedy=0
for ns in itertools.product(range(1,6),repeat=5):
 X=sum(ns)
 for T in range(max(ns),X+1):
  blocks=[];cur=0
  for z in ns:
   cur+=z
   if cur>=T:blocks.append(cur);cur=0
  assert cur<T and all(T<=v<=2*T for v in blocks)
  assert X==sum(blocks)+cur
  if T*4<=X:assert 4*T*len(blocks)>=X and len(blocks)>=1
  greedy+=1
out={'r3_small_exact':R3,'nfa_graph_cases':nfagraphs,'accepted_apfree_cases':apfree_cases,'multiple_terminal_state_path_cases':multi_paths,'distinct_block_checks':block_checks,'periodic_admissible_cases':periodic,'fixed_prefix_suffix_checks':suffix_checks,'greedy_block_controls':greedy}
expected=json.loads((Path(__file__).resolve().parent/"result.json").read_text(encoding="utf8"))
assert json.loads(json.dumps(out))=={k:expected[k] for k in out}
print(json.dumps({"status":"PASS",**out},indent=2))
