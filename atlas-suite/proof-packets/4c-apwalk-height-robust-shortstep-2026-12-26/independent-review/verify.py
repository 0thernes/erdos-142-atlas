from pathlib import Path
from fractions import Fraction as F
import json,hashlib,subprocess,sys,tempfile,shutil,itertools
BASE=Path(__file__).resolve().parent.parent
P=Path(__file__).resolve().parent
PINS={
'Dot-4c-APWalk-Height-2026-12-26':'0c34c98b1c6a3285d27d2ff0985b6e2d4567379ae32c7d6d49e2f69f41c01d59',
'Dot-4c-APWalk-RobustDeletion-2026-12-26':'9de495f77670c1b7a31850a22c8c4ba27ba1e3498fd67f2c6f50be496403eca4',
'Dot-4c-ShortStepHeight-2026-12-26':'faa6c98d88944ba553dca1606a37c9203dec8df39f31b804cb0c00fe9f58d44e'}
def h(p):return hashlib.sha256(p.read_bytes()).hexdigest()
orig=[]
for n,pin in PINS.items():
 folder={'Dot-4c-APWalk-Height-2026-12-26':'height','Dot-4c-APWalk-RobustDeletion-2026-12-26':'robust-deletion','Dot-4c-ShortStepHeight-2026-12-26':'short-step'}[n]
 src=BASE/folder
 assert h(src/'source-SHA256SUMS')==pin
 provenance=next(x for x in json.loads((BASE/'source-provenance.json').read_text()) if x['staged_subdir']==folder)
 changes={x['file']:x for x in provenance['changed']}
 normalization=BASE/'public-normalization.json'
 public_changes={x['file']:x for x in json.loads(normalization.read_text())['changes']} if normalization.is_file() else {}
 for l in (src/'source-SHA256SUMS').read_text().splitlines():
  dig,name=l.split('  ',1)
  if name in changes:
   assert changes[name]['original_sha256']==dig
   dig=changes[name]['staged_sha256']
  public_file=folder+'/'+name
  if public_file in public_changes:
   assert public_changes[public_file]['reviewed_packet_sha256']==dig
   dig=public_changes[public_file]['public_sha256']
  assert h(src/name)==dig
 with tempfile.TemporaryDirectory() as td:
  q=Path(td);shutil.copy2(src/'verify.py',q/'verify.py');shutil.copy2(src/'result.json',q/'result-original.json')
  subprocess.run([sys.executable,'-B',str(q/'verify.py')],check=True,capture_output=True)
  assert json.loads((q/'result.json').read_text())==json.loads((q/'result-original.json').read_text())
 orig.append({'packet':n,'manifest':pin,'members':3,'copied_replay':'PASS'})
# Independent guard endpoint checks on all B,m,kappa in these finite ranges.
controls=0;budgets=0
for B in range(128,1025,8):
 H=3*B//4-2;J=3*B//4-1
 for m in range(1,B//128+1):
  q=m-1
  assert 4*m<=F(B,32)
  for r in range(B//128):
   kappa=r+1;L=2*r+1
   assert J//2>=L and J//2+r<=J-L
   assert B*(F(3*B,8)-1-3*r)-H>=F(B*B,4)
   assert 9*kappa*kappa*B*B<=F(B**4,32)
   assert F(B**2,16)<=(F(11*B,32)-1)**2-(F(3*B,16)+1)**2
   for y in (L,J-L):
    for x in (0,4*m-2,H-4*m+2,H):
     assert x%2==0
     for k in (0,2*r):
      for j in (0,2*q):
       d=k*B+B//2+2*j
       a,b=divmod(B*y+x-d,B),divmod(B*y+x+d,B)
       for Y,X in (a,b):
        assert 0<=Y<=J and 0<=X<=H and X%2==0
        assert abs(F(X)-F(H,2))<=F(3*B,16)+1
       assert d<=2*kappa*B
       controls+=1
   budgets+=1
# All small subsets with short-step height quadratic. Also exact periodic
# trap classifier vs brute enumeration of closed nonterminal sets.
cases=0;aps=0;periodic=0;traps=0;finite=0
for N in range(1,10):
 for mask in range(1,1<<N):
  A=[x for x in range(N) if mask>>x&1];S=set(A)
  for D in range(1,N+1):
   H=(N-1)**2;c=F(H+1,(D+1)**2)
   # Integer heights from three distinct profiles. Filter eligible inputs.
   for hh in (lambda x:x*x,lambda x:(N-1-x)**2,lambda x:0):
    vals={x:hh(x) for x in A};H1=max(vals.values());c1=F(H1+1,(D+1)**2)
    ap=[(x,y,2*y-x,y-x) for y in A for x in A if x<y and 2*y-x in S]
    if any(vals[x]+vals[z]-2*vals[y]<=0 for x,y,z,d in ap if d<=D):continue
    g={x:int(3*(vals[x]+c1*x*x)) for x in A}
    assert max(g.values())-min(g.values())<=3*H1+3*c1*(N-1)**2
    for x,y,z,d in ap:
     assert g[x]+g[z]-2*g[y]>0
     aps+=1
    cases+=1
for p in range(2,9):
 for D in range(1,p):
  for mask in range(1,1<<p):
   S={x for x in range(p) if mask>>x&1}
   choices={x:[((x-d)%p,(x+d)%p) for d in range(1,D+1) if (x-d)%p in S and (x+d)%p in S] for x in S}
   T=set(S);rank={};step=0
   while True:
    n={x for x in T if any(a in T and b in T for a,b in choices[x])}
    if n==T:break
    for x in T-n:rank[x]=step
    step+=1;T=n
   brute=False
   for size in range(1,len(S)+1):
    for xs in itertools.combinations(S,size):
     U=set(xs)
     if all(any(a in U and b in U for a,b in choices[x]) for x in U):brute=True;break
    if brute:break
   assert bool(T)==brute
   if not T:
    # For every choice, at least one endpoint has strictly smaller rank.
    for x in S:
     for a,b in choices[x]:assert min(rank[a],rank[b])<rank[x]
    finite+=1
   else:traps+=1
   periodic+=1
# Explicit directed cycle with exit and absorbing closed trap.
assert 2 in {(1-1)%8,(1+1)%8} and 1 in {(2-1)%8,(2+1)%8}
# A={0,1,2,3} p=8 D=1: 1->2->1 possible; terminal 0,3.
# Full p=2 D=1 has coincident endpoint, both inside trap.
assert (0-1)%2==(0+1)%2==1
out={'schema':'apwalk-independent-review-v1','originals':orig,'robust_boundary_endpoint_controls':controls,'robust_parameter_budget_controls':budgets,'short_step_profile_cases':cases,'short_step_full_actual_AP_controls':aps,'periodic_trap_bruteforce_cases':periodic,'periodic_trap_present':traps,'periodic_finite_lifetime_cases':finite,'status':'PASS','scope':'finite controls plus separate mathematical proofs; no Lean or global 4c result'}
(P/'result.json').write_bytes((json.dumps(out,indent=2)+'\n').encode())
print(json.dumps(out,indent=2))
