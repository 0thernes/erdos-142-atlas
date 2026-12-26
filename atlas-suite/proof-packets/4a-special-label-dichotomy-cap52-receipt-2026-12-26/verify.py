from pathlib import Path
from itertools import product
import hashlib,json,sys,subprocess,tempfile
P=Path(__file__).resolve().parent;H=lambda b:hashlib.sha256(b).hexdigest()
seen=set()
for line in (P/'MANIFEST.sha256').read_text(encoding='ascii').splitlines():
 h,n=line.split('  ',1);q=(P/n).resolve();assert q.is_relative_to(P)and n not in seen and H(q.read_bytes())==h;seen.add(n)
assert seen=={f.relative_to(P).as_posix()for f in P.rglob('*')if f.is_file()and f.name not in {'MANIFEST.sha256','SHA256SUMS'}}
z=json.loads((P/'source-provenance.json').read_bytes())
assert H((P/'paper.tex').read_bytes())==z['combined_paper']['sha256'] and H((P/'paper.pdf').read_bytes())==z['combined_paper']['pdf_sha256']
assert not z['private_artifacts_included'] and all(not (P/f).exists()for f in z['private_artifact_digests'])
for obj in z['packets'].values():
 assert len(obj['source_manifest_sha256'])==64
 for n,v in obj['public_copies'].items():assert H((P/n).read_bytes())==v['sha256']
read=lambda x:json.loads((P/x).read_bytes())
a=read('label-primary-receipt.json');b=read('label-review-receipt.json');c=read('cap-review-receipt.json');d=read('cap-primary-cnf-receipt.json')
assert a['T']==b['T']==74 and a['V']==b['V']==c['V']==d['V']==88
assert a['T_rank']==b['rank_T']==66 and a['V_rank']==b['rank_V']==81 and b['restriction_rank']==7
assert b['label_space_count']==3**8 and b['extendable_count']==3**7 and b['nonextendable_count']==3**8-3**7
assert c['cap_size']==d['cap_witness']==52 and c['variables']==d['cnf_variables']==2626 and c['clauses']==d['cnf_clauses']==5321 and c['proper_lines']==d['lines']==280
assert 'additions=51879' in c['RUP'] and 'ignored_deletions=50138' in c['RUP'] and c['mutation_controls']['removed_threshold']=='RUP failed 15'
# Synthetic codimension-one dichotomy: fourteen nonzero scalar multiples of one linear form,
# not the source basis or actual compatibility rows.
forms=[tuple((k*(i+1))%3 for i in range(8))for k in [1,2]*7]
good=bad=0
for x in product(range(3),repeat=8):
 flags=[sum(a*b for a,b in zip(x,row))%3==0 for row in forms]
 assert all(flags)or not any(flags)
 if all(flags):good+=1
 else:bad+=1
assert good==2187 and bad==4374
def sid(n,h,i,j):return n+sum(min(k,h)for k in range(1,i))+j
def thresholds(n,h):
 out=[]
 for i in range(1,n+1):
  for j in range(1,min(i,h)+1):
   q=sid(n,h,i,j);out.append([i,q]if j==1 else [i,-sid(n,h,i-1,j-1),q])
   if j<i:out.append([-sid(n,h,i-1,j),q])
 out.append([-sid(n,h,n,h)]);return out
def unit(cs,a):
 a=a.copy()
 while True:
  new=False
  for c in cs:
   if any(a.get(abs(l))==(l>0)for l in c):continue
   u=[l for l in c if abs(l)not in a]
   if not u:return False
   if len(u)==1:a[abs(u[0])]=u[0]>0;new=True
  if not new:return True
controls=0
for n in range(1,9):
 for h in range(1,n+1):
  C=thresholds(n,h)
  for keep in product((False,True),repeat=n):
   a={i+1:v for i,v in enumerate(keep)};ok=sum(not v for v in keep)<h
   assert unit(C,a)==ok
   if ok:
    for i in range(1,n+1):
     for j in range(1,min(i,h)+1):a[sid(n,h,i,j)]=sum(not v for v in keep[:i])>=j
    assert all(any(a[abs(l)]==(l>0)for l in row)for row in C)
   controls+=1
assert controls==3586
with tempfile.TemporaryDirectory() as td:
 t=Path(td);exe=t/'generic-rup-checker.exe'
 subprocess.run(['rustc','-O',str(P/'generic-rup-checker.rs'),'-o',str(exe)],check=True)
 cnf=t/'a.cnf';pr=t/'a.drup'
 tests=[
 ('bad_empty','p cnf 1 1\n1 0\n','0\n',False),
 ('bad_unit','p cnf 2 1\n1 0\n','2 0\n0\n',False),
 ('missing_empty','p cnf 1 2\n1 0\n-1 0\n','1 0\n',False),
 ('out_of_bounds','p cnf 1 2\n1 0\n-1 0\n','2 0\n0\n',False),
 ('deletion','p cnf 1 1\n1 0\n','d 1 0\n0\n',False),
 ('trailing_after_empty','p cnf 1 2\n1 0\n-1 0\n','0\n1 0\n',False),
 ('malformed','p cnf 1 2\n1 0\n-1 0\n','1\n0\n',False),
 ('valid','p cnf 1 2\n1 0\n-1 0\n','0\n',True),
 ('valid_nontrivial','p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n','1 0\n0\n',True)]
 for name,c,q,ok in tests:
  cnf.write_text(c);pr.write_text(q);r=subprocess.run([str(exe),str(cnf),str(pr)],capture_output=True,text=True)
  assert (r.returncode==0)==ok,(name,r.stderr)
print('PASS 6561 synthetic label-hyperplane cases, 3586 threshold controls, 9 synthetic RUP controls; historical exact source-bound receipts only; no private source replay or Lean')