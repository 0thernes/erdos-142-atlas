from pathlib import Path
from fractions import Fraction as Q
from math import comb,isqrt
import hashlib,json,subprocess,sys
p=Path(__file__).resolve().parent;H=lambda b:hashlib.sha256(b).hexdigest()
seen=set()
for line in (p/'MANIFEST.sha256').read_text(encoding='utf8').splitlines():
 h,n=line.split('  ',1);q=(p/n).resolve();assert q.is_relative_to(p) and n not in seen and H(q.read_bytes())==h,n;seen.add(n)
assert seen=={q.relative_to(p).as_posix() for q in p.rglob('*') if q.is_file() and q.name not in {'MANIFEST.sha256','SHA256SUMS'}}
prov=json.loads((p/'source-provenance.json').read_bytes())
for slug,pack in prov.items():
 assert len(pack['source_manifest_sha256'])==64 and pack['verified_original_members']>0
 for name,r in pack['included'].items():assert H((p/slug/name).read_bytes())==r['public_sha256'] and len(r['source_sha256'])==64
links=json.loads((p/'primary'/'primary-links.json').read_bytes())
assert H((p/'primary'/'primary-links.json').read_bytes())==prov['primary']['derived_links']['sha256']
assert len(links['primary_links'])==14 and all(v['url'].startswith(('https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/','https://arxiv.org/pdf/')) and len(v['sha256'])==64 for v in links['primary_links'])
w=p/'primary';data=json.loads((w/'result.json').read_bytes())
assert json.loads(subprocess.check_output([sys.executable,'-B',str(w/'verify.py'),'--compare',str(w/'result.json')],cwd=w))==data
r=json.loads((p/'review'/'result.json').read_bytes());orig=r['primary_replay'].copy();orig['archived_predecessor_members']=orig.pop('pinned_members');orig['archived_primary_source_copies']=orig.pop('primary_source_copies')
assert orig==data and r['primary']==prov['primary']['source_manifest_sha256'] and r['members']==9 and r['private_source_copies']==14 and r['git_source_blobs']==12 and r['independent_uniform_mixed_finite']==476
assert data['interpolation_tensor_cases']==1287 and data['equal_count_pairs']==8533 and data['physical_rows_checked']==65278 and len(data['weighted_basis_controls'])==3 and data['ordered_sunflower_controls']==840 and data['repeated_tuple_controls']==456
prec=json.loads((p/'precision'/'result.json').read_bytes());mu=Q(prec['mu']);rstar=Q(prec['conservative_transfer_rate'])
assert rstar==Q(580518528116805469012,10**21) and mu-rstar==Q(1,10**21)
def upper_sqrt(x,scale):
 z=isqrt(x*scale*scale);return Q(z+(z*z!=x*scale*scale),scale)
def directed(target,end,allow_onehot):
 count=0
 for L in range(1,end+1):
  for k in range(L+1):
   q=comb(L,k);T=target**L*2**(L+k)
   bounds=[Q(q)]
   if q>=3:bounds.append(upper_sqrt(q-2,10**30)+upper_sqrt(2*(q-1),10**30))
   if allow_onehot and k==1 and q>=3:bounds.append(Q(2*q,3))
   assert min(bounds)<T,(L,k)
   count+=1
 return count
assert directed(rstar,24,True)==324 and directed(Q(59,100),16,False)==152
assert Q(25,4)*Q(5,16)**25<rstar**50 and Q(5,16)<rstar**2
assert Q(25,4)*Q(5,16)**17<Q(59,100)**34 and Q(5,16)<Q(59,100)**2
print('PASS exact portable tensor/macro comparisons, 476 directed finite checks, prior review receipt and precision; no external source or Lean replay')
