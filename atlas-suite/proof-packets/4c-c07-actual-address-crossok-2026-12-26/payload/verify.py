from pathlib import Path
from fractions import Fraction as F
from random import Random
from hashlib import sha256
from collections import Counter
import json,sys
P=Path(__file__).parent;h=lambda p:sha256(p.read_bytes()).hexdigest()
if '--preseal' not in sys.argv:
 for row in (P/'MANIFEST.sha256').read_text().splitlines():
  digest,n=row.split('  ');assert h(P/n)==digest
prov=json.loads((P/'source-provenance.json').read_bytes());rec=json.loads((P/'aggregate-receipts.json').read_bytes())
assert len(prov['private_manifests_reverified'])==8
for r in prov['private_manifests_reverified']:
 assert len(r['manifest_sha256'])==64 and r['verified_members']>0
a=rec['actual_source_review'];r=rec['routing_review'];c=rec['actual_cross_review']
assert a['actual_source_addresses']==8817==a['ordinary_addresses']+a['plateau_addresses']==a['previous_actual_address_overlap']+a['new_actual_address_coverage']
assert a['final_named_reports']==487==a['final_axiom_free']+a['final_standard_propext_quot']
assert a['final_named_reports']+a['pilot_named_reports']-a['overlap_pilot_named_reports']==493
assert r['total_reports']==1320==r['unique_reports']+r['duplicate_namespace_bodies']
assert r['shards']==301==37*8+5 and r['arithmetic_rows']==71430 and r['endpoint_route_checks']==142860==2*r['arithmetic_rows']
assert c['shards']==301 and c['unique_actual_address_pair_j_keys']==c['independent_integer_cross_checks']==71430 and c['positive_widths']==142860
names={}
for x in prov['actual_cross_concluding_module_receipts']:
 assert len(x['source'])==len(x['log'])==len(x['olean'])==64
 for key,z in x['axioms'].items():assert key not in names and z==['propext','Quot.sound'];names[key]=z
assert len(names)==5 and 'C07HighActualEndpointJoinUnified.actual_cross' in names
# Synthetic data are constructed here, not copied from an actual C07 profile.
rng=Random(241);checks=Counter()
def num(c,j):
 l,w,lo,hi=c;return w*lo+(hi-lo)*(j-l)
def cross(a,c,j,e):return abs(num(c,j)*a[1]-num(a,j)*c[1])<=e*a[1]*c[1]
def get(seq,i):return seq[i] if isinstance(i,int) and 0<=i<len(seq) else None
def bind_tables(src,tableids,tables):
 if any(i<0 or i>=len(tables) for i in tableids):return None
 t=[tables[i] for i in tableids]
 if any(src.get(a)!=v for group in t for a,v in group):return None
 return t
def linescheck(T,L,loc):
 if T is None or len(L)!=len(loc):return False
 for z,(i,j) in zip(L,loc):
  t=get(T,i)
  if t is None or get(t,j)!=z:return False
 return True
def rowscheck(L,K,route):
 if len(K)!=len(route):return False
 return all(get(L,i)==row[0] and get(L,j)==row[1] for row,(i,j) in zip(K,route))
for trial in range(100):
 tables=[];src={}
 for g in range(4):
  table=[]
  for i in range(5):
   addr=1000+5*g+i;v=(rng.randrange(-10,11),rng.randrange(1,11),rng.randrange(-30,31),rng.randrange(-30,31))
   src[addr]=v;table.append((addr,v))
  tables.append(table)
 ids=list(range(4));rng.shuffle(ids);T=bind_tables(src,ids,tables);assert T is not None
 loc=list((i,j) for i in range(4) for j in range(5));rng.shuffle(loc);loc=loc[:12]
 L=[T[i][j] for i,j in loc];assert linescheck(T,L,loc);checks['source_line_routes']+=len(L)
 K=[];route=[]
 for _ in range(80):
  i,j=rng.randrange(12),rng.randrange(12);a,c=L[i],L[j];x=rng.randrange(-25,26)
  av,cv=a[1],c[1];delta=abs(num(cv,x)*av[1]-num(av,x)*cv[1]);den=av[1]*cv[1];eps=(delta+den-1)//den
  assert cross(av,cv,x,eps) and not cross(av,cv,x,eps-1)
  assert abs(F(num(cv,x),cv[1])-F(num(av,x),av[1]))<=eps
  K.append((a,c,x,eps));route.append((i,j));checks['integer_inequalities']+=1;checks['rational_equivalences']+=1;checks['tight_budget_controls']+=1
 assert rowscheck(L,K,route)
 for a,c,j,e in K:
  assert src[a[0]]==a[1] and src[c[0]]==c[1] and cross(src[a[0]],src[c[0]],j,e);checks['transported_rows']+=1
 # Generic negative routing: truncated, surplus, out-of-range, wrong value, wrong endpoint.
 assert not linescheck(T,L,loc[:-1]) and not linescheck(T,L,loc+[loc[0]])
 assert not linescheck(T,L,[(-1,0)]+loc[1:]) and not linescheck(T,L,[(4,0)]+loc[1:])
 assert not linescheck(T,L,[(0,5)]+loc[1:])
 z=L[0];bad=(z[0],(z[1][0],z[1][1],z[1][2],z[1][3]+1))
 assert not linescheck(T,[bad]+L[1:],loc)
 assert not rowscheck(L,K,route[:-1]) and not rowscheck(L,K,route+[route[0]])
 assert not rowscheck(L,K,[(12,route[0][1])]+route[1:])
 assert not rowscheck(L,K,[((route[0][0]+1)%12,route[0][1])]+route[1:])
 assert bind_tables(src,[0,4],tables) is None
 corrupt=dict(src);a,v=tables[0][0];corrupt[a]=(v[0],v[1],v[2]+1,v[3])
 assert bind_tables(corrupt,ids,tables) is None
 checks['negative_route_controls']+=12
# Zero width illustrates why integer substitution is distinct from division.
z=(0,0,2,2);assert cross(z,z,1,0)
try:F(num(z,1),z[1]);raise AssertionError('division by zero accepted')
except ZeroDivisionError:checks['width_negative_control']+=1
out=dict(status='PASS',synthetic_controls=checks,aggregate_counts='Verified arithmetic identities and five exact final named report fingerprints; actual proof replay is historical only')
if '--preseal' not in sys.argv:assert out==json.loads((P/'synthetic-result.json').read_bytes())
print(json.dumps(out,indent=2))
