from pathlib import Path
from fractions import Fraction as Q
from itertools import product
import hashlib,json,math,random
P=Path(__file__).resolve().parent
h=lambda b:hashlib.sha256(b).hexdigest()
seen=set()
for line in (P/'MANIFEST.sha256').read_text(encoding='ascii').splitlines():
 z,f=line.split('  ',1);q=(P/f).resolve();assert q.is_relative_to(P) and f not in seen and h(q.read_bytes())==z;seen.add(f)
assert seen=={q.relative_to(P).as_posix()for q in P.rglob('*')if q.is_file()and q.name not in {'MANIFEST.sha256','SHA256SUMS'}}
original=json.loads((P/'source-fingerprints.json').read_bytes());review=json.loads((P/'independent-receipt.json').read_bytes());prov=json.loads((P/'source-provenance.json').read_bytes())
assert review['original_replay']==original and review['source_manifest']==prov['primary_manifest_sha256']
assert len(original['gu_source_hashes'])==3 and len(original['v65_source_hashes'])==5
assert all(len(v)==64 for v in list(original['gu_source_hashes'].values())+list(original['v65_source_hashes'].values()))
assert original['local_prefix_compile_exit_archived']==0 and original['actual_angle_affine_controls']==1925
assert review['additional_hvol_source_sha']=='49dcd15a4119b6e7e2098be85a4f8d0a020794f90e009553b8ad897e56aceb6c'
# Both actual affine iteration formulas (different real shift constants).
maps=0
for c,offset in ((Q(4,5),Q(0)),(Q(1,2),Q(1,10))):
 for j in range(-157,158):
  x=Q(j,157);z=x
  for k in range(10):
   m=(-2)**k;b=c*(1-m)/3
   assert (z+offset)%1==(m*x+b+offset)%1
   z=c-2*z;maps+=1
# Exact carry and square identities on several cyclic rational grids,
# including even denominator torsion repeated endpoint pairs.
carry={-1:0,0:0,1:0};repeat=0
for q in (7,8,13,16,31,32,53):
 for x,y in product(range(q),repeat=2):
  z=(2*y-x)%q;X,Y,Z=Q(x,q),Q(y,q),Q(z,q)
  t=X+Z-2*Y;assert t in (-1,0,1)
  d=X*X+Z*Z-2*Y*Y
  assert d==(X-Z)**2/2+2*Y*t+t*t/2
  if t==0:assert d==2*(Y-X)**2 and d>=0
  if t==1:assert d>=Q(1,2)
  assert abs(d)<=2
  if x==z and x!=y:repeat+=1
  carry[int(t)]+=1
# Haar arc inverse exact interval lengths, including negative maps and
# torsion at the central inverse locations. Positive m -> each lifted
# period interval contributes 2r/m; sign does not change symmetric arc.
arc=0
for m,q in product(range(1,129),range(3,32)):
 r=Q(1,q); intervals=[]
 for j in range(m):
  l=Q(j,m);u=Q(j+1,m);intervals.extend(((l,l+r/m),(u-r/m,u)))
 assert sum(b-a for a,b in intervals)==2*r
 for a,b in intervals:
  x=(a+b)/2;assert min((m*x)%1,(-m*x)%1)<r
 assert all(min((m*Q(j,m))%1,(-m*Q(j,m))%1)==0 for j in range(m));arc+=1
# Lexicographic dominance with arbitrary later signed terms and all
# earlier nonnegative terms (not proof based on actual source sampling).
tail=0;rng=random.Random(65)
for D in range(1,20):
 for _ in range(1000):
  eta=Q(1,rng.randrange(2,50));rho=eta/16;assert 2*rho/(1-rho)<eta/2
  j=rng.randrange(D);v=[Q(rng.randrange(0,33),16)for i in range(j)]+[eta]+[Q(rng.randrange(-32,33),16)for i in range(D-j-1)]
  d=sum(rho**i*x for i,x in enumerate(v));assert d>eta*rho**(D-1)/2;tail+=1
# Exact score-bin/AP expectation arithmetic; multiplicative product
# dimension exponent expressed using rational Delta roots.
prob=0
for D,j,w,C in product((1,2,3,4),(1,2,4),(Q(1,3),Q(3,5)),(1,2,5)):
 # Choose Delta=t^2, t=(w/C)*q^{-2}, and N=q^(2Dj)/2 when integer.
 # Instead exact choose N=q^(Dj)/2, t=q^-1*(w/C)^{1/D} not rational
 # for general D. Use w/C = h^D with rational h; exact equivalent:
 # (C * Delta^(D/2)/w)^j <= 1/(2N).
 for q in (2,4,6):
  h0=w/C;w0=C*h0**D;assert 0<w0<1
  delta=(h0/q)**2;N=q**(D*j)//2
  assert q**(D*j)==2*N
  ratio=N*(C*Q(h0/q)**D/w0)**j
  assert ratio==Q(1,2);prob+=1

for k,v in {'both_affine_composition_controls':maps,'carry_identity_controls':{str(k):v for k,v in carry.items()},'repeated_endpoint_nontrivial_torsion_cases':repeat,'inverse_arc_measure_controls':arc,'lexical_tail_controls':tail,'expectation_exponent_controls':prob}.items():assert review[k]==v
mu=Q(580518528116805469013,10**21);r=mu-Q(1,10**21);c=Q(25053318842698252,10**16)
L=Q(543833560839667094753659,10**24);B=Q(693147180559945309417232,10**24)
s=lambda x:sum(x**i/math.factorial(i)for i in range(21))
assert 1/r<s(L) and s(B)+B**21*Q(22,21*math.factorial(21))<2
assert c*c-8*L/B==Q(original['coefficient_square_margin'])>0
print('PASS own exact controls, strict binary-loss conversion and archived receipt metadata; no fresh source or Lean replay.')
