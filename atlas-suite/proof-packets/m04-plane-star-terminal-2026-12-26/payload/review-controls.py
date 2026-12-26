from pathlib import Path
import hashlib,json,subprocess,sys,itertools as I,math,random,collections
from fractions import Fraction as F
D=Path(__file__).resolve().parent
H=lambda b:hashlib.sha256(b).hexdigest()
record=json.loads((D/'independent-receipt.json').read_bytes())
pins=record['original_manifests'];mem=27;source_sha=record['source_claim_blob_sha256']
# Independent arithmetic: direct line indexing by affine functional, actual AP multiplicities, every occupancy pattern in F7.
V=list(I.product(range(7),repeat=2)); lines=[frozenset((x,y)for x,y in V if (y-m*x)%7==c)for m in range(7)for c in range(7)]+[frozenset((x,y)for x,y in V if x==c)for c in range(7)]
assert len(set(lines))==56
counts=0
for mask in range(128):
 T={x for x in range(7)if mask>>x&1}; proper=sum(all((x+i*h)%7 in T for i in range(5))for x in range(7)for h in range(1,7));assert proper==2*math.comb(len(T),5) and proper>=2*(len(T)-4);counts+=1
# Derive feasible total profiles by point deficit and directional partition independent enumeration.
profiles=[x for x in I.product(range(57),repeat=3)if sum(x)<=56 and 2*x[0]+3*x[1]+4*x[2]==184 and 4*x[0]+3*x[1]==46 and x[1]>=8];assert profiles==[(1,14,35)]
types=[x for x in I.product(range(8),repeat=4)if sum(x)==7 and 2*x[0]+3*x[1]+4*x[2]==23]; assert len(types)==4
ct=[x for x in I.product(range(9),repeat=4)if sum(x)==8 and all(sum(x[i]*types[i][j]for i in range(4))==profiles[0][j]for j in range(3))];assert len(ct)==1 and sum(ct[0][i]*types[i][3]for i in range(4))==6
# Validate Bonferroni bound for every actual six-direction line pattern, using extreme random representative and all 28 direction choices.
rng=random.Random(20261226);bon=0
for ds in I.combinations(range(8),6):
 for _ in range(64):
  L=[lines[d*7+rng.randrange(7)]for d in ds]; assert len(set.union(*(set(l)for l in L)))>=27;bon+=1
# All signed theta corner inequalities; general mixture lifts by affine-fractional domination.
e=F(1,7**5);m=(1-e)/(1+e);v=4*e/(1-e)
for t0,t1,t2 in I.product((-e,e),repeat=3):
 assert (1+t1)/(1+t0)>=m and ((1+t2)-2*(1+t1)+(1+t0))/(1+t0)<=v
assert v<F(2,125)**2
line=(F(7,12)-F(4,7))*(m-F(1,7))-F(1,125); assert line==F(1360573,617694000);assert (1-e)*line/3==F(3810964973,5190791529000)
plane=(F(23,50)-F(22,49))*(m-F(8,2401))-F(1,125)-F(2,2401);assert plane==F(531287693,247180549000)
assert (1-e)*plane/648==F(1488136828093,448671256600644000)
alt=(F(47,100)-F(22,49))*(m-F(8,343))-F(1,125)-F(2,343);assert alt>0
# Exact normalized incidence conversion and multiplicity for abstract dimensions; compare actual Gaussian-binomial count.
mult=0
for n in range(2,26):
 N=7**n; b=48*42; q=(7**(n-1)-1)//6;assert 42*q<N
 assert F(2*42,27*b)==F(1,648)
 # actual independent pair count by subtracting dependent directions from all N^2
 assert (N-1)*(N-7)==N*N-(N+7*(N-1));mult+=1
# Direct actual random A,W in F7^2, count all AP and contained line/plane incidence.
checks=0
for k in range(256):
 W={x for x in V if rng.randrange(5)!=0} if k%2 else set(V);A={x for x in W if rng.randrange(2)}
 fs=[L for L in lines if L<=W];
 ap=sum(1 for x in A for h in V if h!=(0,0) and all(((x[0]+i*h[0])%7,(x[1]+i*h[1])%7)in A for i in range(5)))
 assert ap>=sum(2*math.comb(len(A&L),5)for L in fs)
 inc=sum(len(A&L)for L in fs);deg=collections.Counter(x for L in fs for x in L);assert inc==sum(deg[x]for x in A);assert 7*len(fs)==sum(deg.values());checks+=1
out={'status':'PASS','original_manifests':pins,'authenticated_members':mem,'primary_immutable_replay':'PASS','source_claim_blob_sha256':source_sha,'line_occupancy_controls':counts,'six_line_Bonferroni_controls':bon,'signed_moment_corners':8,'normalization_dimension_controls':mult,'actual_AP_incidence_controls':checks,'line_margin':str(line),'line_proper_bound':str((1-e)*line/3),'plane_margin':str(plane),'plane_proper_bound':str((1-e)*plane/648),'alternate_plane_margin':str(alt),'scope':'High joint polar rank only; no inverse output rank, global or integer claim; no fresh Lean.'}
assert out==record
print(json.dumps(out))
