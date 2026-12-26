from fractions import Fraction as F
from pathlib import Path
import json,hashlib,math,numpy as np
P=Path(__file__).parent;src=P/'lower-cert.json';sha=hashlib.sha256(src.read_bytes()).hexdigest();assert sha=='9b773016f1684ee8f4f226c6607d028fab7c1b81c32e13a44572e9bf6a30d89c'
c=json.loads(src.read_text());imin,imax,S=c['state_grid'];R=c['refinement'];N=c['all_state_cells'];L=F(imin,S);U=F(imax,S);dx=(U-L)/N;g=F(c['g']);tau=F(c['tau']);assert tau==F(1,2)
B=list(map(F,c['B']));W=c['W'];ll=list(map(F,c['l']));assert len(B)==imax-imin+1 and len(W)==len(ll)==N and min(W)>0 and min(ll)>=0
lip=max(abs(b-a)*S for a,b in zip(B,B[1:]));E=F(3,2)*dx/(1-abs(g));eps=lip*E/3
checks=0
for i in range(imin,imax+1):
 for j in range(i,imax+1):
  k=-i-j
  if j<=k<=imax and k>=imin:
   assert B[i-imin]+B[j-imin]+B[k-imin]<=1+tau;checks+=1
Psum=[0]
for w in W:Psum.append(Psum[-1]+w)
def integral(lo,hi):
 if lo>=hi:return F(0)
 assert L<=lo<hi<=U
 def prim(x):
  t=(x-L)/dx;k=min(t.numerator//t.denominator,N-1)
  return dx*(Psum[k]+(t-k)*W[k])
 return prim(hi)-prim(lo)
rat=[];caps=list(map(F,json.loads((P/"correlated-cap.json").read_text())["cap_values"]))
# Independently verify final approximate-triple cap. Max-plus convolution by row shifts, not the discovery pair-diagonal method.
assert len(caps)==N and E/dx==F(9,5)
D=math.lcm(2,*(v.denominator for v in caps));assert max(abs(v*D) for v in caps)<10**15
A=np.array([int(v*D) for v in caps],dtype=np.int64)
Q=np.full(2*N-1,-10**18,dtype=np.int64)
for j in range(N):Q[j:j+N]=np.maximum(Q[j:j+N],A[j]+A)
margins=[]
for i in range(N):
 m=3*D//2-int(A[i])-max(int(Q[s]) for s in range(max(0,N-3-i),min(2*N-2,N-i)+1))
 assert m>=0;margins.append(m)
widths=[];intervals=[]
for i,l in enumerate(ll):
 z=L+(F(i)+F(1,2))*dx
 j=i//R;v=(F(i)+F(1,2)-j*R)/R;b=caps[i]
 u=min(b,l+F(3,4),F(1));h=l+F(1,2)
 lo=max(L,g*z+2*l-2*tau/3);hi=min(U,g*z+2*min(h,u)-2*tau/3)
 hlo=max(L,-2*g*z-4*u+2+4*tau/3);hhi=min(U,-2*g*z-4*h+2+4*tau/3)
 rat.append((integral(lo,hi)/2+integral(hlo,hhi)/4)/W[i])
 widths.append(max(0,hi-lo)/2+max(0,hhi-hlo)/4);intervals.append((lo,hi,hlo,hhi))
m=min(rat);lam=F((m*10**9).__floor__(),10**9)
# Exact positive source edges to two independently wide states; their pair is not a reachable forbidden triple.
i,j,k=1537,2819,3581
lo,hi,hlo,hhi=intervals[i]
mass_low=max(0,min(hi,L+(j+1)*dx)-max(lo,L+j*dx))/2
mass_high=max(0,min(hhi,L+(k+1)*dx)-max(hlo,L+k*dx))/4
assert mass_low>0 and mass_high>0 and widths[j]==widths[k]==F(3,4)
state_sum=(2*j+k+F(3,2)-N)*dx;assert abs(state_sum)>E
out=dict(cap_denominator=D,minimum_cap_margin=str(F(min(margins),D)),approximate_triple_cell_checks=N,positive_edges={'source':i,'low':j,'high':k,'low_weight':str(mass_low),'high_weight':str(mass_high),'successor_widths':['3/4','3/4'],'sum_widths':'9/4','state_sum':str(state_sum)},status='PASS',source_sha256=sha,states=N,grid=str(dx),state_sum_tolerance=str(E),cap_lipschitz=str(lip),reference_uniform_shrink=str(eps),all_state_rows=len(rat),zero_sum_grid_triples=checks,min_ratio=str(m),lambda_=str(lam),lambda_decimal=float(lam))
assert lam>F(271,500)
(P/'result.json').write_text(json.dumps(out,indent=2)+chr(10));print(json.dumps(out))
