from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import json,math
P=Path(__file__).parent
T={0,1,10,11,15,18,23,33,38,41};U={6,8,13,17,23,27,32,36,42};D={'T':T,'U':U}
def nxt(s,a):return 'U' if a in ({23,33} if s=='T' else {23,27,32,36}) else 'T'
doc=json.loads((P/'balanced-M2.json').read_text());path=doc['path'];assert len(path)==35
def verify(rows):
 states='TTT';carry=0;cs=[]
 for r in rows:
  A=[a for a,u in r];u=[u for a,u in r]
  assert all(a in D[s] for a,s in zip(A,states))
  da=A[0]+A[2]-2*A[1];du=u[0]+u[2]-2*u[1]
  assert da%45==0 and du==-carry
  carry=da//45;assert -1<=carry<=1
  states=''.join(nxt(s,a) for s,a in zip(states,A));cs.append(carry)
 assert carry==0
 return states,cs
def values(rows,L):
 B=45*L
 assert all(0<=u<L for r in rows for a,u in r)
 return [sum((a*L+u)*B**i for i,(a,u) in enumerate(seq)) for seq in zip(*rows)]
def APtest(rows,L):
 x,y,z=values(rows,L);assert x+z==2*y and len({x,y,z})==3
 assert all(0<=v<(45*L)**len(rows) for v in (x,y,z))
st,cs=verify(path);assert st=='TTT' and -1 in cs and 1 in cs
seq=list(zip(*path));assert all(Counter(map(tuple,w))==Counter(map(tuple,seq[0])) for w in seq)
# Independently replay 2-row elementary trap.
short=[[(0,0),(23,0),(1,0)],[(1,1),(6,0),(11,0)]]
assert verify(short)[0]=='TTT'
for L in (2,3,7,31,1001,2001,10**6+3):APtest(path,L);APtest(short,L)
# Exact rank-4 nullspace via independent rational row reduction.
A=[[r[i][j]-r[1][j] for r in path] for i in (0,2) for j in (0,1)]
B=[list(map(F,row)) for row in A];det=F(1)
for i in range(4):
 j=next(j for j in range(i,4) if B[j][i])
 if i!=j:B[i],B[j]=B[j],B[i];det=-det
 q=B[i][i];det*=q;B[i]=[v/q for v in B[i]]
 for j in range(4):
  if j!=i:
   q=B[j][i];B[j]=[a-q*b for a,b in zip(B[j],B[i])]
assert det==315
basis=[]
for k in range(4,35):
 v=[-B[i][k] if i<4 else F(i==k) for i in range(35)]
 scale=math.lcm(*(x.denominator for x in v));v=[int(x*scale) for x in v]
 assert all(sum(x*y for x,y in zip(row,v))==0 for row in A)
 assert v[k]>0 and all(v[j]==0 for j in range(4,35) if j!=k)
 basis.append(v)
S=max(sum(abs(v[i]) for v in basis) for i in range(35));assert S==867 and len(basis)==31
def shifts(L,coef):
 r=(L-2)//(2*S);assert all(-r<=x<=r for x in coef)
 t=[(L-2)//2+sum(k*v[i] for k,v in zip(coef,basis)) for i in range(35)]
 assert min(t)>=0 and max(t)<=L-2
 rows=[[(a,u+t[i]) for a,u in rr] for i,rr in enumerate(path)]
 verify(rows);APtest(rows,L)
 moments=[sum((a*L+u)**2 for a,u in s) for s in zip(*rows)];assert len(set(moments))==1
 linear=[sum(a*L+u for a,u in s) for s in zip(*rows)];assert len(set(linear))==1
for L in (2,1736,99991):
 r=(L-2)//(2*S)
 for coef in ([r]*31,[-r]*31,[r if i%2 else -r for i in range(31)]):shifts(L,coef)
out=dict(status='PASS',short_length=2,balanced_length=35,symbolic_all_L_ge_2=True,start_end_state='TTT',start_end_carry=0,carries=cs,distinct_pair_symbols=len(Counter(map(tuple,seq[0]))),rank=4,pivot_determinant=315,nullity=31,max_basis_row_l1=S,integer_basis=basis,block_count_lower='(2 floor((L-2)/1734)+1)^31',scope='fixed coarse alphabet thick lift; all-position-independent additive score collision at some level, arbitrary proper subfibers open')
(P/'result.json').write_text(json.dumps(out,indent=2)+chr(10));print('PASS',out['balanced_length'],out['rank'],S)
