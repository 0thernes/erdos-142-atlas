from fractions import Fraction as F
from pathlib import Path
import json
def envelope(lam,M,Q,iterations):
 num,den=lam.numerator,lam.denominator
 # Downward-closed integer grid extension: possible pair (i,j) iff j<=frontier[i].
 frontier=[M]*(M+1);trace=[]
 denom=Q*num
 for t in range(iterations):
  out=[0]*(M+1)
  # Include a=0 in first width box. Endpoints overlap intentionally.
  for a_hi in range(1,3*Q//4+1):
   b_hi=min(3*Q//4,3*Q//2-2*(a_hi-1))
   al=min(a_hi,Q//2); ah=a_hi-al
   bl=min(b_hi,Q//2); bh=b_hi-bl
   for x,y in enumerate(frontier):
    # Axes are upward rational grid ceilings of independently enlarged width bounds.
    u=min(M,((al*x+ah*M)*den+denom-1)//denom)
    v=min(M,((bl*y+bh*M)*den+denom-1)//denom)
    if v>out[u]:out[u]=v
  for i in range(M-1,-1,-1):out[i]=max(out[i],out[i+1])
  frontier=[min(x,y) for x,y in zip(frontier,out)]
  assert frontier==sorted(frontier,reverse=True)
  trace.append(max(2*x+y for x,y in enumerate(frontier)))
 bound=F(trace[-1],M); assert bound<4*lam
 return dict(lambda_=str(lam),potential_grid=M,width_grid=Q,iterations=iterations,trace=trace,final_frontier=frontier,upper_pair_score=str(bound),contradiction_rhs=str(4*lam),checks=iterations*(M+1)*3*Q//4)
out=dict(status='PASS',certificates=[envelope(F(11,20),64,128,22),envelope(F(271,500),512,1024,26)])
# Demonstrate the first-step-only cap counterexample numerically without relying on floats:
# low map A->B, B->A, high(A)->B; A=.75, B=.5 is not cap-admissible even at first step.
# Use A=.75, B=.5, high(A)->B gives 2*.5+.5 = 1.5 for pair B,B.
# One low iteration yields A,A where 3*.75 = 2.25 > 1.5.
assert 3*F(1,2)<=F(3,2) and 3*F(3,4)>F(3,2)
assert F(3,4)*F(1,2)>F(271,500)**2
out['first_step_only_counterexample_squared_rate']='3/8'
Path('result.json').write_text(json.dumps(out,indent=2)+chr(10)); print('PASS',[(c['lambda_'],c['upper_pair_score'],c['checks']) for c in out['certificates']])
