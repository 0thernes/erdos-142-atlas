"""Exact finite controls of graph extraction, sum-difference and budget arithmetic."""
from itertools import product, combinations
from fractions import Fraction as F
import json, argparse, random
from pathlib import Path
p=5
def add(a,b): return tuple((x+y)%p for x,y in zip(a,b))
def sub(a,b): return tuple((x-y)%p for x,y in zip(a,b))
def ss(A,B,op=add): return {op(a,b) for a in A for b in B}
V=list(product(range(5),repeat=2))
checks=0
# Exact elementary sumset bound across every nonempty subset of a 3x2 grid.
grid=list(product(range(3),range(2)))
for mask in range(1,1<<len(grid)):
    B={grid[i] for i in range(len(grid)) if mask>>i&1}
    K=F(len(ss(B,B,sub)),len(B))
    assert len(ss(B,B))<=K*K*len(B)
    checks+=1
# All subspaces J in F5^2 via distinct lines and whole/zero space.
J_list=[{(0,0)},set(V)]+[{(i,(m*i)%5) for i in range(5)} for m in range(5)]+[{(0,i) for i in range(5)}]
graph_checks=0
rng=random.Random(20261226)
for _ in range(600):
    graph={(x,rng.randrange(5)) for x in range(5) if rng.randrange(2)}
    if not graph: continue
    for J in J_list:
        if len(J)>len(graph): continue
        classes={}
        for a in graph:
            k=min(add(a,j) for j in J)
            classes.setdefault(k,set()).add(a)
        t=len(classes)
        H=max(classes.values(),key=len)
        pi={a[0] for a in J}
        vertical={a for a in J if a[0]==0}
        assert len(H)*t>=len(graph) and len(J)==len(pi)*len(vertical)
        assert len(vertical)<=t
        best=max(sum(y==(a*x+b)%5 for x,y in graph) for a in range(5) for b in range(5))
        assert best*t*t>=len(graph)
        graph_checks+=1
arith=0
for M,c in product(range(1,9),range(1,4)):
    K0=32*M**5
    K=4194304*K0**10
    assert K==2**72*M**50
    t=(2*K*K)**c
    L1=16*M*K0*t*t
    assert L1==2**(9+290*c)*M**(6+200*c)
    assert 8*M**3*L1**3==2**(30+870*c)*M**(21+600*c)
    arith+=1
for a,d,c in product([F(1),F(1,3),F(1,9)],range(3),range(1,3)):
    nu=F(1,5**d); P=21+600*c; A=2**(30+870*c)
    M=144**8*a**-20*nu**-12
    M=-(-M.numerator//M.denominator)
    m=a*a*min(F(1),F(26,25)*nu)*A*M**P/10
    assert m.numerator//m.denominator+1<=1+F(13,125)*A*(2*144**8)**P*a**-(20*P-2)*nu**-(12*P-1)
    arith+=1
result={'sum_difference_controls':checks,'graph_cover_controls':graph_checks,'loss_budget_controls':arith,'scope':'finite controls only; PFR is literature dependency'}
parser=argparse.ArgumentParser(); parser.add_argument('--compare'); args=parser.parse_args()
if args.compare: assert result==json.loads(Path(args.compare).read_text(encoding='utf-8'))
print(json.dumps(result,indent=2))
