from itertools import combinations,product
from fractions import Fraction
from math import lcm,gcd
import numpy as np,json
from scipy.optimize import linprog
from pathlib import Path

def rows_for(R,D):
    ix={a:i for i,a in enumerate(D)};rows={}
    n=len(D)+3
    for x,y,z in product(D,repeat=3):
        if x==y==z:continue
        for c in (-1,0,1):
            v=x+z-2*y+c
            if v%R:continue
            c2=v//R;assert -1<=c2<=1
            row=[0]*n
            row[ix[x]]+=1;row[ix[z]]+=1;row[ix[y]]-=2
            row[len(D)+c+1]+=1;row[len(D)+c2+1]-=1
            rows.setdefault(tuple(row),(x,y,z,c,c2))
    # Only edges lying on a possible 0->0 path can participate in actual integers.
    reach={0};co={0}
    for _ in range(3):
        reach|={v[4] for v in rows.values() if v[3] in reach}
        co|={v[3] for v in rows.values() if v[4] in co}
    rows={r:e for r,e in rows.items() if e[3] in reach and e[4] in co}
    return list(rows),rows

def solve(R,D):
    rows,keys=rows_for(R,D);n=len(D)+3
    if not rows:return {'feasible':True,'score':[0]*len(D),'potential':[0]*3}
    A=np.array(rows,dtype=float)
    res=linprog(np.zeros(n),A_ub=-A,b_ub=-np.ones(len(rows)),bounds=[(None,None)]*n,method='highs')
    if res.success:
      vals=[Fraction(float(v)).limit_denominator(1000000) for v in res.x]
      den=lcm(*(z.denominator for z in vals));z=[int(v*den) for v in vals]
      assert all(sum(a*b for a,b in zip(row,z))>=1 for row in rows)
      return {'feasible':True,'score':z[:len(D)],'potential':z[len(D):],'constraints':len(rows)}
    # exact Farkas certificate: nonnegative combination of rows is zero,
    # but each original inequality demands row dot variables >=1.
    cert=linprog(np.zeros(len(rows)),A_eq=np.concatenate([A.T,np.ones((1,len(rows)))],axis=0),b_eq=np.r_[np.zeros(n),1],bounds=(0,None),method='highs')
    assert cert.success,(R,D,res.message,cert.message)
    vals=[Fraction(float(v)).limit_denominator(1000000) for v in cert.x]
    den=lcm(*(z.denominator for z in vals));z=[int(v*den) for v in vals]
    assert all(w>=0 for w in z) and sum(z)>0 and all(sum(z[i]*rows[i][j] for i in range(len(rows)))==0 for j in range(n))
    return {'feasible':False,'farkas':[[list(keys[row]),w] for row,w in zip(rows,z) if w]}
out=[]
# Odd block radix 9: all 6- and 5-element subsets. The universal half-offset wall
# excludes all larger sets, but here we replay every chosen subset exactly.
for R in [7,9,11]:
  ceiling=(2*R+2)//3
  for size in range(ceiling,0,-1):
    feasible=[];bad=[]
    for D in combinations(range(R),size):
      c=solve(R,D)
      entry={'D':list(D),**c}
      (feasible if c['feasible'] else bad).append(entry)
    out.append({'R':R,'size':size,'feasible':feasible,'impossible':bad})
    print(R,size,len(feasible),len(bad),flush=True)
    if feasible:break
Path("live-potential-certificates.json").write_text(json.dumps(out,separators=(',',':'))+'\n')
