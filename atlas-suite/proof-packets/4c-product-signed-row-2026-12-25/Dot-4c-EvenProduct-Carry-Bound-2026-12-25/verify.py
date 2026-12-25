from fractions import Fraction
import itertools as I,json
from pathlib import Path
controls=0; cases=[]
for B in range(2,17,2):
    M=B//2; K=(B+3)//4; best={}
    for mask in range(1,1<<B):
        A=[i for i in range(B) if mask>>i&1]; m=len(A)
        delta={x+z-2*y for x,y,z in I.product(A,repeat=3)}
        for S in range(4):
            ins=[0]+([-1] if S&1 else [])+([1] if S&2 else [])
            if any(-c in delta for c in ins if c): continue
            R=0
            for c in ins:
                for out,bit in [(-1,1),(1,2)]:
                    if B*out-c in delta:R|=bit
            if m>M: assert S==0 and R==3
            if S and R==0:
                assert B not in delta and -B not in delta
                assert 3*m<=B+1
                assert m<=K
            best[S,R]=max(best.get((S,R),0),m); controls+=1
    assert all(best[S,0]==K for S in (1,2,3))
    D={0:1}
    for d in range(1,13):
        nxt={}
        for (S,R),m in best.items():
            if S in D:nxt[R]=max(nxt.get(R,0),D[S]*m)
        D=nxt; opt=max(D.values())
        assert opt**2*3**(d-1)<=B**2*(B*(B+1))**(d-1)
        assert opt==B*M**(d-1)*Fraction(B*K,M*M)**((d-1)//2)
    cases.append(dict(B=B,transitions={f'{s}->{r}':v for (s,r),v in sorted(best.items())},max_d12=max(D.values())))
out=dict(status='PASS',state_alphabet_controls=controls,radices=len(cases),product_optima=12*len(cases),cases=cases)
Path(__file__).with_name('result.json').write_text(json.dumps(out,indent=2)+'\n')
print({k:v for k,v in out.items() if k!='cases'})
