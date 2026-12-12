import json,sys
from itertools import combinations
from pathlib import Path
def require(test,msg):
    if not test:raise ValueError(msg)
def check(path):
    cert=json.loads(Path(path).read_text(encoding='utf-8'))
    D=cert['D'];Q=cert['Q'];R=[{int(k):v for k,v in row.items()} for row in cert['R']]
    masks=[sum(1<<i for i in s) for k in range(3) for s in combinations(range(17),k)]
    ap={1<<i|1<<j|1<<(2*j-i) for i in range(17) for j in range(i+1,17) if 2*j-i<17}
    d=len(Q)
    require(type(D)==int and D>0 and d==len(R)==109,"size or scale")
    require(all(len(row)==d and all(type(v)==int and Q[j][i]==v for j,v in enumerate(row)) for i,row in enumerate(Q)),"matrix symmetry")
    require(all(0<=k<len(masks) and type(v)==int for row in R for k,v in row.items()),"invalid polynomial")
    coeff=[0]*(1<<17)
    coeff[0]=-8*D
    for i in range(17):coeff[1<<i]=D
    for i,p in enumerate(R):
        for j in range(i+1):
            z=Q[i][j]*(1 if i==j else 2)
            for k,x in p.items():
                for l,y in R[j].items():
                    coeff[masks[k]|masks[l]]+=z*x*y
    bad=[s for s,v in enumerate(coeff) if v and all(s&t!=t for t in ap)]
    require(not bad, "incorrect coefficient at "+str(bad[:5]))
    S=sum(1<<i for i in (0,1,3,4,9,10,12,13))
    require(all((S&a)!=a for a in ap),"witness contains a triple")
    W=[list(row) for row in Q]
    prev=1
    for i in range(d):
        x=W[i][i]
        require(x>0,f"non-positive principal minor {i+1}")
        for j in range(i+1,d):
            for k in range(j,d):
                z,r=divmod(x*W[j][k]-W[i][j]*W[i][k],prev)
                require(r==0,"inexact Bareiss division")
                W[j][k]=z
        prev=x
    print(f"PASS: {d} positive leading principal minors, det bit length {prev.bit_length()}, D={D}, exact L2(H3(17))=8")
if __name__=='__main__':check(sys.argv[1] if len(sys.argv)>1 else 'cert.json')
