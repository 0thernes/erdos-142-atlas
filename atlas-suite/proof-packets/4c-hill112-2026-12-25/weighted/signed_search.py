from weighted_search import *
def signed(U,B):
    R,stats=transitions(U,B);features=list(R);lookup={f:i for i,f in enumerate(features)}
    candidates=None
    for i,f in enumerate(features):
        if tuple(-z for z in f) in lookup:
            candidates=[(i,1),(lookup[tuple(-z for z in f)],1)];break
    if candidates is None:
        arr=np.array(features,dtype=float)
        # Search a convex combination of feature vectors equal to zero.
        res=linprog(np.zeros(len(arr)),A_eq=np.vstack((arr.T,np.ones(len(arr)))),
            b_eq=[0]*8+[1],bounds=[(0,None)]*len(arr),method="highs")
        if res.success:
            ix=[i for i,a in enumerate(res.x)if a>1e-8]
            M=sp.Matrix([[features[i][k] for i in ix] for k in range(8)]+[[1]*len(ix)])
            try:
                sol,free=M.gauss_jordan_solve(sp.Matrix([0]*8+[1]))
                if len(free)==0:
                    r=[F(int(x.p),int(x.q)) for x in sol]
                    if min(r)>0:
                        d=lcm(*(a.denominator for a in r));candidates=[(i,int(a*d)) for i,a in zip(ix,r)]
            except ValueError:pass
    if candidates is not None:
        sm=[sum(a*features[i][k] for i,a in candidates) for k in range(8)];req(sm==[0]*8,"signed dual")
        return {"status":"dual","sum":sm,"witnesses":[{"multiplicity":a,"feature":features[i],"witness":R[features[i]]}for i,a in candidates],"stats":stats}
    arr=np.array(features,dtype=float)
    res=linprog(np.zeros(8),A_ub=-arr,b_ub=np.full(len(arr),-1.0),bounds=[(None,None)]*8,method="highs")
    if res.success:
        r=[F(float(a)).limit_denominator(10**5) for a in res.x]
        d=lcm(*(x.denominator for x in r));z=[int(a*d) for a in r]
        if all(sum(a*b for a,b in zip(z,f))>0 for f in features):
            return {"status":"primal","weight_potential":z,"min_margin":min(sum(a*b for a,b in zip(z,f)) for f in features),"stats":stats}
    return {"status":"unresolved","stats":stats}
if __name__=="__main__":
    B=int(sys.argv[1]);N=int(sys.argv[2]);out=[];start=time.monotonic()
    for seed in [-1]+list(range(N)):
        U,o=orientation(seed);r=signed(U,B);r["orientation"]=o;r["base"]=B;out.append(r)
        print(B,seed,r["status"],len(r.get("witnesses",[])),r.get("weight_potential",[]),flush=True)
        if time.monotonic()-start>80:break
    (P/f"signed-B{B}.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
    print("elapsed",time.monotonic()-start,Counter(o["status"] for o in out),flush=True)
