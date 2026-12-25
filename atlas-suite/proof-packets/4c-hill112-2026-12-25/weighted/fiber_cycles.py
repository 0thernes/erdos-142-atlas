"""Look for real carry-return circuits with all three scores equal.
Per-coordinate digit histograms across blocks, not merely second differences.
"""
from weighted_search import *
def trans_features(U,B):
    W=block_words(U,B);n=B**6;R=defaultdict(dict);vals=sorted(W)
    # Histogram differences by digit value and coordinate (12*B components).
    # Each vector compares endpoint X and Z separately to middle Y.
    for x,z in combinations_with_replacement(vals,2):
        for c,q in product((-1,0,1),repeat=2):
            a=x+z+c-n*q
            if a%2:continue
            y=a//2
            if y not in W:continue
            X,Y,Z=W[x],W[y],W[z]
            for X1,Z1 in ((X,Z),(Z,X)) if x!=z else ((X,Z),):
                f=tuple(int(a==d)-int(b==d) for a,b in zip(X1,Y) for d in range(B))+tuple(int(a==d)-int(b==d)for a,b in zip(Z1,Y)for d in range(B))
                # All equal and zero carry is harmless but can be ignored for
                # finding a proper AP (padding with trivial block if needed).
                if not any(f) and c==q==0 and x==y==z:continue
                R[c,q].setdefault(f,(X1,Y,Z1,c,q))
    return R
def verify_cycle(cycle,B):
    req(cycle[0][-2]==cycle[-1][-1]==0,"zero endpoint carry")
    req(all(a[-1]==b[-2]for a,b in zip(cycle,cycle[1:])),"carry links")
    words=tuple(tuple(v for t in cycle for v in t[i])for i in range(3))
    N=[sum(v*B**i for i,v in enumerate(w))for w in words]
    req(N[0]+N[2]==2*N[1] and len(set(N))==3,"global proper AP")
    for i in range(6):
        req(all(sorted(w[i::6])==sorted(words[0][i::6])for w in words),"per-coordinate histograms")
    return N
def find(U,B,max3):
    R=trans_features(U,B)
    for c in (-1,0,1):
        for f,e in R[0,c].items():
            neg=tuple(-a for a in f)
            if neg in R[c,0]:
                cyc=[e,R[c,0][neg]];return cyc
    if not max3:return None
    for c,q in product((-1,0,1),repeat=2):
        for f,e in R[0,c].items():
            for g,t in R[c,q].items():
                neg=tuple(-a-b for a,b in zip(f,g))
                if neg in R[q,0]:
                    cyc=[e,t,R[q,0][neg]];return cyc
    return None
if __name__=="__main__":
    B=int(sys.argv[1]);N=int(sys.argv[2]);out=[];start=time.monotonic();n3=0
    for seed in [-1]+list(range(N)):
        U,o=orientation(seed);c=find(U,B,True)
        r={"orientation":o,"base":B,"status":"witness" if c else "not_found"}
        if c:r.update({"blocks":len(c),"cycle":c,"integers":verify_cycle(c,B)})
        out.append(r);print(B,seed,r["status"],r.get("blocks",0),flush=True)
        if time.monotonic()-start>80:break
    (P/f"fiber-cycles-B{B}.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
    print("elapsed",time.monotonic()-start,Counter((o["status"],o.get("blocks",0))for o in out),flush=True)
