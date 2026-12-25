from pathlib import Path
from itertools import combinations,product
from fractions import Fraction as Q
from functools import lru_cache
from math import lcm
import json,random
P=Path(__file__).parent
D=json.loads((P/"result.json").read_text())["B15"]
U=set(map(tuple,D["stable_95_survivor_tags"]))
def req(b,m):
    if not b:raise AssertionError(m)
def enc(w,B):return sum(v*B**i for i,v in enumerate(w))
def carry(w,B):
    c=0;path=[]
    for x,y,z in zip(*w):
        q=c+x+z-2*y;req(q%B==0,"carry");c=q//B;path.append(c)
    req(c==0,"terminal");return tuple(path)
def rref(A,n):
    A=[list(map(Q,row)) for row in A];r=0;piv=[]
    for i in range(n):
        j=next((j for j in range(r,len(A)) if A[j][i]),None)
        if j is None:continue
        A[r],A[j]=A[j],A[r];x=A[r][i];A[r]=[y/x for y in A[r]]
        for j in range(len(A)):
            if j!=r and A[j][i]:
                x=A[j][i];A[j]=[u-x*v for u,v in zip(A[j],A[r])]
        piv.append(i);r+=1
    if any(not any(row[:n]) and row[n] for row in A):return None
    return A,piv
@lru_cache(None)
def vertices(pattern,cp,n):
    A=[]
    for (x,y,z),c in zip(pattern,cp):
        R=[0]*(n+1);R[x]+=1;R[z]+=1;R[y]-=2;R[-1]=c;A.append(R)
    base=rref(A,n)
    if base is None:return ()
    r=len(base[1]);V=set()
    for F in combinations(range(n),n-r):
        for b in product((0,1),repeat=len(F)):
            E=[]
            for i,v in zip(F,b):
                R=[0]*(n+1);R[i]=1;R[-1]=v;E.append(R)
            ans=rref(A+E,n)
            if ans is None or len(ans[1])!=n:continue
            a,p=ans;t=tuple(a[i][-1] for i in range(n))
            if all(0<=v<=1 for v in t):
                req(all(sum(x*y for x,y in zip(row,t))==row[-1] for row in A),"vertex equation")
                V.add(t)
    return tuple(sorted(V,key=lambda t:(lcm(*(x.denominator for x in t)),t)))
H={};num=0;eligible=0;denoms={}
for w in D["finite_B15_APs_complete"]:
    e=tuple(sorted(set(tuple(v%3 for v in a) for a in w)))
    if not set(e)<=U:continue
    eligible+=1;cp=carry(w,15)
    digits=sorted(set(v for a in w for v in a));idx={v:i for i,v in enumerate(digits)}
    pattern=tuple(tuple(idx[v] for v in a) for a in zip(*w))
    V=vertices(pattern,cp,len(digits))
    if not V:continue
    num+=1;t=V[0];den=lcm(*(x.denominator for x in t))
    req(den>2,"prior half-integer supports not eliminated") if all(x.denominator<=2 for x in t) else None
    denoms[den]=denoms.get(den,0)+1
    A=dict(zip(digits,t))
    for B in (15,15+6*den,15+12*den,15+600*den):
        q=tuple(tuple(v+A[v]*(B-15) for v in a) for a in w)
        req(all(x.denominator==1 and 0<=x<B for a in q for x in a),"digit range")
        q=tuple(tuple(int(x) for x in a) for a in q)
        req(sorted(q[0])==sorted(q[1])==sorted(q[2]),"multiset")
        req(tuple(sorted(set(tuple(v%3 for v in a) for a in q)))==e,"tag")
        x,y,z=(enc(a,B) for a in q);req(x+z==2*y and x!=z and carry(q,B)==cp,"lift")
    evidence={"words_base15":w,"tags":e,"carry":cp,"slopes":sorted((v,str(A[v])) for v in A),"denominator_lcm":den}
    if e not in H or H[e]["denominator_lcm"]>den:H[e]=evidence
M=[]
for seed in range(200):
    E=sorted(H);random.Random(seed).shuffle(E);S=set();A=[]
    for e in E:
        if not S.intersection(e):S.update(e);A.append(e)
    if len(A)>len(M):M=A
period=6*lcm(*(H[e]["denominator_lcm"] for e in M)) if M else 6
short=[]
for q in (3,4,5,6,7,8,9,10,12,14,15,20,30):
    E0=sorted(e for e in H if q%H[e]["denominator_lcm"]==0);best=[]
    for seed in range(200):
        E=E0.copy();random.Random(seed).shuffle(E);S=set();A=[]
        for e in E:
            if not S.intersection(e):S.update(e);A.append(e)
        if len(A)>len(best):best=A
    short.append({"q":q,"base_step":6*q,"supports":len(E0),"matching_size":len(best),"upper_remaining":95-len(best),"matching":[H[e] for e in best]})
out={"short_subsequences":short,"eligible_base15_APs_in_95":eligible,"rational_affine_liftable_APs":num,"denominator_histogram":denoms,"stable_supports":len(H),
     "matching_size":len(M),"upper_tags_on_common_subsequence":95-len(M),"common_progression":"B=15+"+str(period)+"k",
     "matching":[H[e] for e in M],"witnesses":[H[e] for e in sorted(H)],"scope":"Exhaustive rational affine slope feasibility for the eligible B15 complete-multiset APs only; no all-AP or all-base converse"}
(P/"rational-result.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf8",newline="\n")
print(json.dumps({k:v for k,v in out.items() if k not in ("matching","witnesses","short_subsequences")}))