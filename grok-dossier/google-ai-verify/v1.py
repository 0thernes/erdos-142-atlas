# SPDX-License-Identifier: Apache-2.0
import itertools, json, math, sys
def has3ap(S):
    s=set(S)
    L=sorted(S)
    for i in range(len(L)):
        for j in range(i+1,len(L)):
            a,c=L[i],L[j]
            if (a+c)%2==0 and (a+c)//2 in s: return (a,(a+c)//2,c)
    return None
out={}
# 1. sets listed in file
sets={
 'L111_toy':[8,12,28,36,52,56],
 'L134':[1,2,4,5,10,11,13,14,20],
 'L1328_N26':[1,2,5,7,11,16,18,19,23,24,26],
 'L1330_N28':[1,2,4,8,9,11,19,22,23,26,28],
 'L1332_N30':[1,3,4,8,9,11,20,22,23,27,28,30],
 'L1438_N31':[1,4,6,9,10,13,21,23,24,28,30,31],
 'L1439_N32':[1,2,5,7,10,11,14,22,24,25,29,31,32],
 'L1440_N36':[1,2,5,7,10,11,14,16,24,28,29,33,35,36],
 'L1441_N40':[1,3,4,9,10,12,13,27,28,30,31,36,37,39,40],
 'L1442_N41':[1,2,4,5,10,11,13,14,28,29,31,32,37,38,40,41],
 'L1443_N42':[2,3,5,6,11,12,14,15,29,30,32,33,38,39,41,42],
}
out['sets']={k:{'size':len(v),'max':max(v),'ap':has3ap(v)} for k,v in sets.items()}
# 2. the file's own solver (L1366-1394), verbatim logic
def max_3ap_free(N):
    bad=[[0]*(N+1) for _ in range(N+1)]
    for a in range(1,N+1):
        for c in range(a+2,N+1,2):
            b=(a+c)//2
            bad[a][b]|=(1<<c); bad[a][c]|=(1<<b); bad[b][c]|=(1<<a)
    best=[]
    def dfs(curr,idx,mask):
        nonlocal best
        if len(curr)+(N-idx+1)<=len(best): return
        if idx>N:
            if len(curr)>len(best): best=list(curr)
            return
        if not (mask&(1<<idx)):
            nm=mask
            for x in curr: nm|=bad[x][idx]
            curr.append(idx); dfs(curr,idx+1,nm); curr.pop()
        dfs(curr,idx+1,mask)
    dfs([],1,0); return len(best),best
bfile={}
for line in open(__import__('pathlib').Path(__file__).resolve().parents[1]/'lab'/'bA003002.txt'):
    p=line.split()
    if len(p)==2: bfile[int(p[0])]=int(p[1])
solver={}
for n in range(1,43):
    sz,s=max_3ap_free(n); solver[n]=(sz,s)
out['solver_matches_bfile_1_42']=all(solver[n][0]==bfile[n] for n in range(1,43))
out['solver_N24']=solver[24]; out['solver_N23']=solver[23]; out['solver_N25']=solver[25]
# 3. all optimal sets for N<=30: is there an optimal set lacking 2? lacking 1?
def all_opt(N,target):
    res=[]
    def rec(curr,idx,forb):
        if len(curr)+(N-idx+1)<target: return
        if len(curr)==target: res.append(tuple(curr)); return
        if idx>N: return
        if idx not in forb:
            nf=set(forb)
            for x in curr: 
                if 2*idx-x<=N: nf.add(2*idx-x)
            curr.append(idx); rec(curr,idx+1,nf); curr.pop()
        rec(curr,idx+1,forb)
    rec([],1,frozenset()); return res
opt_info={}
for n in range(3,31):
    A=all_opt(n,bfile[n])
    opt_info[n]={'count':len(A),'without2':sum(1 for a in A if 2 not in a),'without1':sum(1 for a in A if 1 not in a),'without4':sum(1 for a in A if 4 not in a)}
out['opt_info']=opt_info
# 4. Cantor (digits 0/1 base 3, shifted +1) counts
def cantor(N): return [x+1 for x in range(N) if all(ch in '01' for ch in __import__('numpy').base_repr(x,3))]
out['cantor_le10']=cantor(10); out['cantor_count']={n:len(cantor(n)) for n in (10,14,20,41,100,123)}
json.dump(out,open('v1.json','w'),indent=0,default=str)
print(json.dumps({k:v for k,v in out.items() if k!='opt_info'},default=str))
print({n:v for n,v in opt_info.items()})
