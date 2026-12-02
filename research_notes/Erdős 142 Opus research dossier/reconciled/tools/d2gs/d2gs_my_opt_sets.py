# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, reader grok-seat-tsotchke-google, file prefix D2GS), 2026-12-01 PT. Own check script; reads only data and reads no other team's code.
import sys
r3={}
for l in open('b003002.txt'):
    l=l.strip()
    if l and l[0]!='#':
        a,b=l.split()[:2]; r3[int(a)]=int(b)
def opt_sets(N):
    target=r3[N]; res=[]
    def dfs(S,last,blk):
        k=len(S)
        if k==target: res.append(tuple(S)); return
        for p in range(last+1,N+1):
            if (blk>>p)&1: continue
            if k+1+r3[N-p]<target: break
            nb=blk
            for s in S:
                r=2*p-s
                if r<=N: nb|=1<<r
            S.append(p); dfs(S,p,nb); S.pop()
    dfs([],0,0)
    return res
for N in (24,30,40,41,42,14,20):
    o=opt_sets(N)
    pal=[s for s in o if tuple(sorted(N+1-x for x in s))==s]
    print(N,len(o),'palindromic count',len(pal), 'contain 1&2:',sum(1 for s in o if 1 in s and 2 in s), 'lack 4:',sum(1 for s in o if 4 not in s),'lack 2:',sum(1 for s in o if 2 not in s))
    if N in (30,41,24): print('  ',o[:2])
