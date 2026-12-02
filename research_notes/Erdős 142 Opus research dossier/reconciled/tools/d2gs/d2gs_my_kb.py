# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, reader grok-seat-tsotchke-google, file prefix D2GS), 2026-12-01 PT. Own check script; reads only data and reads no other team's code.
import sys
sys.setrecursionlimit(10000)
def kb_max(N, conv):
    # sets A subset {1..N}; forbidden: a,c in A, a<c, b in A with a+c=2b or (2N+2)-(a+c)=2b
    # conv 'any_b': b may coincide with a or c ; conv 'distinct': a,b,c pairwise distinct
    best=0
    def ok_add(A,x):
        S=set(A)|{x}
        # check all triples involving x
        for a in S:
            for c in S:
                if a>=c: continue
                if x not in (a,c) :
                    pass
                for tgt in (a+c, 2*N+2-(a+c)):
                    if tgt%2: continue
                    b=tgt//2
                    if b in S:
                        if conv=='distinct' and (b==a or b==c): continue
                        if (a==x or c==x or b==x): return False
        return True
    def dfs(A,start):
        nonlocal best
        if len(A)>best: best=len(A)
        if len(A)+(N-start+1)<=best: return
        for x in range(start,N+1):
            if len(A)+(N-x+1)<=best: return
            if ok_add(A,x): dfs(A+[x],x+1)
    dfs([],1)
    return best
for conv in ():
    seq=[kb_max(N,conv) for N in range(1,23)]
    print(conv,seq,flush=True)
print('N23-25 distinct',[kb_max(N,'distinct') for N in (23,24,25)],flush=True)
