# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, reader grok-seat-tsotchke-google, file prefix D2GS), 2026-12-01 PT. Own check script; reads only data and reads no other team's code.
import itertools
def rk(N,k):
    aps=[frozenset(range(a,a+d*k,d)) for d in range(1,N) for a in range(1,N+1) if a+d*(k-1)<=N]
    # min hitting set size via brute force over deletion sets
    for m in range(0,N+1):
        for dele in itertools.combinations(range(1,N+1),m):
            ds=set(dele)
            if all(ap&ds for ap in aps): return N-m
    return 0
bad_old=[];bad_new=[]
for N in range(3,15):
    for k in range(3,N+3):
        v=rk(N,k) if k<=N else N
        old = (N-1 if k>=-(-(N+1)//2) and k<=N else None)
        # old claim: for k>=ceil((N+1)/2): N-1 (k<=N), N for k>N
        if k<=N and k>=-(-(N+1)//2) and v!=N-1: bad_old.append((N,k,v))
        # corrected claim
        if k>N: pred=N
        elif N<=2*k-2: pred=N-1
        elif N==2*k-1: pred=N-1 if k%2==1 else N-2
        elif N==2*k: pred=N-2
        else: pred=None
        if pred is not None and pred!=v: bad_new.append((N,k,v,pred))
print('old blanket claim fails at',bad_old)
print('corrected claim fails at',bad_new)
print('r_4(7)=',rk(7,4))
