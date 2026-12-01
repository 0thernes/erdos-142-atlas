# SPDX-License-Identifier: Apache-2.0
import sys
from functools import lru_cache
sys.setrecursionlimit(10000)
def solve(n,k=3,makerfirst=True):
    aps=[]
    for a in range(n):
        for d in range(1,n):
            if a+(k-1)*d<n: aps.append(sum(1<<(a+i*d) for i in range(k)))
    full=(1<<n)-1
    @lru_cache(None)
    def f(M,B,mturn):
        # returns True if Maker wins
        live=[ap for ap in aps if ap&B==0]
        if not live: return False
        free=full&~(M|B)
        if not free: return False
        moves=[i for i in range(n) if free>>i&1]
        if mturn:
            for i in moves:
                M2=M|1<<i
                if any(ap&M2==ap for ap in live): return True
            return any(f(M|1<<i,B,False) for i in moves)
        else:
            return all(f(M,B|1<<i,True) for i in moves)
    return f(0,0,makerfirst)
for n in range(3,14):
    print(n, solve(n,3,True), solve(n,3,False), flush=True)
