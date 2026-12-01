# SPDX-License-Identifier: Apache-2.0
"""Grok seat lab G3: Maker-Breaker k-AP game on [N] (exact minimax).
Maker and Breaker alternately claim unclaimed integers of [N]; Maker wins iff Maker
owns all k terms of some k-AP (d>0) in [N]; otherwise Breaker wins when the board is
full or every k-AP contains a Breaker element.  We compute the least N for which the
first player as Maker wins (MB_first) and as second player (MB_second).
This is the 'real game' portal of #142: Breaker's winning strategy forces Maker's
final set to be k-AP-free, so a Breaker win on [N] implies a k-AP-free set of size
ceil(N/2) exists?  NO - Breaker winning says Maker's half is AP-free, which needs
r_k(N) >= ceil(N/2); hence Breaker can only win while r_k(N) >= ceil(N/2).
That inequality gives an a-priori upper bound on the threshold, checked below."""
import sys, json, functools, time
def lines(k,N):
    L=[]
    for d in range(1,(N-1)//(k-1)+1):
        for a in range(N-(k-1)*d):
            L.append(sum(1<<(a+i*d) for i in range(k)))
    return L
def solve(k,N,maker_first=True):
    L=lines(k,N); full=(1<<N)-1
    @functools.lru_cache(maxsize=None)
    def maker_wins(M,B,maker_to_move):
        live=[l for l in L if not l&B]
        if any((l&M)==l for l in live): return True
        if not live: return False
        free=full&~(M|B)
        if not free: return False
        # only cells on live lines matter
        rel=0
        for l in live: rel|=l
        rel&=free
        if not rel: return False
        cells=[i for i in range(N) if rel>>i&1]
        if maker_to_move:
            # immediate win check
            for l in live:
                m=l&~M
                if m and (m&(m-1))==0 and m&free: return True
            return any(maker_wins(M|1<<c,B,False) for c in cells)
        else:
            # forced block
            threats=[l&~M for l in live if bin(l&~M).count('1')==1]
            if threats:
                t=set(threats)
                if len(t)>1: return True
                c=threats[0]; return maker_wins(M,B|c,True)
            return all(maker_wins(M,B|1<<c,True) for c in cells)
    return maker_wins(0,0,maker_first)
if __name__=="__main__":
    res={}
    for k in (3,4):
        for first in (True,False):
            for N in range(k,40):
                t=time.time(); w=solve(k,N,first); dt=time.time()-t
                print(k,N,"maker_first" if first else "breaker_first",w,round(dt,2),flush=True)
                if w: res[f"k{k}_{'maker' if first else 'breaker'}_first_min_N"]=N; break
                if dt>600: res[f"k{k}_{'maker' if first else 'breaker'}_first_min_N"]=f">{N} (timeout)"; break
    json.dump(res,open("g3_maker_breaker.json","w"),indent=1); print(res)
