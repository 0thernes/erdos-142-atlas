# SPDX-License-Identifier: Apache-2.0
"""Naive full-tree minimax (no pruning heuristics) to cross-check g3 thresholds on small boards."""
import functools,itertools,sys
from g3_maker_breaker import lines
def naive(k,N,maker_first):
    L=lines(k,N)
    @functools.lru_cache(maxsize=None)
    def f(M,B,mt):
        if any((l&M)==l for l in L): return True
        free=[i for i in range(N) if not (M|B)>>i&1]
        if not free: return False
        if mt: return any(f(M|1<<c,B,False) for c in free)
        return all(f(M,B|1<<c,True) for c in free)
    return f(0,0,maker_first)
for k,N,mf in [(3,4,True),(3,5,True),(3,9,False),(3,10,False),(4,12,True),(4,13,True)]:
    print(k,N,"maker_first" if mf else "breaker_first",naive(k,N,mf),flush=True)
