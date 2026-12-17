"""Exact, independent small-period checks for the matching criterion."""
from functools import lru_cache
import json

def edges(q, k, steps):
    return sorted({sum(1 << a for a in {(x+i*d) % q for i in range(k)})
                   for x in range(q) for d in steps})

def test(q, k, D):
    assert q % 2 and q > 4*D
    weak = edges(q,k,range(1,D+1))
    strong = edges(q,k,range(1,2*D+1))
    extra = edges(q,k,range((q+1)//2-D,(q+1)//2))
    def clear(mask, family):
        return not any(mask & e == e for e in family)
    @lru_cache(None)
    def pack(mask):
        return max((1 + pack(mask ^ e) for e in extra if mask & e == e), default=0)
    pop = lambda x: bin(x).count("1")
    M = T = best = valid = 0
    for mask in range(1 << q):
        double = sum(1 << ((2*i)%q) for i in range(q) if mask >> i & 1)
        base = clear(mask,weak)
        assert clear(double,strong) == (base and clear(mask,extra))
        if clear(mask,strong):
            T = max(T, pop(mask))
        if base:
            valid += 1
            M = max(M, pop(mask))
            best = max(best,pop(mask)-pack(mask))
    R = M-best
    G = M-T
    assert R <= G <= k*R
    return dict(q=q,k=k,D=D,words=1<<q,admissible=valid,M=M,T=T,R=R,G=G)

if __name__ == "__main__":
    results = [test(q,k,D) for q in range(5,16,2) for k in (3,4,5,6)
               for D in range(1,(q-1)//4+1)]
    assert any(row["G"] > row["R"] for row in results)
    print(json.dumps(dict(cases=len(results),words=sum(s["words"] for s in results),
                          rows=results),indent=2))
