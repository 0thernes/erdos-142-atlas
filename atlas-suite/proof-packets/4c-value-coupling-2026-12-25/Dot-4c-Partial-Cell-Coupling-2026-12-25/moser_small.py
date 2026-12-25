from itertools import product,combinations
from functools import lru_cache
import json
from pathlib import Path
P=Path(__file__).parent
def solve(k):
    X=list(product(range(3),repeat=k)); idx={v:i for i,v in enumerate(X)}
    edges=[]
    for a,b in combinations(X,2):
        if all((u+v)%2==0 for u,v in zip(a,b)):
            c=tuple((u+v)//2 for u,v in zip(a,b))
            edges.append((1<<idx[a])|(1<<idx[b])|(1<<idx[c]))
    edges=tuple(edges)
    def opt(limit):
        calls=0
        @lru_cache(None)
        def rec(e,t):
            nonlocal calls
            calls+=1
            if not e:return 0
            if t<=0:return None
            # disjoint edges as rigorous deletion lower bound
            used=0;lb=0
            for m in e:
                if m&used==0:used|=m;lb+=1
            if lb>t:return None
            degree=[sum(bool(m&(1<<i)) for m in e) for i in range(len(X))]
            best=max(e,key=lambda m:sum(degree[i] for i in range(len(X)) if m&(1<<i)))
            choices=sorted((i for i in range(len(X)) if best&(1<<i)),key=lambda i:-degree[i])
            for i in choices:
                v=1<<i
                r=rec(tuple(m for m in e if not m&v),t-1)
                if r is not None:return v|r
            return None
        ans=rec(edges,limit)
        return ans,calls
    reports=[]
    for t in range(len(X)+1):
        ans,calls=opt(t);reports.append(dict(deletion_budget=t,feasible=ans is not None,states=calls))
        if ans is not None:
            assert all(ans&m for m in edges)
            break
    cap=[x for i,x in enumerate(X) if not ans&(1<<i)]
    assert len(cap)==len(X)-t
    assert all(tuple((u+v)//2 for u,v in zip(a,b)) not in cap for a,b in combinations(cap,2) if all((u+v)%2==0 for u,v in zip(a,b)))
    return dict(k=k,points=len(X),proper_AP_edges=len(edges),max_cap=len(cap),cap=cap,proof=reports)
rows=[solve(k) for k in range(4)]
print([(r['k'],r['max_cap'],r['proof'][-1]) for r in rows])
(P/'moser_small.json').write_text(json.dumps(rows,indent=2)+'\n',encoding='utf8')
