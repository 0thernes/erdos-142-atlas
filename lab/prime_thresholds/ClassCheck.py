# SPDX-License-Identifier: MIT OR Apache-2.0
"""Test full-class rigidity at critical size, independently of singleton runs.
Python 3.10+, python-sat. Alexander Stephen Donahue, 2026.
"""
from pysat.solvers import Solver
from pysat.card import ITotalizer, CardEnc


def check(p, s):
    n = p*(p-1)+s
    clauses = [[a+d*i for i in range(p)] for a in range(1,n+1)
               for d in range(1,(n-a)//(p-1)+1)]
    # If a class is full, at least one of these negative clauses fails.
    clauses += [[-x for x in range(a,n+1,p)] for a in range(1,p+1)]
    top = n
    for d in (1,p-1):
        extra = list(range(p*(p-1)+1,n+1))
        for a in range(1,p*(p-1)+1,p*d):
            for r in range(d):
                block = [a+r+i*d for i in range(p)]
                with ITotalizer(lits=block,ubound=s+1,top_id=top) as t:
                    top = t.top_id
                    clauses.extend(t.cnf.clauses)
                    extra.extend(t.rhs[1:s+1])
                    clauses.append([-t.rhs[s+1]])
        if extra:
            count = CardEnc.atmost(lits=extra,bound=s,top_id=top)
            top = count.nv
            clauses.extend(count.clauses)
    with Solver(name='cadical195',bootstrap_with=clauses) as engine:
        status=engine.solve()
        if status is True:
            H = sorted(i for i in engine.get_model() if 1 <= i <= n)
            if (len(H)>p-1+s or
                any(set(H).isdisjoint(range(a,a+p*d,d))
                    for d in range(1,p+1) for a in range(1,n-(p-1)*d+1)) or
                any(set(range(a,n+1,p))<=set(H) for a in range(1,p+1))):
                raise AssertionError("invalid witness")
            print(f'p={p}, s={s}, off-class solution (SAT)',flush=True)
        elif status is False:
            print(f'p={p}, s={s}, no off-class solution (UNSAT)',flush=True)
        else:
            raise RuntimeError("solver returned unknown")


if __name__ == '__main__':
    for prime in (5,7,11,13,17,19,23):
        for tail in (0,1,2):
            check(prime,tail)
