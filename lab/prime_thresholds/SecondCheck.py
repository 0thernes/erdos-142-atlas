# SPDX-License-Identifier: MIT OR Apache-2.0
"""Independent SAT check of the mixed van der Waerden threshold.
Alexander Stephen Donahue, 2026. Requires python-sat (tested on 1.9.dev25).
No singleton-run lemmas or tables. This is a solver replay, not a proof log.
"""
from pysat.solvers import Solver
from pysat.card import ITotalizer, CardEnc


def check(p):
    n=p*(p-1)+3
    # Variable x means that x is included in the hitting set.
    clauses=[[a+d*i for i in range(p)]
             for a in range(1,n+1) for d in range(1,(n-a)//(p-1)+1)]
    count=len(clauses)
    lower=set(range(1,n,p))|{2}
    if len(lower)!=p+1 or any(lower.isdisjoint(e) for e in clauses if e[-1]<n):
        raise AssertionError("lower bound")

    # Each of these two partitions of the first p(p-1) points consists of
    # p-1 disjoint progressions. At least one hit is required in each.
    # At most two additional hits can occur, including the last three sites.
    # An enabled totalizer output rhs[j] is forced by >= j+1 inputs. Any
    # input also admits the canonical assignment with exactly those outputs.
    top=n
    for d in (1,p-1):
        spare=list(range(n-2,n+1))
        for a in range(1,n-2,p*d):
            for r in range(d):
                block=[a+r+i*d for i in range(p)]
                with ITotalizer(lits=block,ubound=3,top_id=top) as t:
                    clauses.extend(t.cnf.clauses)
                    top=t.top_id
                    spare.extend(t.rhs[1:3])
                    clauses.append([-t.rhs[3]])
        bound=CardEnc.atmost(lits=spare,bound=2,top_id=top)
        clauses.extend(bound.clauses)
        top=bound.nv
    with Solver(name="cadical195",bootstrap_with=clauses) as engine:
        if engine.solve() is not False:
            raise AssertionError(("expected UNSAT",p))
    print(f"p={p}, n={n}, {count} APs, {top} variables, {len(clauses)} clauses. "
          "Witness at n-1 checked. UNSAT at n.",flush=True)


if __name__=="__main__":
    for prime in (5,7,11,13,17,19,23):
        check(prime)
    print("PASS")
