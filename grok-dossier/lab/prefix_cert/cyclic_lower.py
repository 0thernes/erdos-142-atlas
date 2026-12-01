#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Search periodic words that beat a density bound for beta_k(D) (lower bounds), by SAT.

A 0/1 word of period P avoids every k-term progression of difference 1..D on the integers iff
no residues a, a+d, ..., a+(k-1)d (mod P), 1 <= d <= D, are all occupied. For each period P in
range, ask (CaDiCaL via pysat, cardinality by totalizer) for a word with at least w ones, where
w is the least integer with w/P > target. Every SAT model is re-checked directly in Python.
Timeouts are recorded as 'unknown'; UNSAT is recorded but is not used as a claim.
Usage: cyclic_lower.py k D target_num target_den Pmin Pmax seconds_per_instance"""
import json, sys, time, threading
from fractions import Fraction
from pysat.card import CardEnc, EncType
from pysat.formula import CNF
from pysat.solvers import Solver

def check(word, k, D):
    P = len(word)
    for a in range(P):
        for d in range(1, D + 1):
            if all(word[(a + j * d) % P] for j in range(k)): return False
    return True

def main():
    k, D, tn, td, pmin, pmax, secs = map(int, sys.argv[1:8])
    target = Fraction(tn, td)
    for P in range(pmin, pmax + 1):
        w = (target * P).__floor__() + 1
        f = CNF(); seen = set()
        for a in range(P):
            for d in range(1, D + 1):
                c = tuple(sorted({(a + j * d) % P for j in range(k)}))
                if c in seen: continue
                seen.add(c); f.append([-(x + 1) for x in c])
        enc = CardEnc.atleast(lits=list(range(1, P + 1)), bound=w, top_id=P, encoding=EncType.totalizer)
        f.extend(enc.clauses)
        s = Solver(name="cadical195", bootstrap_with=f.clauses)
        timer = threading.Timer(secs, s.interrupt); timer.start()
        t = time.time(); r = s.solve_limited(expect_interrupt=True); timer.cancel()
        rec = {"k": k, "D": D, "P": P, "w": w, "secs": round(time.time() - t, 1)}
        if r is True:
            m = s.get_model(); word = [1 if m[i] > 0 else 0 for i in range(P)]
            ok = check(word, k, D) and sum(word) >= w
            rec.update(status="SAT" if ok else "BAD_MODEL", ones=sum(word), word="".join(map(str, word)))
            if ok: target = Fraction(sum(word), P)
        else:
            rec["status"] = "UNSAT" if r is False else "unknown"
        s.delete(); print(json.dumps(rec), flush=True)

if __name__ == "__main__":
    main()
