#!/usr/bin/env python3
"""Minimal, independent RUP/DRAT proof and SAT model verifier (stdlib only).
Verifies ASCII RUP/DRAT proofs via Reverse Unit Propagation and SAT models
directly against DIMACS CNF. Shares zero code with any solver.
"""
from __future__ import annotations
import hashlib, sys
from pathlib import Path

def sha256_lf(text: str) -> str:
    return hashlib.sha256(text.replace("\r\n", "\n").replace("\r", "\n").encode("utf-8")).hexdigest()

def parse_dimacs(cnf_text: str) -> tuple[int, list[list[int]]]:
    n_vars: int | None = None
    clauses, cur = [], []
    for raw in cnf_text.splitlines():
        line = raw.strip()
        if not line or line.startswith("c"): continue
        if line.startswith("%"): break
        if line.startswith("p"):
            parts = line.split()
            if len(parts) != 4 or parts[1] != "cnf" or int(parts[2]) < 0 or int(parts[3]) < 0:
                raise ValueError(f"invalid DIMACS header: {line!r}")
            n_vars = int(parts[2])
        elif n_vars is None: raise ValueError("clause data before 'p cnf' header")
        else:
            for lit in map(int, line.split()):
                if lit == 0: clauses.append(cur); cur = []
                elif 1 <= abs(lit) <= n_vars: cur.append(lit)
                else: raise ValueError(f"literal {lit} out of range 1..{n_vars}")
    if n_vars is None or cur: raise ValueError("missing 'p cnf' header or unterminated clause")
    return n_vars, clauses

def parse_rup(proof_text: str, n_vars: int) -> list[tuple[str, list[int]]]:
    steps: list[tuple[str, list[int]]] = []
    for lineno, raw in enumerate(proof_text.splitlines(), 1):
        line = raw.strip()
        if not line or line.startswith("c"): continue
        toks = line.split()
        kind, body = ("d", toks[1:]) if toks[0] == "d" else ("a", toks)
        if not body or body[-1] != "0": raise ValueError(f"line {lineno}: missing trailing 0")
        lits = [int(t) for t in body[:-1]]
        if any(lit == 0 or abs(lit) > n_vars for lit in lits): raise ValueError(f"line {lineno}: literal out of range 1..{n_vars}")
        steps.append((kind, lits))
    return steps

def verify_rup(cnf_text: str, proof_text: str) -> tuple[bool, dict]:
    info = {"cnf_sha256": sha256_lf(cnf_text), "rup_sha256": sha256_lf(proof_text),
            "n_vars": 0, "n_clauses": 0, "added": 0, "deleted": 0, "derived_empty": False, "error": None}
    try:
        n_vars, orig = parse_dimacs(cnf_text)
        steps = parse_rup(proof_text, n_vars)
    except ValueError as exc:
        info["error"] = str(exc); return False, info
    info["n_vars"], info["n_clauses"] = n_vars, len(orig)
    db, active, units, by_key = [], [], [], {}
    watches = {s * v: [] for v in range(1, n_vars + 1) for s in (1, -1)}
    has_empty = False
    def clean(ls: list[int]) -> list[int] | None:
        s = set(ls)
        return None if any(-x in s for x in s) else list(dict.fromkeys(ls))

    def add_clause(raw_lits: list[int]) -> None:
        nonlocal has_empty
        c = clean(raw_lits)
        if c is None: return
        if not c: has_empty = True; return
        cid = len(db); db.append(c); active.append(True)
        by_key.setdefault(tuple(sorted(c)), []).append(cid)
        (units if len(c) == 1 else watches[c[0]]).append(cid)
        if len(c) >= 2: watches[c[1]].append(cid)

    for cl in orig: add_clause(cl)

    def is_rup(clause: list[int]) -> bool:
        if has_empty: return True
        val, queue = [0] * (n_vars + 1), []
        def assign(lit: int) -> bool:
            v, s = abs(lit), 1 if lit > 0 else -1
            if val[v] == -s: return False
            if val[v] == 0: val[v] = s; queue.append(lit)
            return True
        if any(active[cid] and not assign(db[cid][0]) for cid in units): return True
        if any(not assign(-lit) for lit in clause): return True
        head = 0
        while head < len(queue):
            falsified = -queue[head]; head += 1; wlist = watches[falsified]; i = k = 0
            while i < len(wlist):
                cid = wlist[i]; i += 1
                if not active[cid]: continue
                c = db[cid]
                if c[0] == falsified: c[0], c[1] = c[1], c[0]
                if val[abs(c[0])] == (1 if c[0] > 0 else -1): wlist[k] = cid; k += 1; continue
                for j in range(2, len(c)):
                    if val[abs(c[j])] != (-1 if c[j] > 0 else 1):
                        c[1], c[j] = c[j], c[1]; watches[c[1]].append(cid); break
                else:
                    wlist[k] = cid; k += 1
                    if not assign(c[0]): wlist[k:] = wlist[i:]; return True
            del wlist[k:]
        return False

    for idx, (kind, lits) in enumerate(steps, 1):
        if kind == "d":
            c = clean(lits)
            if c and (cids := by_key.get(tuple(sorted(c)))): active[cids.pop()] = False
            info["deleted"] += 1
        elif not is_rup(lits):
            info["error"] = f"step {idx}: clause {lits} failed RUP check"; return False, info
        else:
            info["added"] += 1
            if not lits: info["derived_empty"] = True; return True, info
            add_clause(lits)
    info["error"] = "proof terminated without deriving empty clause 0"
    return False, info

def verify_model(cnf_text: str, model) -> tuple[bool, dict]:
    info = {"cnf_sha256": sha256_lf(cnf_text), "n_vars": 0, "n_clauses": 0, "error": None}
    try: n_vars, clauses = parse_dimacs(cnf_text)
    except ValueError as exc: info["error"] = str(exc); return False, info
    info["n_vars"], info["n_clauses"] = n_vars, len(clauses)
    assign = [0] * (n_vars + 1)
    if isinstance(model, dict): items = [(v, 1 if b else -1) for v, b in model.items()]
    elif isinstance(model, (list, tuple)) and len(model) == n_vars + 1 and all(isinstance(x, bool) for x in model):
        items = [(v, 1 if model[v] else -1) for v in range(1, n_vars + 1)]
    else:
        if any(isinstance(lit, bool) or lit == 0 or abs(lit) > n_vars for lit in model):
            info["error"] = "invalid model literal"; return False, info
        items = [(abs(lit), 1 if lit > 0 else -1) for lit in model]
    for v, s in items:
        if not (1 <= v <= n_vars) or assign[v] == -s:
            info["error"] = f"invalid or contradictory assignment for var {v}"; return False, info
        assign[v] = s
    for idx, cl in enumerate(clauses, 1):
        if not any(assign[abs(lit)] == (1 if lit > 0 else -1) for lit in cl):
            info["error"] = f"clause {idx} ({cl}) is not satisfied"; return False, info
    return True, info

def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    if len(args) != 2: print("usage: verify_rup.py <formula.cnf> <proof.rup>", file=sys.stderr); return 2
    ok, info = verify_rup(Path(args[0]).read_text(encoding="utf-8"), Path(args[1]).read_text(encoding="utf-8"))
    print(("VERIFIED UNSAT" if ok else f"REJECTED: {info['error']}"), f"(added={info['added']} deleted={info['deleted']})")
    print(f"cnf_sha256={info['cnf_sha256']} rup_sha256={info['rup_sha256']}")
    return 0 if ok else 1

if __name__ == "__main__": raise SystemExit(main())
