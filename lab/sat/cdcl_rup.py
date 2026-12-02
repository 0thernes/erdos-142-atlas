#!/usr/bin/env python3
"""Pure-Python stdlib CDCL SAT solver with RUP/DRAT proof logging.

Implements:
  - 2-watched literals (2WL) unit propagation
  - 1-UIP conflict analysis with recursive clause minimization
  - Non-chronological backjumping
  - EVSIDS variable branching with phase saving
  - Luby restarts
  - Clean RUP proof emission (every learned clause + final empty clause 0)
  - Built-in SAT model sanity verification

Zero external dependencies; pairs with the independent verifier verify_rup.py.
"""
from __future__ import annotations

import argparse
import heapq
import sys
import time
from pathlib import Path


def _luby(i: int) -> int:
    """1-indexed Luby restart sequence: 1, 1, 2, 1, 1, 2, 4, ..."""
    k = 1
    while (1 << k) - 1 < i:
        k += 1
    if i == (1 << k) - 1:
        return 1 << (k - 1)
    return _luby(i - (1 << (k - 1)) + 1)


def parse_dimacs(cnf_text: str) -> tuple[int, list[list[int]]]:
    """Parse DIMACS CNF text into (n_vars, clauses)."""
    n_vars: int | None = None
    clauses: list[list[int]] = []
    cur: list[int] = []
    for raw in cnf_text.splitlines():
        line = raw.strip()
        if not line or line.startswith("c"):
            continue
        if line.startswith("%"):
            break
        if line.startswith("p"):
            parts = line.split()
            if len(parts) != 4 or parts[1] != "cnf":
                raise ValueError(f"invalid DIMACS header: {line!r}")
            n_vars = int(parts[2])
            if n_vars < 0 or int(parts[3]) < 0:
                raise ValueError(f"negative count in DIMACS header: {line!r}")
            continue
        if n_vars is None:
            raise ValueError("clause data before 'p cnf' header")
        for tok in line.split():
            lit = int(tok)
            if lit == 0:
                clauses.append(cur)
                cur = []
            elif 1 <= abs(lit) <= n_vars:
                cur.append(lit)
            else:
                raise ValueError(f"literal {lit} out of range 1..{n_vars}")
    if n_vars is None:
        raise ValueError("missing 'p cnf' header")
    if cur:
        raise ValueError("unterminated clause at end of DIMACS CNF")
    return n_vars, clauses


def format_dimacs(n_vars: int, clauses: list[list[int]]) -> str:
    """Format (n_vars, clauses) as deterministic LF-terminated DIMACS CNF."""
    lines = [f"p cnf {n_vars} {len(clauses)}"]
    for cl in clauses:
        lines.append((" ".join(str(lit) for lit in cl) + " 0").lstrip())
    return "\n".join(lines) + "\n"


def _check_model(n_vars: int, orig_clauses: list[list[int]], model: list[int]) -> None:
    """Assert that model satisfies every original clause."""
    if len(model) != n_vars:
        raise RuntimeError(f"model length {len(model)} != n_vars {n_vars}")
    val = [0] * (n_vars + 1)
    for lit in model:
        v = abs(lit)
        if not (1 <= v <= n_vars) or val[v] != 0:
            raise RuntimeError(f"invalid or duplicate literal {lit} in model")
        val[v] = 1 if lit > 0 else -1
    for idx, cl in enumerate(orig_clauses, 1):
        if not any((val[lit] == 1 if lit > 0 else val[-lit] == -1) for lit in cl):
            raise RuntimeError(f"internal error: model falsifies original clause {idx}: {cl}")


class CDCLSolver:
    """CDCL SAT solver emitting pure RUP unsatisfiability certificates."""

    def __init__(self, n_vars: int, orig_clauses: list[list[int]], emit_proof: bool = True,
                 restart_base: int = 100, var_decay: float = 0.95):
        if n_vars < 0:
            raise ValueError("n_vars must be non-negative")
        self.n_vars = n_vars
        self.orig_clauses = [list(c) for c in orig_clauses]
        self.emit_proof = emit_proof
        self.restart_base = restart_base
        self.var_decay = var_decay

        self.clauses: list[list[int]] = []
        self.watches: list[list[int]] = [[] for _ in range(2 * n_vars + 2)]
        self.val: list[int] = [0] * (n_vars + 1)
        self.level: list[int] = [0] * (n_vars + 1)
        self.reason: list[int] = [-1] * (n_vars + 1)
        self.saved_phase: list[int] = [-1] * (n_vars + 1)
        self.trail: list[int] = []
        self.trail_lim: list[int] = []
        self.qhead: int = 0

        self.activity: list[float] = [0.0] * (n_vars + 1)
        self.var_inc: float = 1.0
        self.order_heap: list[tuple[float, int]] = []
        self.seen: list[int] = [0] * (n_vars + 1)
        self.seen_stamp: int = 0

        self.proof_lines: list[str] = []
        self.unsat_at_init: bool = False

        # Stats
        self.decisions = 0
        self.conflicts = 0
        self.propagations = 0
        self.restarts = 0
        self.learnt_count = 0
        self.minimized_lits = 0

        self._load_clauses()

    @staticmethod
    def _lidx(lit: int) -> int:
        return (lit << 1) if lit > 0 else ((-lit << 1) | 1)

    def _lit_val(self, lit: int) -> int:
        return self.val[lit] if lit > 0 else -self.val[-lit]

    def _enqueue(self, lit: int, reason_cid: int) -> bool:
        v = lit if lit > 0 else -lit
        s = 1 if lit > 0 else -1
        cur = self.val[v]
        if cur != 0:
            return cur == s
        self.val[v] = s
        self.level[v] = len(self.trail_lim)
        self.reason[v] = reason_cid
        self.trail.append(lit)
        return True

    def _load_clauses(self) -> None:
        # Initialize activity softly from literal occurrences for deterministic good order
        for raw in self.orig_clauses:
            seen: set[int] = set()
            taut = False
            cl: list[int] = []
            for lit in raw:
                v = abs(lit)
                if not (1 <= v <= self.n_vars):
                    raise ValueError(f"literal {lit} out of range 1..{self.n_vars}")
                if -lit in seen:
                    taut = True
                    break
                if lit not in seen:
                    seen.add(lit)
                    cl.append(lit)
            if taut:
                continue
            if not cl:
                self.unsat_at_init = True
                return
            if len(cl) == 1:
                if not self._enqueue(cl[0], -1):
                    self.unsat_at_init = True
                    return
                continue
            cid = len(self.clauses)
            self.clauses.append(cl)
            self.watches[self._lidx(cl[0])].append(cid)
            self.watches[self._lidx(cl[1])].append(cid)
            for lit in cl:
                self.activity[abs(lit)] += 1.0 / len(cl)
        self._rebuild_heap()

    def _rebuild_heap(self) -> None:
        self.order_heap = [(-self.activity[v], v) for v in range(1, self.n_vars + 1) if self.val[v] == 0]
        heapq.heapify(self.order_heap)

    def _bump_var(self, v: int) -> None:
        act = self.activity[v] + self.var_inc
        self.activity[v] = act
        if act > 1e100:
            for i in range(1, self.n_vars + 1):
                self.activity[i] *= 1e-100
            self.var_inc *= 1e-100
            self._rebuild_heap()
        elif self.val[v] == 0:
            heapq.heappush(self.order_heap, (-act, v))

    def _cancel_until(self, target_level: int) -> None:
        val = self.val
        reason = self.reason
        saved = self.saved_phase
        trail = self.trail
        heap = self.order_heap
        act = self.activity
        while len(self.trail_lim) > target_level:
            lim = self.trail_lim.pop()
            while len(trail) > lim:
                lit = trail.pop()
                v = lit if lit > 0 else -lit
                saved[v] = val[v]
                val[v] = 0
                reason[v] = -1
                heapq.heappush(heap, (-act[v], v))
        self.qhead = len(trail)
        if len(heap) > 4 * self.n_vars + 64:
            self._rebuild_heap()

    def _propagate(self) -> int:
        """2-watched-literals propagation; returns conflicting cid or -1."""
        val = self.val
        clauses = self.clauses
        watches = self.watches
        trail = self.trail
        while self.qhead < len(trail):
            p = trail[self.qhead]
            self.qhead += 1
            self.propagations += 1
            falsified = -p
            f_idx = (falsified << 1) if falsified > 0 else ((-falsified << 1) | 1)
            wlist = watches[f_idx]
            i = 0
            k = 0
            n = len(wlist)
            while i < n:
                cid = wlist[i]
                i += 1
                c = clauses[cid]
                if c[0] == falsified:
                    c[0], c[1] = c[1], c[0]
                first = c[0]
                first_val = val[first] if first > 0 else -val[-first]
                if first_val == 1:
                    wlist[k] = cid
                    k += 1
                    continue
                found = False
                for j in range(2, len(c)):
                    lit = c[j]
                    lv = val[lit] if lit > 0 else -val[-lit]
                    if lv != -1:
                        c[1], c[j] = lit, c[1]
                        l_idx = (lit << 1) if lit > 0 else ((-lit << 1) | 1)
                        watches[l_idx].append(cid)
                        found = True
                        break
                if found:
                    continue
                wlist[k] = cid
                k += 1
                if first_val == -1:
                    wlist[k:] = wlist[i:]
                    self.qhead = len(trail)
                    return cid
                self._enqueue(first, cid)
            del wlist[k:]
        return -1

    def _analyze(self, confl_cid: int) -> tuple[list[int], int]:
        """1-UIP conflict analysis with recursive clause minimization."""
        cur_level = len(self.trail_lim)
        self.seen_stamp += 1
        stamp = self.seen_stamp
        seen = self.seen
        level = self.level
        reason = self.reason
        clauses = self.clauses
        trail = self.trail

        learnt: list[int] = [0]
        path_c = 0
        p: int | None = None
        idx = len(trail) - 1

        while True:
            c = clauses[confl_cid]
            start = 0 if p is None else 1
            for j in range(start, len(c)):
                q = c[j]
                v = q if q > 0 else -q
                if seen[v] != stamp and level[v] > 0:
                    seen[v] = stamp
                    self._bump_var(v)
                    if level[v] >= cur_level:
                        path_c += 1
                    else:
                        learnt.append(q)
            while seen[abs(trail[idx])] != stamp:
                idx -= 1
            p = trail[idx]
            pv = p if p > 0 else -p
            confl_cid = reason[pv]
            seen[pv] = 0
            path_c -= 1
            idx -= 1
            if path_c == 0:
                break

        learnt[0] = -p

        # Recursive clause minimization (Sorensson & Biere 2009); preserves RUP!
        if len(learnt) > 2:
            in_learnt = {abs(q) for q in learnt[1:]}
            abstract_levels = 0
            for q in learnt[1:]:
                abstract_levels |= 1 << (level[abs(q)] & 63)
            cache: dict[int, bool] = {}

            def is_redundant(v: int) -> bool:
                r_cid = reason[v]
                if r_cid == -1:
                    return False
                rc = clauses[r_cid]
                for j in range(1, len(rc)):
                    u = abs(rc[j])
                    lu = level[u]
                    if lu == 0 or u in in_learnt:
                        continue
                    if not (abstract_levels & (1 << (lu & 63))):
                        return False
                    cached = cache.get(u)
                    if cached is False:
                        return False
                    if cached is True:
                        continue
                    res = is_redundant(u)
                    cache[u] = res
                    if not res:
                        return False
                return True

            kept = [learnt[0]]
            for q in learnt[1:]:
                if is_redundant(abs(q)):
                    self.minimized_lits += 1
                else:
                    kept.append(q)
            learnt = kept

        if len(learnt) == 1:
            return learnt, 0

        # Put highest-level literal in learnt[1] for 2WL soundness across backtracks
        best_i = 1
        bt_level = level[abs(learnt[1])]
        for i in range(2, len(learnt)):
            lv = level[abs(learnt[i])]
            if lv > bt_level:
                bt_level = lv
                best_i = i
        if best_i != 1:
            learnt[1], learnt[best_i] = learnt[best_i], learnt[1]
        return learnt, bt_level

    def _pick_branch_var(self) -> int:
        val = self.val
        heap = self.order_heap
        while heap:
            _neg_act, v = heapq.heappop(heap)
            if val[v] == 0:
                return v
        for v in range(1, self.n_vars + 1):
            if val[v] == 0:
                return v
        return 0

    def _emit(self, clause: list[int]) -> None:
        if self.emit_proof:
            if clause:
                self.proof_lines.append(" ".join(str(lit) for lit in clause) + " 0")
            else:
                self.proof_lines.append("0")

    def solve(self) -> dict:
        t0 = time.perf_counter()
        if self.unsat_at_init:
            self._emit([])
            return self._result(False, None, t0)

        conflicts_since_restart = 0
        restart_limit = self.restart_base * _luby(1)

        while True:
            confl = self._propagate()
            if confl != -1:
                self.conflicts += 1
                conflicts_since_restart += 1
                if not self.trail_lim:
                    self._emit([])
                    return self._result(False, None, t0)
                learnt, bt_level = self._analyze(confl)
                self._cancel_until(bt_level)
                self._emit(learnt)
                self.learnt_count += 1
                if len(learnt) == 1:
                    self._enqueue(learnt[0], -1)
                else:
                    cid = len(self.clauses)
                    self.clauses.append(learnt)
                    self.watches[self._lidx(learnt[0])].append(cid)
                    self.watches[self._lidx(learnt[1])].append(cid)
                    self._enqueue(learnt[0], cid)
                self.var_inc /= self.var_decay
            else:
                if conflicts_since_restart >= restart_limit:
                    self._cancel_until(0)
                    self.restarts += 1
                    conflicts_since_restart = 0
                    restart_limit = self.restart_base * _luby(self.restarts + 1)
                var = self._pick_branch_var()
                if var == 0:
                    model = [v if self.val[v] == 1 else -v for v in range(1, self.n_vars + 1)]
                    _check_model(self.n_vars, self.orig_clauses, model)
                    return self._result(True, model, t0)
                self.decisions += 1
                self.trail_lim.append(len(self.trail))
                lit = var if self.saved_phase[var] == 1 else -var
                self._enqueue(lit, -1)

    def _result(self, sat: bool, model: list[int] | None, t0: float) -> dict:
        proof_text = ("\n".join(self.proof_lines) + "\n") if (not sat and self.emit_proof) else None
        return {
            "sat": sat,
            "model": model,
            "proof": proof_text,
            "proof_steps": len(self.proof_lines) if not sat else 0,
            "stats": {
                "decisions": self.decisions,
                "conflicts": self.conflicts,
                "propagations": self.propagations,
                "restarts": self.restarts,
                "learnt": self.learnt_count,
                "minimized_lits": self.minimized_lits,
                "elapsed_s": round(time.perf_counter() - t0, 6),
            },
        }


def solve_cnf(n_vars: int, clauses: list[list[int]], emit_proof: bool = True) -> dict:
    """Solve a CNF and return {'sat', 'model', 'proof', 'proof_steps', 'stats'}."""
    return CDCLSolver(n_vars, clauses, emit_proof=emit_proof).solve()


def solve_dimacs(cnf_text: str, emit_proof: bool = True) -> dict:
    """Parse DIMACS CNF text, solve with CDCL, and emit RUP proof on UNSAT."""
    n_vars, clauses = parse_dimacs(cnf_text)
    return solve_cnf(n_vars, clauses, emit_proof=emit_proof)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Pure-Python CDCL SAT solver with RUP proof logging.")
    parser.add_argument("cnf", help="path to DIMACS .cnf file")
    parser.add_argument("--proof", metavar="FILE", default=None, help="write RUP proof to FILE on UNSAT")
    parser.add_argument("--verify", action="store_true", help="verify result using independent verify_rup.py")
    args = parser.parse_args(argv)

    cnf_text = Path(args.cnf).read_text(encoding="utf-8")
    res = solve_dimacs(cnf_text, emit_proof=bool(args.proof or args.verify))
    st = res["stats"]
    print(f"c decisions={st['decisions']} conflicts={st['conflicts']} learnt={st['learnt']} "
          f"restarts={st['restarts']} time={st['elapsed_s']:.4f}s")
    if res["sat"]:
        print("s SATISFIABLE")
        print("v " + " ".join(str(x) for x in res["model"]) + " 0")
        if args.verify:
            sys.path.insert(0, str(Path(__file__).resolve().parent))
            import verify_rup
            ok, info = verify_rup.verify_model(cnf_text, res["model"])
            print(f"c model_verified={ok} cnf_sha256={info['cnf_sha256']}")
            if not ok:
                print(f"c ERROR: {info['error']}", file=sys.stderr)
                return 1
        return 10
    print("s UNSATISFIABLE")
    if args.proof:
        Path(args.proof).write_text(res["proof"], encoding="ascii", newline="\n")
        print(f"c wrote RUP proof ({res['proof_steps']} steps) to {args.proof}")
    if args.verify:
        sys.path.insert(0, str(Path(__file__).resolve().parent))
        import verify_rup
        ok, info = verify_rup.verify_rup(cnf_text, res["proof"])
        print(f"c rup_verified={ok} added={info['added']} cnf_sha256={info['cnf_sha256']} rup_sha256={info['rup_sha256']}")
        if not ok:
            print(f"c ERROR: {info['error']}", file=sys.stderr)
            return 1
    return 20


if __name__ == "__main__":
    raise SystemExit(main())
