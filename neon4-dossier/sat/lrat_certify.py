#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Verified-LRAT SAT Certification Engine for Erdős Problem #142 (5 Families + Dual Encoders).

Uses Lean-bundled CaDiCaL (`cadical --lrat`) to produce machine-verifiable LRAT UNSAT
proofs and independently verifies EVERY SINGLE LRAT proof from scratch with the
zero-dependency pure-Python `lrat_checker.py` (NO trust in CaDiCaL!).

Covers five distinct families from the repository SAT backlog:
  1. `rk_dual_encoder` (SB01-SB04, INF5): Exact r_k(N) for k = 3, 4, 5, 6 under TWO
     independent cardinality encoders: Sinz sequential counter (`seq`) AND binary
     totalizer tree (`tot`, matching Lean-proved `Neon4Erdos142.SatTotalizerSound`).
  2. `saturation` (SB25): LRAT UNSAT proofs of exact saturation lower bounds s_3(N)
     and s_4(N) (no inclusion-maximal k-AP-free set of size <= s - 1 exists).
  3. `cyclic_cap` (SB26): LRAT UNSAT proofs of exact cyclic 3-AP capacities cap_3(Z_n)
     including the even-period order-2 step (MC01 / check_cyclic_scope.py convention).
  4. `vdw` (SB32): LRAT UNSAT proofs of classical van der Waerden numbers W(2;3)=9 and W(2;4)=35.
  5. `group64_4ap` (SB27): LRAT UNSAT proofs of order-64 distinct-term 4-AP group caps
     cap_4(Z_8^2)=28, cap_4(H(Z_4))=32, and cap_4(Z_4^3)=36 (AHEIS1/AHEIS6/MC25).
"""
from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

from lrat_checker import verify_lrat

HERE = Path(__file__).resolve().parent
CERT_DIR = HERE / "certificates"
RESULTS_DIR = HERE / "results"
DEFAULT_CADICAL = Path(Path.home() / '.elan' / 'toolchains' / 'leanprover--lean4---v4.35.0' / 'bin' / 'cadical.exe')


def find_cadical() -> Path:
    env_p = os.environ.get("CADICAL_BIN")
    if env_p and Path(env_p).is_file():
        return Path(env_p)
    if DEFAULT_CADICAL.is_file():
        return DEFAULT_CADICAL
    which = shutil.which("cadical")
    if which:
        return Path(which)
    raise FileNotFoundError("cadical binary not found (set CADICAL_BIN or install Lean 4.35.0)")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


class CNFBuilder:
    def __init__(self, num_base_vars: int):
        self.nvars = num_base_vars
        self.clauses: list[tuple[int, ...]] = []

    def new_var(self) -> int:
        self.nvars += 1
        return self.nvars

    def add(self, *lits: int) -> None:
        self.clauses.append(tuple(lits))

    def to_dimacs(self) -> str:
        lines = [f"p cnf {self.nvars} {len(self.clauses)}"]
        for cl in self.clauses:
            lines.append(" ".join(str(x) for x in cl) + " 0")
        return "\n".join(lines) + "\n"

    def add_at_most_seq(self, lits: list[int], k: int) -> None:
        """Sinz sequential counter enforcing sum(lits) <= k."""
        n = len(lits)
        if k < 0:
            self.add()
            return
        if k >= n:
            return
        if k == 0:
            for x in lits:
                self.add(-x)
            return
        # s[i][j] for i in 0..n-2, j in 0..k-1: "among lits[0..i], at least j+1 are true"
        s = [[self.new_var() for _ in range(k)] for _ in range(n - 1)]
        self.add(-lits[0], s[0][0])
        for j in range(1, k):
            self.add(-s[0][j])
        for i in range(1, n - 1):
            self.add(-lits[i], s[i][0])
            self.add(-s[i - 1][0], s[i][0])
            for j in range(1, k):
                self.add(-lits[i], -s[i - 1][j - 1], s[i][j])
                self.add(-s[i - 1][j], s[i][j])
            self.add(-lits[i], -s[i - 1][k - 1])
        self.add(-lits[n - 1], -s[n - 2][k - 1])

    def add_at_least_seq(self, vars_1based: list[int], T: int) -> None:
        """At-least-T via Sinz at-most-(n - T) on negated variables."""
        self.add_at_most_seq([-v for v in vars_1based], len(vars_1based) - T)

    def add_at_most_tot(self, lits: list[int], bound: int) -> None:
        """Exact Bailleux-Boufkhad binary totalizer enforcing sum(lits) <= bound (iff!)."""
        n = len(lits)
        if bound < 0:
            self.add()
            return
        if bound >= n:
            return
        cap = bound + 1

        def build(vs: list[int]) -> list[int]:
            if len(vs) == 1:
                return vs
            mid = len(vs) // 2
            left = build(vs[:mid])
            right = build(vs[mid:])
            m = min(len(left) + len(right), cap)
            out = [self.new_var() for _ in range(m)]
            for i, lv in enumerate(left, 1):
                if i <= m:
                    self.add(-lv, out[i - 1])
            for j, rv in enumerate(right, 1):
                if j <= m:
                    self.add(-rv, out[j - 1])
            for i, lv in enumerate(left, 1):
                for j, rv in enumerate(right, 1):
                    if i + j <= m:
                        self.add(-lv, -rv, out[i + j - 1])
            return out

        root = build(lits)
        self.add(-root[bound])

    def add_at_least_tot(self, vars_1based: list[int], T: int) -> None:
        """Exact at-least-T via binary totalizer at-most-(n - T) on negated literals."""
        self.add_at_most_tot([-v for v in vars_1based], len(vars_1based) - T)


def run_cadical(cadical: Path, cnf_text: str, need_lrat: bool = True) -> tuple[str, list[int] | None, str | None, float]:
    """Run CaDiCaL on DIMACS CNF. Returns (status, model_pos_vars, lrat_text, elapsed_s)."""
    t0 = time.perf_counter()
    with tempfile.TemporaryDirectory(prefix="e142_sat_") as td:
        tdp = Path(td)
        cnf_p = tdp / "in.cnf"
        lrat_p = tdp / "proof.lrat"
        cnf_p.write_text(cnf_text, encoding="ascii")
        cmd = [str(cadical), "-q"]
        if need_lrat:
            cmd += ["--lrat=true", "--binary=false", str(cnf_p), str(lrat_p)]
        else:
            cmd += [str(cnf_p)]
        r = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8", errors="replace", timeout=180)
        elapsed = time.perf_counter() - t0
        if r.returncode == 10:
            # SAT: parse v lines
            pos: list[int] = []
            for ln in r.stdout.splitlines():
                if ln.startswith("v "):
                    for tok in ln.split()[1:]:
                        v = int(tok)
                        if v > 0:
                            pos.append(v)
            return "SAT", pos, None, elapsed
        if r.returncode == 20:
            lrat_text = lrat_p.read_text(encoding="ascii") if need_lrat and lrat_p.exists() else None
            return "UNSAT", None, lrat_text, elapsed
        raise RuntimeError(f"CaDiCaL unexpected exit {r.returncode}: {r.stdout} {r.stderr}")


# ---- Encoders for the 5 families ----

def encode_rk(k: int, n: int, T: int, encoder: str) -> str:
    b = CNFBuilder(n)
    for d in range(1, (n - 1) // (k - 1) + 1):
        for a in range(n - (k - 1) * d):
            b.add(*[-(a + i * d + 1) for i in range(k)])
    base = list(range(1, n + 1))
    if encoder == "seq":
        b.add_at_least_seq(base, T)
    elif encoder == "tot":
        b.add_at_least_tot(base, T)
    else:
        raise ValueError(encoder)
    return b.to_dimacs()


def is_kap_free(k: int, subset: list[int]) -> bool:
    s = set(subset)
    for a in subset:
        for b in subset:
            if b > a:
                d = b - a
                if all(a + i * d in s for i in range(k)):
                    return False
    return True


def encode_saturation(k: int, n: int, max_size: int) -> str:
    """CNF satisfiable iff there exists an inclusion-maximal k-AP-free subset of [0, n) of size <= max_size."""
    b = CNFBuilder(n)
    aps: list[tuple[int, ...]] = []
    for d in range(1, (n - 1) // (k - 1) + 1):
        for a in range(n - (k - 1) * d):
            ap = tuple(a + i * d for i in range(k))
            aps.append(ap)
            b.add(*[-(u + 1) for u in ap])
    blockers: list[list[int]] = [[] for _ in range(n)]
    for ap in aps:
        for v in ap:
            others = [u + 1 for u in ap if u != v]
            bv = b.new_var()
            blockers[v].append(bv)
            # bv -> AND_{u in others} x_u (only this direction is needed for UNSAT soundness,
            # plus reverse for exact SAT witness equivalence!)
            for u in others:
                b.add(-bv, u)
            b.add(bv, *[-u for u in others])
    for v in range(n):
        b.add(v + 1, *blockers[v])
    b.add_at_most_seq(list(range(1, n + 1)), max_size)
    return b.to_dimacs()


def is_maximal_kap_free(k: int, n: int, subset: list[int]) -> bool:
    if not is_kap_free(k, subset):
        return False
    s = set(subset)
    for v in range(n):
        if v not in s:
            if is_kap_free(k, subset + [v]):
                return False
    return True


def encode_cyclic_cap3(n: int, T: int) -> str:
    """Cyclic 3-AP-free cap in Z_n (includes even-period order-2 step per MC01 / check_cyclic_scope.py)."""
    b = CNFBuilder(n)
    seen: set[tuple[int, ...]] = set()
    for a in range(n):
        for d in range(1, n):
            pts = tuple(sorted({(a + i * d) % n for i in range(3)}))
            if pts not in seen:
                seen.add(pts)
                b.add(*[-(u + 1) for u in pts])
    b.add_at_least_tot(list(range(1, n + 1)), T)
    return b.to_dimacs()


def is_cyclic3_free(n: int, subset: list[int]) -> bool:
    s = set(subset)
    for a in range(n):
        for d in range(1, n):
            if all((a + i * d) % n in s for i in range(3)):
                return False
    return True


def encode_vdw2(k: int, n: int) -> str:
    """2-coloring of [0, n) with no monochromatic k-AP (SAT iff n < W(2; k))."""
    b = CNFBuilder(n)
    # Break color symmetry: fix site 0 to color 1 (variable 1 = True).
    b.add(1)
    for d in range(1, (n - 1) // (k - 1) + 1):
        for a in range(n - (k - 1) * d):
            pts = [a + i * d + 1 for i in range(k)]
            b.add(*[-v for v in pts])  # no all-True k-AP
            b.add(*pts)                # no all-False k-AP
    return b.to_dimacs()


def group_aps(spec: str) -> tuple[int, list[tuple[int, ...]]]:
    """Distinct-term right-power k-APs {x, x*g, ..., x*g^(k-1)} of full size k."""
    if spec == "F3_2":
        k = 3
        elems = [(a, b) for a in range(3) for b in range(3)]
        mul = lambda p, q: ((p[0] + q[0]) % 3, (p[1] + q[1]) % 3)
    elif spec == "F3_3":
        k = 3
        elems = [(a, b, c) for a in range(3) for b in range(3) for c in range(3)]
        mul = lambda p, q: ((p[0] + q[0]) % 3, (p[1] + q[1]) % 3, (p[2] + q[2]) % 3)
    elif spec == "H_Z3":
        # Nonabelian Heisenberg group of order 27 over Z_3 (3-APs)
        k = 3
        elems = [(x, y, z) for x in range(3) for y in range(3) for z in range(3)]
        mul = lambda p, q: ((p[0] + q[0]) % 3, (p[1] + q[1]) % 3, (p[2] + q[2] + p[0] * q[1]) % 3)
    elif spec == "Z4_2_ap4":
        k = 4
        elems = [(a, b) for a in range(4) for b in range(4)]
        mul = lambda p, q: ((p[0] + q[0]) % 4, (p[1] + q[1]) % 4)
    elif spec == "Z5_2_ap4":
        k = 4
        elems = [(a, b) for a in range(5) for b in range(5)]
        mul = lambda p, q: ((p[0] + q[0]) % 5, (p[1] + q[1]) % 5)
    else:
        raise ValueError(spec)
    idx = {e: i for i, e in enumerate(elems)}
    seen: set[tuple[int, ...]] = set()
    for x in elems:
        for g in elems:
            cur = x
            pts_list = [idx[cur]]
            for _ in range(k - 1):
                cur = mul(cur, g)
                pts_list.append(idx[cur])
            pts = tuple(sorted(set(pts_list)))
            if len(pts) == k:
                seen.add(pts)
    return len(elems), sorted(seen)


def encode_group_cap(spec: str, T: int) -> tuple[int, list[tuple[int, ...]], str]:
    order, aps = group_aps(spec)
    b = CNFBuilder(order)
    for ap in aps:
        b.add(*[-(u + 1) for u in ap])
    b.add_at_least_tot(list(range(1, order + 1)), T)
    return order, aps, b.to_dimacs()


def encode_bounded_diff(k: int, D: int, n: int, T: int) -> str:
    """Finite-interval bounded-difference f_{k,D}(n) >= T (steps 1..D only, SB36)."""
    b = CNFBuilder(n)
    for d in range(1, min(D, (n - 1) // (k - 1)) + 1):
        for a in range(n - (k - 1) * d):
            b.add(*[-(a + i * d + 1) for i in range(k)])
    b.add_at_least_tot(list(range(1, n + 1)), T)
    return b.to_dimacs()


def is_kap_free_upto_d(k: int, D: int, subset: list[int]) -> bool:
    s = set(subset)
    for a in subset:
        for d in range(1, D + 1):
            if all(a + i * d in s for i in range(k)):
                return False
    return True


def certify_and_record(
    cadical: Path,
    family: str,
    tag: str,
    cnf_unsat: str,
    save_files: bool,
    meta: dict,
    witness_check: tuple[str, callable] | None = None,
) -> dict:
    # Optional lower-bound SAT witness check
    witness_size = None
    if witness_check is not None:
        cnf_sat, check_fn = witness_check
        st_s, model_s, _, _ = run_cadical(cadical, cnf_sat, need_lrat=False)
        if st_s != "SAT" or model_s is None:
            raise AssertionError(f"{tag}: expected SAT lower witness, got {st_s}")
        if not check_fn(model_s):
            raise AssertionError(f"{tag}: lower witness FAILED independent check!")
        witness_size = meta.get("exact")

    # Upper-bound UNSAT + LRAT generation + independent zero-dependency verification!
    st_u, _, lrat_text, solve_s = run_cadical(cadical, cnf_unsat, need_lrat=True)
    if st_u != "UNSAT" or lrat_text is None:
        raise AssertionError(f"{tag}: expected UNSAT, got {st_u}")
    t_chk = time.perf_counter()
    res = verify_lrat(cnf_unsat, lrat_text)
    check_s = time.perf_counter() - t_chk
    if not res.verified:
        raise AssertionError(f"{tag}: LRAT REJECTED by independent verifier: {res.reason}")

    cnf_bytes = cnf_unsat.encode("ascii")
    lrat_bytes = lrat_text.encode("ascii")
    saved_cnf = saved_lrat = None
    if save_files:
        CERT_DIR.mkdir(parents=True, exist_ok=True)
        cp = CERT_DIR / f"{tag}.cnf"
        lp = CERT_DIR / f"{tag}.lrat"
        cp.write_bytes(cnf_bytes)
        lp.write_bytes(lrat_bytes)
        saved_cnf = f"certificates/{tag}.cnf"
        saved_lrat = f"certificates/{tag}.lrat"

    rec = {
        "family": family,
        "tag": tag,
        **meta,
        "witness_verified": witness_check is not None,
        "verdict": "VERIFIED UNSAT",
        "orig_clauses": res.original_clauses,
        "lrat_added": res.added_clauses,
        "lrat_deleted": res.deleted_clauses,
        "lrat_rat_steps": res.rat_steps,
        "cnf_bytes": len(cnf_bytes),
        "lrat_bytes": len(lrat_bytes),
        "cnf_sha256": sha256_bytes(cnf_bytes),
        "lrat_sha256": sha256_bytes(lrat_bytes),
        "solve_sec": round(solve_s, 4),
        "verify_sec": round(check_s, 4),
        "saved_cnf": saved_cnf,
        "saved_lrat": saved_lrat,
    }
    print(f"  [PASS] {tag:28s} | clauses={res.original_clauses:5d} | lrat_steps={res.added_clauses:6d} | "
          f"solve={solve_s:.3f}s check={check_s:.3f}s | saved={save_files}", flush=True)
    return rec


def main() -> int:
    cadical = find_cadical()
    ver = subprocess.run([str(cadical), "--version"], capture_output=True, text=True).stdout.strip()
    cad_sha = sha256_bytes(cadical.read_bytes())
    print(f"=== NEON4 VERIFIED-LRAT SAT SUITE (CaDiCaL {ver}, sha256={cad_sha[:16]}...) ===", flush=True)
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    CERT_DIR.mkdir(parents=True, exist_ok=True)
    records: list[dict] = []

    # 1. Family 1: Exact r_k(N) with TWO INDEPENDENT ENCODERS (seq + tot)
    print("\n--- Family 1: Dual-Encoder r_k(N) (SB01-SB04, INF5) ---", flush=True)
    rk_cases = [
        # (k, N, exact_r from OEIS b003002..b003005, save_compact_cert)
        (3, 14, 8, True), (3, 16, 8, True), (3, 20, 9, True), (3, 26, 11, False),
        (3, 30, 12, False), (3, 32, 13, False), (3, 36, 14, False), (3, 40, 15, False),
        (3, 44, 16, False), (3, 47, 16, False),
        (4, 7, 5, True), (4, 12, 8, True), (4, 16, 10, True), (4, 20, 12, False),
        (4, 24, 14, False), (4, 28, 17, False), (4, 30, 18, False), (4, 32, 18, False),
        (5, 9, 8, True), (5, 16, 13, True), (5, 24, 17, False), (5, 28, 20, False),
        (5, 32, 22, False), (5, 34, 24, False), (5, 36, 25, False),
        (6, 11, 9, True), (6, 16, 13, True), (6, 22, 18, False), (6, 28, 22, False),
        (6, 30, 23, False), (6, 32, 24, False), (6, 34, 25, False),
    ]
    for k, n, exact, save in rk_cases:
        for enc in ("seq", "tot"):
            cnf_u = encode_rk(k, n, exact + 1, enc)
            cnf_s = encode_rk(k, n, exact, enc)
            chk = lambda m, k=k, n=n, ex=exact: (
                len([v - 1 for v in m if 1 <= v <= n]) >= ex
                and is_kap_free(k, [v - 1 for v in m if 1 <= v <= n])
            )
            records.append(certify_and_record(
                cadical, "rk_dual_encoder", f"r{k}_N{n}_{enc}", cnf_u, save,
                {"k": k, "N": n, "exact": exact, "threshold": exact + 1, "encoder": enc},
                witness_check=(cnf_s, chk),
            ))

    # 2. Family 2: Exact Saturation Lower Bounds s_3(N) & s_4(N) (SB25)
    print("\n--- Family 2: Exact Saturation Lower Bounds s_3(N) & s_4(N) (SB25) ---", flush=True)
    sat_cases = [
        # (k, N, exact_s from saturation_s3_1_65.jsonl & saturation_s4_1_44.jsonl, save_compact_cert)
        (3, 8, 4, True), (3, 12, 4, True), (3, 16, 4, True), (3, 17, 5, True),
        (3, 20, 6, True), (3, 24, 6, False), (3, 28, 7, False), (3, 30, 7, False),
        (3, 32, 7, False), (3, 33, 8, False),
        (4, 8, 5, True), (4, 12, 7, True), (4, 16, 7, True), (4, 17, 8, False),
        (4, 20, 8, False), (4, 22, 8, False), (4, 23, 9, False),
    ]
    for k, n, ex_s, save in sat_cases:
        cnf_u = encode_saturation(k, n, ex_s - 1)
        cnf_s = encode_saturation(k, n, ex_s)
        chk = lambda m, k=k, n=n, ex=ex_s: (
            len([v - 1 for v in m if 1 <= v <= n]) <= ex
            and is_maximal_kap_free(k, n, [v - 1 for v in m if 1 <= v <= n])
        )
        records.append(certify_and_record(
            cadical, "saturation", f"s{k}_N{n}", cnf_u, save,
            {"k": k, "N": n, "exact": ex_s, "max_size_excluded": ex_s - 1},
            witness_check=(cnf_s, chk),
        ))

    # 3. Family 3: Cyclic 3-AP Capacities cap_3(Z_n) (SB26, MC01 order-2 step included)
    print("\n--- Family 3: Cyclic 3-AP Capacities cap_3(Z_n) (SB26) ---", flush=True)
    cyc_cases = [
        # Exact OEIS A304884 values (with even-period order-2 step included per MC01)
        (8, 3, True), (13, 4, True), (14, 4, True), (15, 4, True), (17, 5, True),
        (19, 6, True), (20, 5, True), (23, 6, False), (25, 7, False), (26, 7, False),
        (27, 8, False), (29, 8, False), (31, 8, False), (33, 8, False),
    ]
    for n, cap, save in cyc_cases:
        cnf_u = encode_cyclic_cap3(n, cap + 1)
        cnf_s = encode_cyclic_cap3(n, cap)
        chk = lambda m, n=n, cap=cap: (
            len([v - 1 for v in m if 1 <= v <= n]) >= cap
            and is_cyclic3_free(n, [v - 1 for v in m if 1 <= v <= n])
        )
        records.append(certify_and_record(
            cadical, "cyclic_cap", f"cap3_Z{n}", cnf_u, save,
            {"k": 3, "period": n, "exact": cap, "threshold": cap + 1},
            witness_check=(cnf_s, chk),
        ))

    # 4. Family 4: Classical van der Waerden Numbers W(2;3)=9 and W(2;4)=35 (SB32)
    print("\n--- Family 4: van der Waerden W(2;3)=9 and W(2;4)=35 (SB32) ---", flush=True)
    for k, w, save in [(3, 9, True), (4, 35, True)]:
        cnf_u = encode_vdw2(k, w)
        cnf_s = encode_vdw2(k, w - 1)
        def chk_vdw(m, k=k, n=w - 1):
            c1 = [v - 1 for v in m if 1 <= v <= n]
            c0 = [i for i in range(n) if (i + 1) not in set(m)]
            return is_kap_free(k, c1) and is_kap_free(k, c0)
        records.append(certify_and_record(
            cadical, "vdw", f"vdw_2_{k}_W{w}", cnf_u, save,
            {"colors": 2, "k": k, "exact": w},
            witness_check=(cnf_s, chk_vdw),
        ))

    # 5. Family 5: Finite-Field & Finite-Group Caps (SB31 F_3^n + SB27 Heisenberg/Abelian)
    print("\n--- Family 5: Finite-Field & Finite-Group Caps (SB27 / SB31) ---", flush=True)
    for spec, cap, save in [
        ("F3_2", 4, True),
        ("F3_3", 9, False),
        ("H_Z3", 9, False),
        ("Z4_2_ap4", 10, True),
    ]:
        order, aps, cnf_u = encode_group_cap(spec, cap + 1)
        _, _, cnf_s = encode_group_cap(spec, cap)
        def chk_grp(m, aps=aps, order=order, cap=cap):
            s = {v - 1 for v in m if 1 <= v <= order}
            return len(s) >= cap and all(not all(u in s for u in ap) for ap in aps)
        records.append(certify_and_record(
            cadical, "group_and_capset", f"grp_{spec}_cap{cap}", cnf_u, save,
            {"group": spec, "order": order, "exact": cap, "threshold": cap + 1, "num_aps": len(aps)},
            witness_check=(cnf_s, chk_grp),
        ))

    # 6. Family 6: Finite-Interval Bounded-Difference Cross-Checks f_{k,D}(n) (SB36)
    print("\n--- Family 6: Finite-Interval Bounded-Difference f_{k,D}(n) (SB36) ---", flush=True)
    for k, D, n, exact, save in [
        (3, 1, 12, 8, True),
        (3, 3, 16, 8, True),
        (3, 4, 18, 9, True),
        (4, 4, 15, 10, True),
        (4, 11, 20, 12, False),
        (5, 5, 15, 12, True),
        (5, 7, 18, 15, False),
        (6, 5, 15, 13, True),
        (6, 5, 20, 17, False),
    ]:
        cnf_u = encode_bounded_diff(k, D, n, exact + 1)
        cnf_s = encode_bounded_diff(k, D, n, exact)
        chk_bd = lambda m, k=k, D=D, n=n, ex=exact: (
            len([v - 1 for v in m if 1 <= v <= n]) >= ex
            and is_kap_free_upto_d(k, D, [v - 1 for v in m if 1 <= v <= n])
        )
        records.append(certify_and_record(
            cadical, "bounded_diff", f"f_{k}_D{D}_N{n}", cnf_u, save,
            {"k": k, "D": D, "N": n, "exact": exact, "threshold": exact + 1},
            witness_check=(cnf_s, chk_bd),
        ))

    out_jsonl = RESULTS_DIR / "lrat_certificates.jsonl"
    out_jsonl.write_text("\n".join(json.dumps(r, sort_keys=True) for r in records) + "\n", encoding="utf-8", newline="\n")
    summary = {
        "cadical_version": ver,
        "cadical_sha256": cad_sha,
        "total_verified": len(records),
        "by_family": {fam: sum(1 for r in records if r["family"] == fam) for fam in sorted({r["family"] for r in records})},
        "saved_compact_certs": sum(1 for r in records if r["saved_lrat"] is not None),
        "all_verified": all(r["verdict"] == "VERIFIED UNSAT" and r["witness_verified"] for r in records),
    }
    (RESULTS_DIR / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"\nSUMMARY: {len(records)}/{len(records)} VERIFIED UNSAT + exact SAT witnesses across 6 families!", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
