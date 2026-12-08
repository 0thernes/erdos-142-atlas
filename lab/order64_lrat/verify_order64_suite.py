#!/usr/bin/env python3
"""
Independent dual-verified SAT + LRAT certification suite for the final 3 of 11
abelian groups of order 64 (P1 Proposition 5.21):
  - Monolithic zero-symmetry-breaking base LRAT proofs:
      1. z2x16_no_7_7 : Z_2 x Z_16 has no 4-AP-free subset with |E|>=7 and |O|>=7
      2. z32_gt13     : alpha4(Z_32) <= 13
      3. z4x8_gt16    : alpha4(Z_4 x Z_8) <= 16
  - Exhaustive Cube-and-Conquer LRAT refutations across all 342 canonical even-coset
    orbits (whose orbit exhaustiveness is kernel-checked in Order64AbelianComplete.lean):
      4. Z_64       (|S| >= 25): all  78 orbits of E <= Z_32  -> VERIFIED_UNSAT
      5. Z_8 x Z_8  (|S| >= 29): all  88 orbits of E <= Z_4xZ_8 -> VERIFIED_UNSAT
      6. Z_4 x Z_16 (|S| >= 27): all 176 orbits of E <= Z_4xZ_8 -> VERIFIED_UNSAT
  - Positive witness verification (alpha4 >= 24, 28, 26) synced directly with Lean.
  - 3 live negative tamper controls on the standalone Rust LRAT verifier (lrat_verify.rs).

Every single one of the 345 UNSAT proofs is solved by CaDiCaL 2.1.2 (`--lrat --no-binary`)
and independently checked by `lrat_verify.exe` (strict RUP + complete RAT).
"""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
LEAN_DIR = REPO / "lean"
CADICAL = Path(
    str(Path.home() / '.elan' / 'toolchains' / 'leanprover--lean4---v4.35.0' / 'bin' / 'cadical.exe')
)
RUSTC = Path(Path.home() / '.cargo' / 'bin' / 'rustc.exe')
LRAT_VERIFIER_SRC = HERE / "lrat_verify.rs"
LRAT_VERIFIER_BIN: Path = HERE / "lrat_verify.exe"  # overridden to temp dir in main()


class CNFBuilder:
    def __init__(self, base_vars: int):
        self.nvars = base_vars
        self.clauses: list[list[int]] = []

    def new_var(self) -> int:
        self.nvars += 1
        return self.nvars

    def add(self, lits: list[int]) -> None:
        self.clauses.append(lits)

    def at_most(self, lits: list[int], k: int) -> None:
        """Sinz (2005) sequential counter: sum(lits) <= k."""
        n = len(lits)
        if k >= n:
            return
        if k < 0:
            self.add([])
            return
        if k == 0:
            for l in lits:
                self.add([-l])
            return
        s = [[self.new_var() for _ in range(k)] for _ in range(n - 1)]
        self.add([-lits[0], s[0][0]])
        for j in range(1, k):
            self.add([-s[0][j]])
        for i in range(1, n - 1):
            self.add([-lits[i], s[i][0]])
            self.add([-s[i - 1][0], s[i][0]])
            for j in range(1, k):
                self.add([-lits[i], -s[i - 1][j - 1], s[i][j]])
                self.add([-s[i - 1][j], s[i][j]])
            self.add([-lits[i], -s[i - 1][k - 1]])
        self.add([-lits[n - 1], -s[n - 2][k - 1]])

    def at_least(self, lits: list[int], k: int) -> None:
        """sum(lits) >= k <=> sum(-lits) <= len(lits) - k."""
        if k <= 0:
            return
        if k == 1:
            self.add(list(lits))
            return
        self.at_most([-l for l in lits], len(lits) - k)

    def write(self, path: Path, comments: list[str]) -> None:
        with path.open("w", encoding="utf-8", newline="\n") as f:
            for c in comments:
                f.write(f"c {c}\n")
            f.write(f"p cnf {self.nvars} {len(self.clauses)}\n")
            for cl in self.clauses:
                f.write(" ".join(str(x) for x in cl) + " 0\n")


def compute_group_4aps(n1: int, n2: int) -> list[tuple[int, int, int, int]]:
    """All deduplicated 4-distinct-term arithmetic progressions in Z_{n1} x Z_{n2}."""
    seen: set[tuple[int, int, int, int]] = set()
    aps: list[tuple[int, int, int, int]] = []
    for a in range(n1):
        for b in range(n2):
            for da in range(n1):
                for db in range(n2):
                    pts = [
                        ((a + t * da) % n1) * n2 + ((b + t * db) % n2)
                        for t in range(4)
                    ]
                    if len(set(pts)) == 4:
                        key = tuple(sorted(pts))
                        if key not in seen:
                            seen.add(key)
                            aps.append(key)
    return aps


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def ensure_lrat_verifier() -> None:
    if not LRAT_VERIFIER_BIN.exists():
        subprocess.run(
            [str(RUSTC), "-O", "-D", "warnings", str(LRAT_VERIFIER_SRC), "-o", str(LRAT_VERIFIER_BIN)],
            check=True,
        )


def solve_and_verify_cnf(
    work_dir: Path,
    name: str,
    cnf: CNFBuilder,
    comments: list[str],
) -> dict:
    cnf_path = work_dir / f"{name}.cnf"
    lrat_path = work_dir / f"{name}.lrat"
    cnf.write(cnf_path, comments)

    t0 = time.perf_counter()
    proc = subprocess.run(
        [str(CADICAL), "--lrat", "--no-binary", "-q", str(cnf_path), str(lrat_path)],
        capture_output=True,
        text=True,
    )
    solve_sec = time.perf_counter() - t0
    if proc.returncode != 20:
        raise RuntimeError(
            f"{name}: expected UNSAT (exit 20), got exit {proc.returncode}\n{proc.stdout}\n{proc.stderr}"
        )

    t1 = time.perf_counter()
    vproc = subprocess.run(
        [str(LRAT_VERIFIER_BIN), str(cnf_path), str(lrat_path)],
        capture_output=True,
        text=True,
    )
    verify_sec = time.perf_counter() - t1
    if vproc.returncode != 0 or "VERIFIED_UNSAT" not in vproc.stdout:
        raise RuntimeError(
            f"{name}: lrat_verify failed (rc={vproc.returncode}): {vproc.stdout} {vproc.stderr}"
        )

    kv: dict[str, int] = {}
    for tok in vproc.stdout.strip().split():
        if "=" in tok:
            k, v = tok.split("=", 1)
            kv[k] = int(v)

    return {
        "name": name,
        "status": "VERIFIED_UNSAT",
        "nvars": cnf.nvars,
        "nclauses": len(cnf.clauses),
        "solve_seconds": round(solve_sec, 4),
        "verify_seconds": round(verify_sec, 4),
        "lrat_bytes": lrat_path.stat().st_size,
        "lrat_adds": kv["lrat_adds"],
        "lrat_dels": kv["lrat_dels"],
        "rat_steps": kv["rat_steps"],
        "cnf_sha256": sha256_file(cnf_path),
        "lrat_sha256": sha256_file(lrat_path),
    }


def parse_orbits_from_lean(filename: str, def_name: str, expected_count: int) -> list[tuple[int, int]]:
    """Parse canonical (size, bitmask32) pairs (or plain Nat bitmasks) directly from Order64Data*.lean."""
    txt = (LEAN_DIR / filename).read_text(encoding="utf-8")
    m = re.search(rf"def {def_name}\b.*?\[(.*?)\]", txt, re.S)
    if not m:
        raise RuntimeError(f"Could not find {def_name} in {filename}")
    body = m.group(1)
    pair_matches = re.findall(r"\(\s*(\d+)\s*,\s*(0x[0-9a-fA-F]+|\d+)\s*\)", body)
    if pair_matches:
        pairs = [(int(a), int(b, 0)) for a, b in pair_matches]
    else:
        masks = [int(x, 0) for x in re.findall(r"0x[0-9a-fA-F]+|\d+", body)]
        pairs = [(bin(mask).count("1"), mask) for mask in masks]
    if len(pairs) != expected_count:
        raise RuntimeError(f"{def_name}: expected {expected_count} orbits, parsed {len(pairs)}")
    for sz, mask in pairs:
        if bin(mask).count("1") != sz:
            raise RuntimeError(f"{def_name}: popcount mismatch for ({sz}, {hex(mask)})")
    return pairs


def verify_order64_cubes(
    work_dir: Path,
    group_name: str,
    n1: int,
    n2: int,
    orbits: list[tuple[int, int]],
    enc_even,
    enc_odd,
    target_total: int,
    odd_subcoset_cap: int | None = None,
) -> dict:
    """
    For every canonical even-coset orbit (sz, mask), build the exact 32-variable
    odd-coset CNF (all 4-APs of G conditioned on E=mask, plus |O| >= target_total - sz,
    plus optional subcoset caps on O), solve with CaDiCaL 2.1.2 --lrat, and check with lrat_verify.exe.
    """
    aps = compute_group_4aps(n1, n2)
    even_pos = {enc_even(i): i for i in range(32)}
    odd_pos = {enc_odd(i): i for i in range(32)}
    assert len(even_pos) == 32 and len(odd_pos) == 32 and even_pos.keys().isdisjoint(odd_pos.keys())

    # Pre-classify every 4-AP into (even_bit_indices, odd_bit_indices)
    ap_split: list[tuple[list[int], list[int]]] = []
    for ap in aps:
        es = [even_pos[x] for x in ap if x in even_pos]
        os_ = [odd_pos[x] for x in ap if x in odd_pos]
        ap_split.append((es, os_))

    def run_one(idx_orb: tuple[int, tuple[int, int]]) -> dict:
        idx, (sz, mask) = idx_orb
        # First confirm the even orbit itself is 4-AP-free!
        cnf = CNFBuilder(32)
        seen_cl: set[tuple[int, ...]] = set()
        for es, os_ in ap_split:
            if all((mask >> e) & 1 for e in es):
                if not os_:
                    raise RuntimeError(f"{group_name} orbit {idx}: even mask contains 4-AP!")
                cl = tuple(sorted(-(o + 1) for o in os_))
                if cl not in seen_cl:
                    seen_cl.add(cl)
                    cnf.add(list(cl))
        need_odd = target_total - sz
        cnf.at_least(list(range(1, 33)), need_odd)
        if odd_subcoset_cap is not None:
            # In Z_4 x Z_16, O splits into two Z_2 x Z_8 subcosets (indices with (i/8)%2 == 0 vs 1)
            sub0 = [i + 1 for i in range(32) if (i // 8) % 2 == 0]
            sub1 = [i + 1 for i in range(32) if (i // 8) % 2 == 1]
            cnf.at_most(sub0, odd_subcoset_cap)
            cnf.at_most(sub1, odd_subcoset_cap)
        return solve_and_verify_cnf(
            work_dir,
            f"{group_name}_orb{idx:03d}",
            cnf,
            [f"{group_name} orbit {idx}: |E|={sz} mask={hex(mask)} need |O|>={need_odd}"],
        )

    t0 = time.perf_counter()
    with ThreadPoolExecutor(max_workers=8) as ex:
        cube_results = list(ex.map(run_one, enumerate(orbits)))
    elapsed = time.perf_counter() - t0

    chain_h = hashlib.sha256()
    for r in cube_results:
        chain_h.update(f"{r['name']}:{r['cnf_sha256']}:{r['lrat_sha256']}\n".encode("utf-8"))

    return {
        "group": group_name,
        "target_gt": target_total - 1,
        "orbits_refuted": len(cube_results),
        "all_verified_unsat": all(r["status"] == "VERIFIED_UNSAT" for r in cube_results),
        "wall_seconds": round(elapsed, 3),
        "total_lrat_adds": sum(r["lrat_adds"] for r in cube_results),
        "total_lrat_dels": sum(r["lrat_dels"] for r in cube_results),
        "total_rat_steps": sum(r["rat_steps"] for r in cube_results),
        "total_lrat_bytes": sum(r["lrat_bytes"] for r in cube_results),
        "max_cube_solve_seconds": round(max(r["solve_seconds"] for r in cube_results), 4),
        "chained_sha256": chain_h.hexdigest(),
    }


def check_witness(name: str, n1: int, n2: int, elements: list[int], expected_size: int) -> dict:
    assert len(elements) == len(set(elements)) == expected_size, f"{name}: bad witness size {len(elements)}"
    S = set(elements)
    for ap in compute_group_4aps(n1, n2):
        if all(p in S for p in ap):
            raise AssertionError(f"{name}: witness contains 4-AP {ap}")
    return {
        "group": name,
        "size": expected_size,
        "elements": sorted(elements),
        "ap4_free_verified": True,
    }


def extract_lean_witnesses() -> list[dict]:
    """Read the exact 64-bit witness masks from Order64Abelian.lean and verify independently."""
    src = (LEAN_DIR / "Order64Abelian.lean").read_text(encoding="utf-8")
    specs = [
        ("Z_64", 1, 64, 24, "lower_Z64_24"),
        ("Z_8 x Z_8", 8, 8, 28, "lower_Z8xZ8_28"),
        ("Z_4 x Z_16", 4, 16, 26, "lower_Z4xZ16_26"),
    ]
    out = []
    for gname, n1, n2, sz, thm in specs:
        m = re.search(rf"theorem {thm}\b.*?lowerBound_of_mask\s+\S+\s+(0x[0-9a-fA-F]+)", src, re.S)
        if not m:
            raise RuntimeError(f"Could not find witness mask in {thm}")
        mask = int(m.group(1), 16)
        elems = [i for i in range(64) if (mask >> i) & 1]
        res = check_witness(gname, n1, n2, elems, sz)
        res["mask_hex"] = m.group(1)
        out.append(res)
    return out


def run_negative_tamper_controls(cnf_path: Path, lrat_path: Path) -> list[dict]:
    lines = lrat_path.read_text(encoding="utf-8").splitlines()
    results = []
    with tempfile.TemporaryDirectory() as td:
        tdir = Path(td)

        # Control 1: Truncate the final empty-clause derivation line
        p1 = tdir / "tamper_truncated.lrat"
        p1.write_text("\n".join(lines[:-1]) + "\n", encoding="utf-8")
        r1 = subprocess.run([str(LRAT_VERIFIER_BIN), str(cnf_path), str(p1)], capture_output=True, text=True)
        assert r1.returncode != 0, "Tamper control 1 unexpectedly passed!"
        results.append({
            "control": "truncated_empty_clause",
            "rejected": True,
            "exit_code": r1.returncode,
            "diagnostic": r1.stderr.strip(),
        })

        # Control 2: Drop the first RUP hint from the first addition line
        p2 = tdir / "tamper_missing_hint.lrat"
        mod2 = list(lines)
        for i, ln in enumerate(mod2):
            toks = ln.split()
            if len(toks) >= 5 and toks[1] != "d":
                z = toks.index("0", 1)
                if z + 2 < len(toks) and toks[z + 1] != "0":
                    del toks[z + 1]
                    mod2[i] = " ".join(toks)
                    break
        p2.write_text("\n".join(mod2) + "\n", encoding="utf-8")
        r2 = subprocess.run([str(LRAT_VERIFIER_BIN), str(cnf_path), str(p2)], capture_output=True, text=True)
        assert r2.returncode != 0, "Tamper control 2 unexpectedly passed!"
        results.append({
            "control": "dropped_rup_hint",
            "rejected": True,
            "exit_code": r2.returncode,
            "diagnostic": r2.stderr.strip(),
        })

        # Control 3: Corrupt a clause ID reference to a nonexistent clause
        p3 = tdir / "tamper_bad_cid.lrat"
        mod3 = list(lines)
        for i, ln in enumerate(mod3):
            toks = ln.split()
            if len(toks) >= 5 and toks[1] != "d":
                z = toks.index("0", 1)
                if z + 2 < len(toks) and toks[z + 1] != "0":
                    toks[z + 1] = "999999999"
                    mod3[i] = " ".join(toks)
                    break
        p3.write_text("\n".join(mod3) + "\n", encoding="utf-8")
        r3 = subprocess.run([str(LRAT_VERIFIER_BIN), str(cnf_path), str(p3)], capture_output=True, text=True)
        assert r3.returncode != 0, "Tamper control 3 unexpectedly passed!"
        results.append({
            "control": "nonexistent_clause_id",
            "rejected": True,
            "exit_code": r3.returncode,
            "diagnostic": r3.stderr.strip(),
        })
    return results


def main() -> None:
    global LRAT_VERIFIER_BIN
    t_start = time.perf_counter()

    with tempfile.TemporaryDirectory() as td:
        wdir = Path(td)
        LRAT_VERIFIER_BIN = wdir / "lrat_verify.exe"
        ensure_lrat_verifier()

        # 1. Monolithic zero-symmetry-breaking base LRAT proofs
        c_216 = CNFBuilder(32)
        for ap in compute_group_4aps(2, 16):
            c_216.add([-(p + 1) for p in ap])
        c_216.at_least([1 + a * 16 + b for a in range(2) for b in range(0, 16, 2)], 7)
        c_216.at_least([1 + a * 16 + b for a in range(2) for b in range(1, 16, 2)], 7)
        b1 = solve_and_verify_cnf(wdir, "z2x16_no_7_7", c_216, ["Z_2 x Z_16 parity obstruction (zero symmetry breaking)"])
        print(f"[BASE 1/3] {b1['name']}: VERIFIED_UNSAT solve={b1['solve_seconds']}s verify={b1['verify_seconds']}s adds={b1['lrat_adds']}", flush=True)

        c_32 = CNFBuilder(32)
        for ap in compute_group_4aps(1, 32):
            c_32.add([-(p + 1) for p in ap])
        c_32.at_least(list(range(1, 33)), 14)
        b2 = solve_and_verify_cnf(wdir, "z32_gt13", c_32, ["Z_32 upper bound > 13 (zero symmetry breaking)"])
        print(f"[BASE 2/3] {b2['name']}: VERIFIED_UNSAT solve={b2['solve_seconds']}s verify={b2['verify_seconds']}s adds={b2['lrat_adds']}", flush=True)

        c_48 = CNFBuilder(32)
        for ap in compute_group_4aps(4, 8):
            c_48.add([-(p + 1) for p in ap])
        c_48.at_least(list(range(1, 33)), 17)
        b3 = solve_and_verify_cnf(wdir, "z4x8_gt16", c_48, ["Z_4 x Z_8 upper bound > 16 (zero symmetry breaking)"])
        print(f"[BASE 3/3] {b3['name']}: VERIFIED_UNSAT solve={b3['solve_seconds']}s verify={b3['verify_seconds']}s adds={b3['lrat_adds']}", flush=True)

        # 2. Exhaustive 342-orbit Cube-and-Conquer LRAT refutations for Z_64, Z_8xZ_8, Z_4xZ_16
        orbs_z64 = parse_orbits_from_lean("Order64DataZ64.lean", "orbitsZ32", 78)
        orbs_z88 = parse_orbits_from_lean("Order64DataZ8xZ8.lean", "orbitsZ8xZ8", 88)
        orbs_z416 = parse_orbits_from_lean("Order64DataZ8xZ8.lean", "orbitsZ4xZ8_64", 176)

        g1 = verify_order64_cubes(
            wdir, "Z_64", 1, 64, orbs_z64,
            enc_even=lambda i: 2 * i,
            enc_odd=lambda i: 2 * i + 1,
            target_total=25,
        )
        print(f"[GROUP 1/3] Z_64 <= 24: {g1['orbits_refuted']}/78 orbits VERIFIED_UNSAT in {g1['wall_seconds']}s (adds={g1['total_lrat_adds']})", flush=True)

        g2 = verify_order64_cubes(
            wdir, "Z_8xZ_8", 8, 8, orbs_z88,
            enc_even=lambda i: (2 * (i // 8)) * 8 + (i % 8),
            enc_odd=lambda i: (2 * (i // 8) + 1) * 8 + (i % 8),
            target_total=29,
        )
        print(f"[GROUP 2/3] Z_8 x Z_8 <= 28: {g2['orbits_refuted']}/88 orbits VERIFIED_UNSAT in {g2['wall_seconds']}s (adds={g2['total_lrat_adds']})", flush=True)

        g3 = verify_order64_cubes(
            wdir, "Z_4xZ_16", 4, 16, orbs_z416,
            enc_even=lambda i: (i // 8) * 16 + 2 * (i % 8),
            enc_odd=lambda i: (i // 8) * 16 + 2 * (i % 8) + 1,
            target_total=27,
            odd_subcoset_cap=6,
        )
        print(f"[GROUP 3/3] Z_4 x Z_16 <= 26: {g3['orbits_refuted']}/176 orbits VERIFIED_UNSAT in {g3['wall_seconds']}s (adds={g3['total_lrat_adds']})", flush=True)

        # 3. Live negative tamper controls on lrat_verify.exe
        tamper = run_negative_tamper_controls(wdir / "z2x16_no_7_7.cnf", wdir / "z2x16_no_7_7.lrat")
        for tc in tamper:
            print(f"[TAMPER] {tc['control']}: REJECTED (rc={tc['exit_code']}) -> {tc['diagnostic']}", flush=True)

    # 4. Positive witnesses from Order64Abelian.lean
    witnesses = extract_lean_witnesses()
    for w in witnesses:
        print(f"[WITNESS] {w['group']} >= {w['size']}: AP4-free verified", flush=True)

    total_proofs = 3 + g1["orbits_refuted"] + g2["orbits_refuted"] + g3["orbits_refuted"]
    summary = {
        "suite": "order64_abelian_lrat_v2",
        "cadical_version": "2.1.2",
        "verifier": "lab/order64_lrat/lrat_verify.rs (strict RUP + complete RAT)",
        "total_lrat_proofs_verified": total_proofs,
        "total_seconds": round(time.perf_counter() - t_start, 3),
        "base_monolithic_instances": [b1, b2, b3],
        "order64_orbit_cube_suites": [g1, g2, g3],
        "witnesses": witnesses,
        "negative_tamper_controls": tamper,
        "all_verified": True,
    }
    out_json = HERE / "results.json"
    out_json.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"\nSUCCESS: {total_proofs}/345 CaDiCaL 2.1.2 LRAT proofs + 3 witnesses + 3 tamper controls verified in {summary['total_seconds']}s!", flush=True)


if __name__ == "__main__":
    main()
