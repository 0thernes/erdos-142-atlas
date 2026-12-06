#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Generate verified pure-RUP LRAT certificates and Lean 4.35.0 kernel data module
`lean/Z4Pow4Exact128_Certs.lean` for Link 1:
  1. `z4_4_half12_sym2`: Proves at most 11 of the 15 nonzero fibers of (Z/4Z)^4 can
     simultaneously hold size >= 6 when |F_0| >= 9 (proving |S| <= 16 + 11*8 + 4*5 = 124 < 128,
     hence exact alpha_4((Z/4Z)^4) = 128 AND uniform all-8 fiber rigidity!).
  2. `z4_5_allhalf_sym2`: Proves (Z/4Z)^5 admits ZERO all-half-cube (|S| = 512) 4-AP-free sets,
     pruning unused AMO clauses cleanly so Lean's kernel checks only the exact UNSAT core!

Saves DIMACS `.cnf` + verified `.lrat` certificates into `lab/v021_universal_barriers/certs/`
for independent Rust & Zig cross-verification.
"""
from __future__ import annotations

import hashlib
import json
import sys
import time
from pathlib import Path
from pysat.solvers import Cadical195

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "lab" / "sat"))
import lrat as lrat_mod  # noqa: E402

CERT_DIR = Path(__file__).resolve().parent / "certs"
LEAN_DIR = REPO_ROOT / "lean"


def pdot(a: int, b: int) -> int:
    return (a & b).bit_count() & 1


def sinz_at_most_lits(lits: list[int], k: int, aux_base: int) -> tuple[list[list[int]], int]:
    """Exact 1-indexed DIMACS match to LeanLRAT.sinzAtMostLits (0-indexed vars + 1)."""
    n = len(lits)
    if n == 0 or k >= n:
        return [], aux_base
    if k == 0:
        return [[-l] for l in lits], aux_base
    clauses: list[list[int]] = []

    def s(i: int, j: int) -> int:
        return aux_base + i * k + j + 1

    clauses.append([-lits[0], s(0, 0)])
    for j in range(1, k):
        clauses.append([-s(0, j)])
    for i in range(1, n - 1):
        clauses.append([-lits[i], s(i, 0)])
        clauses.append([-s(i - 1, 0), s(i, 0)])
        for j in range(1, k):
            clauses.append([-lits[i], -s(i - 1, j - 1), s(i, j)])
            clauses.append([-s(i - 1, j), s(i, j)])
        clauses.append([-lits[i], -s(i - 1, k - 1)])
    clauses.append([-lits[n - 1], -s(n - 2, k - 1)])
    return clauses, aux_base + (n - 1) * k


def sinz_at_least_vars(vars0: list[int], m: int, aux_base: int) -> tuple[list[list[int]], int]:
    n = len(vars0)
    if m <= 0:
        return [], aux_base
    if m > n:
        return [[]], aux_base
    return sinz_at_most_lits([-(v + 1) for v in vars0], n - m, aux_base)


def build_z4_4_half12_cnf() -> tuple[int, list[list[int]]]:
    """Exact CNF matching Lean's `z4Pow4Half12CNF` (0-indexed vars + 1).
    Vars:
      0..14: s(v-1) for v in 1..15
      15..134: x(v, idx) = 15 + 8*(v-1) + idx  (for idx in 0..7 indexing valid_lams[v] in sorted order)
      135..176: Sinz at-least-12 auxiliary variables (14 * 3 = 42 vars) -> total 177 vars.
    """
    V = 16
    valid_lams = {v: [c for c in range(1, V) if pdot(c, v) == 1] for v in range(1, V)}

    def sv(v: int) -> int:
        return v

    def xv(v: int, idx: int) -> int:
        return 15 + 8 * (v - 1) + idx + 1

    clauses: list[list[int]] = []
    # 1) ALO + AMO per v in 1..15
    for v in range(1, V):
        clauses.append([-sv(v)] + [xv(v, idx) for idx in range(8)])
        for i in range(8):
            for j in range(i + 1, 8):
                clauses.append([-xv(v, i), -xv(v, j)])
    # 2) GL(4, F_2) symmetry breaking: s(1) = true, lam(1) = 1 (idx 0), s(2) = true
    assert valid_lams[1][0] == 1
    clauses.append([sv(1)])
    clauses.append([xv(1, 0)])
    clauses.append([sv(2)])
    # 3) Pairwise edge constraints for 1 <= u < v <= 15
    for u in range(1, V):
        for v in range(u + 1, V):
            e = u ^ v
            cl = [-sv(u), -sv(v)]
            for idx, c in enumerate(valid_lams[u]):
                if pdot(c, e) == 1:
                    cl.append(xv(u, idx))
            for idx, c in enumerate(valid_lams[v]):
                if pdot(c, e) == 1:
                    cl.append(xv(v, idx))
            clauses.append(cl)
    # 4) Sinz at-least 12 on vars 0..14, aux_base = 135
    sinz_cl, total_vars = sinz_at_least_vars(list(range(15)), 12, 135)
    clauses.extend(sinz_cl)
    return total_vars, clauses


def build_z4_5_allhalf_cnf() -> tuple[int, list[list[int]]]:
    """Exact CNF for all 32 fibers of (Z/4Z)^5 picking a functional lam_u in 1..31,
    with GL(5, F_2) pullback symmetry breaking lam(0) = 1 and lam(2) in {2, 3}.
    0-indexed vars: u * 31 + (c - 1) -> DIMACS u*31 + c (1..992).
    """
    V = 32
    C = 31

    def xv(u: int, c: int) -> int:
        return u * C + c

    clauses: list[list[int]] = []
    for u in range(V):
        clauses.append([xv(u, c) for c in range(1, C + 1)])
        for c1 in range(1, C + 1):
            for c2 in range(c1 + 1, C + 1):
                clauses.append([-xv(u, c1), -xv(u, c2)])
    clauses.append([xv(0, 1)])
    clauses.append([xv(2, 2), xv(2, 3)])
    for u in range(V):
        for v in range(u + 1, V):
            e = u ^ v
            cl = []
            for c in range(1, C + 1):
                if pdot(c, e) == 1:
                    cl.append(xv(u, c))
                    cl.append(xv(v, c))
            clauses.append(cl)
    return V * C, clauses


def dimacs_lit_to_lean(lit: int) -> int:
    """Convert 1-indexed signed DIMACS literal to LeanLRAT 0-indexed Nat literal:
    +v -> 2*(v-1), -v -> 2*(v-1)+1."""
    if lit > 0:
        return 2 * (lit - 1)
    return 2 * (-lit - 1) + 1


def solve_trim_and_prune(label: str, n_vars: int, clauses: list[list[int]], prune_orig: bool = False):
    t0 = time.perf_counter()
    with Cadical195(bootstrap_with=clauses, with_proof=True) as s:
        sat = s.solve()
        if sat:
            raise RuntimeError(f"UNEXPECTED SAT for {label}!")
        proof_lines = s.get_proof()
    rup_text = "\n".join(proof_lines) + "\n"
    rup_steps = lrat_mod.parse_rup_steps(rup_text, n_vars)
    lrat_steps, _ = lrat_mod.rup_to_lrat(n_vars, clauses, rup_steps)

    orig_count = len(clauses)
    if prune_orig:
        # Find exact subset of 1-indexed original clause IDs actually referenced in hints!
        used_orig = sorted({
            h for st in lrat_steps if st[0] == "a" for h in st[3] if 1 <= h <= orig_count
        })
        old_to_new = {old_id: new_id for new_id, old_id in enumerate(used_orig, 1)}
        pruned_clauses = [clauses[old_id - 1] for old_id in used_orig]
        # Remap derived clause IDs starting right after len(pruned_clauses)
        next_cid = len(pruned_clauses) + 1
        remapped_steps = []
        for st in lrat_steps:
            if st[0] == "a":
                _, old_cid, lits, hints = st
                new_cid = next_cid
                next_cid += 1
                old_to_new[old_cid] = new_cid
                remapped_steps.append(("a", new_cid, lits, [old_to_new[h] for h in hints]))
            elif st[0] == "d":
                _, old_cid, del_ids = st
                kept_dels = [old_to_new[d] for d in del_ids if d in old_to_new]
                if kept_dels:
                    remapped_steps.append(("d", next_cid - 1, kept_dels))
        clauses_out = pruned_clauses
        steps_out = remapped_steps
        used_orig_0idx = [old_id - 1 for old_id in used_orig]
    else:
        clauses_out = clauses
        steps_out = lrat_steps
        used_orig_0idx = list(range(len(clauses)))

    # Independent verification of the exact emitted CNF + LRAT!
    cnf_text = f"p cnf {n_vars} {len(clauses_out)}\n" + "\n".join(
        " ".join(map(str, c)) + " 0" for c in clauses_out
    ) + "\n"
    lrat_text = lrat_mod.format_lrat(steps_out)
    ok, msg = lrat_mod.verify_lrat(cnf_text, lrat_text)
    if not ok:
        raise RuntimeError(f"Independent verify_lrat failed for {label}: {msg}")

    CERT_DIR.mkdir(parents=True, exist_ok=True)
    cnf_path = CERT_DIR / f"{label}.cnf"
    lrat_path = CERT_DIR / f"{label}.lrat"
    cnf_path.write_text(cnf_text, encoding="utf-8", newline="\n")
    lrat_path.write_text(lrat_text, encoding="utf-8", newline="\n")

    n_add = sum(1 for st in steps_out if st[0] == "a")
    n_hints = sum(len(st[3]) for st in steps_out if st[0] == "a")
    dt = time.perf_counter() - t0
    print(f"[{label}] vars={n_vars}, orig={orig_count} -> kept={len(clauses_out)}, "
          f"add={n_add}, hints={n_hints}, verify={ok} ({dt:.2f}s)")
    return {
        "label": label,
        "n_vars": n_vars,
        "orig_clauses": orig_count,
        "kept_clauses": len(clauses_out),
        "clauses": clauses_out,
        "used_orig_0idx": used_orig_0idx,
        "steps": steps_out,
        "add_steps": n_add,
        "total_hints": n_hints,
        "cnf_sha256": hashlib.sha256(cnf_text.encode("utf-8")).hexdigest(),
        "lrat_sha256": hashlib.sha256(lrat_text.encode("utf-8")).hexdigest(),
    }


def format_lean_chunks(prefix: str, ty: str, items: list[str], chunk_size: int = 80) -> str:
    """Emit stack-safe chunked Lean list definitions (`_c0, _c1, ...`) + `.flatten`."""
    blocks = []
    names = []
    for idx in range(0, len(items), chunk_size):
        cid = idx // chunk_size
        cname = f"{prefix}_c{cid}"
        names.append(cname)
        chunk = items[idx : idx + chunk_size]
        body = ",\n".join(f"  {x}" for x in chunk)
        blocks.append(f"private def {cname} : List {ty} := [\n{body}\n]")
    names_str = ", ".join(names)
    blocks.append(f"def {prefix} : List {ty} := [{names_str}].flatten")
    return "\n\n".join(blocks)


def step_items(steps: list) -> list[str]:
    out = []
    for st in steps:
        if st[0] == "a":
            _, cid, lits, hints = st
            l_str = ", ".join(str(dimacs_lit_to_lean(x)) for x in lits)
            h_str = ", ".join(str(h) for h in hints)
            out.append(f".add {cid} [{l_str}] [{h_str}]")
        elif st[0] == "d":
            _, _, del_ids = st
            d_str = ", ".join(str(d) for d in del_ids)
            out.append(f".del [{d_str}]")
    return out


def main() -> None:
    nv4, cl4 = build_z4_4_half12_cnf()
    res4 = solve_trim_and_prune("z4_4_half12_sym2", nv4, cl4, prune_orig=False)

    nv5, cl5 = build_z4_5_allhalf_cnf()
    res5 = solve_trim_and_prune("z4_5_allhalf_sym2_core", nv5, cl5, prune_orig=True)

    V5, C5 = 32, 31
    orig5_tags: list[str] = []
    for u in range(V5):
        orig5_tags.append(f".alo {u}")
        for c1 in range(1, C5 + 1):
            for c2 in range(c1 + 1, C5 + 1):
                orig5_tags.append(f".amo {u} {c1} {c2}")
    orig5_tags.append(".sym0")
    orig5_tags.append(".sym2")
    for u in range(V5):
        for v in range(u + 1, V5):
            orig5_tags.append(f".edge {u} {v}")
    assert len(orig5_tags) == len(cl5)
    core5_tags = [orig5_tags[i] for i in res5["used_orig_0idx"]]

    # 1) Emit lean/Z4Pow4Exact128_Certs.lean (chunked for stack-safe Lean elaboration)
    lean4_code = f"""-- SPDX-License-Identifier: Apache-2.0
import LeanLRAT

/-!
# Verified Pure-RUP LRAT Certificate for `α_4((ℤ/4ℤ)^4) = 128`

Auto-generated by `lab/v021_universal_barriers/gen_z4_lean_certs.py` from independent CaDiCaL 1.9.5
proof compiled via `lab/sat/lrat.py` and verified directly inside Lean 4.35.0 via `LeanLRAT.checkLRAT`
(`decide`, zero `sorry`, zero `native_decide`, zero Mathlib, strictly `[propext, Quot.sound]`).

`z4Pow4Half12_lrat_ok`: `{res4['n_vars']}` variables, `{res4['kept_clauses']}` clauses,
`{res4['add_steps']}` trimmed LRAT addition steps (`{res4['total_hints']}` hints) refuting
`≥ 12` nonzero half-cube fibers in `𝔽_2^4 \\ {{0}}` against a fiber of size `≥ 9`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 4096
set_option maxRecDepth 200000
set_option maxHeartbeats 120000000

namespace Z4Pow4Exact128Certs

open LeanLRAT

/-- Exact mod-2 dot product on `n` bits (matches `Z4RankObstruction.parityDot`). -/
def pdot (n a b : Nat) : Bool :=
  match n with
  | 0 => false
  | k + 1 => xor (pdot k a b) (a.testBit k && b.testBit k)

/-- Sorted list of the `8` dual functionals `c ∈ 1..15` with `⟨c, v⟩ = 1` in `𝔽_2^4`. -/
def validLams4 (v : Nat) : List Nat :=
  (List.range 15).map (· + 1) |>.filter (fun c => pdot 4 c v)

/-- 0-indexed selector variable `s(v)` for `v ∈ 1..15`. -/
def sVar4 (v : Nat) : Nat := v - 1

/-- 0-indexed functional variable `x(v, idx)` for `v ∈ 1..15`, `idx ∈ 0..7`. -/
def xVar4 (v idx : Nat) : Nat := 15 + 8 * (v - 1) + idx

/-- Exact CNF for `≥ 12` nonzero half-cube fibers in `𝔽_2^4 \\ {{0}}` with `GL(4, 𝔽_2)`
    normalization `s(1) = true`, `λ(1) = 1`, `s(2) = true`. -/
def z4Pow4Half12CNF : List Clause :=
  let aloAmo : List Clause :=
    ((List.range 15).map (· + 1)).flatMap fun v =>
      let alo : Clause := negLit (sVar4 v) :: (List.range 8).map (fun idx => posLit (xVar4 v idx))
      let amo : List Clause :=
        (List.range 8).flatMap fun i =>
          ((List.range 8).filter (fun j => i < j)).map fun j =>
            [negLit (xVar4 v i), negLit (xVar4 v j)]
      alo :: amo
  let symClauses : List Clause :=
    [[posLit (sVar4 1)], [posLit (xVar4 1 0)], [posLit (sVar4 2)]]
  let edgeClauses : List Clause :=
    ((List.range 15).map (· + 1)).flatMap fun u =>
      (((List.range 15).map (· + 1)).filter (fun v => u < v)).map fun v =>
        let e := u ^^^ v
        let lu := ((List.range 8).zip (validLams4 u)).filterMap fun (idx, c) =>
          if pdot 4 c e then some (posLit (xVar4 u idx)) else none
        let lv := ((List.range 8).zip (validLams4 v)).filterMap fun (idx, c) =>
          if pdot 4 c e then some (posLit (xVar4 v idx)) else none
        negLit (sVar4 u) :: negLit (sVar4 v) :: (lu ++ lv)
  let cardClauses : List Clause :=
    sinzAtLeastVars (List.range 15) 12 135
  aloAmo ++ symClauses ++ edgeClauses ++ cardClauses

{format_lean_chunks("z4Pow4Half12Steps", "LRATStep", step_items(res4["steps"]), chunk_size=80)}

/-- Kernel-checked UNSAT certification of `z4Pow4Half12CNF` via `LeanLRAT.checkLRAT` (`decide`). -/
theorem z4Pow4Half12_lrat_ok :
    checkLRAT {res4['n_vars']} z4Pow4Half12CNF z4Pow4Half12Steps = true := by
  decide

end Z4Pow4Exact128Certs
"""
    out_lean4 = LEAN_DIR / "Z4Pow4Exact128_Certs.lean"
    out_lean4.write_text(lean4_code, encoding="utf-8", newline="\n")

    # 2) Emit lean/Z4Pow5AllHalf_Certs.lean (chunked for stack-safe Lean elaboration)
    lean5_code = f"""-- SPDX-License-Identifier: Apache-2.0
import LeanLRAT
import Z4Pow4Exact128_Certs

/-!
# Verified Pure-RUP LRAT Certificate for `(ℤ/4ℤ)^5` All-Half-Cube UNSAT

Auto-generated by `lab/v021_universal_barriers/gen_z4_lean_certs.py` from independent CaDiCaL 1.9.5
proof compiled via `lab/sat/lrat.py` and verified directly inside Lean 4.35.0 via `LeanLRAT.checkLRAT`
(`decide`, zero `sorry`, zero `native_decide`, zero Mathlib, strictly `[propext, Quot.sound]`).

`z4Pow5AllHalf_lrat_ok`: `{res5['n_vars']}` variables, `{res5['kept_clauses']}` core clauses
(pruned from `{res5['orig_clauses']}`), `{res5['add_steps']}` trimmed LRAT addition steps
(`{res5['total_hints']}` hints) refuting all-32 half-cube fibers (`|S| = 512`) in `(ℤ/4ℤ)^5`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option exponentiation.threshold 4096
set_option maxRecDepth 200000
set_option maxHeartbeats 120000000

namespace Z4Pow5AllHalfCerts

open LeanLRAT Z4Pow4Exact128Certs

/-- 0-indexed functional variable `x(u, c)` for `u ∈ 0..31`, `c ∈ 1..31` in `𝔽_2^5`. -/
def xVar5 (u c : Nat) : Nat := u * 31 + (c - 1)

/-- Typed tag for each core clause of the `(ℤ/4ℤ)^5` all-half-cube CNF. -/
inductive Z5ClauseTag where
  | alo (u : Nat)
  | amo (u c1 c2 : Nat)
  | sym0
  | sym2
  | edge (u v : Nat)
  deriving Repr, DecidableEq

/-- Structural well-formedness predicate for `Z5ClauseTag`. -/
def Z5ClauseTag.isValid : Z5ClauseTag → Bool
  | .alo u => decide (u < 32)
  | .amo u c1 c2 => decide (u < 32 ∧ 1 ≤ c1 ∧ c1 < c2 ∧ c2 ≤ 31)
  | .sym0 => true
  | .sym2 => true
  | .edge u v => decide (u < v ∧ v < 32)

/-- Decode a typed tag into its exact `LeanLRAT.Clause`. -/
def Z5ClauseTag.toClause : Z5ClauseTag → Clause
  | .alo u => ((List.range 31).map (· + 1)).map (fun c => posLit (xVar5 u c))
  | .amo u c1 c2 => [negLit (xVar5 u c1), negLit (xVar5 u c2)]
  | .sym0 => [posLit (xVar5 0 1)]
  | .sym2 => [posLit (xVar5 2 2), posLit (xVar5 2 3)]
  | .edge u v =>
      let e := u ^^^ v
      let lu := (((List.range 31).map (· + 1)).filter (fun c => pdot 5 c e)).map (fun c => posLit (xVar5 u c))
      let lv := (((List.range 31).map (· + 1)).filter (fun c => pdot 5 c e)).map (fun c => posLit (xVar5 v c))
      lu ++ lv

{format_lean_chunks("z4Pow5CoreTags", "Z5ClauseTag", core5_tags, chunk_size=120)}

def z4Pow5CoreCNF : List Clause := z4Pow5CoreTags.map Z5ClauseTag.toClause

theorem z4Pow5CoreTags_valid : z4Pow5CoreTags.all Z5ClauseTag.isValid = true := by
  decide

{format_lean_chunks("z4Pow5AllHalfSteps", "LRATStep", step_items(res5["steps"]), chunk_size=80)}

/-- Kernel-checked UNSAT certification of `z4Pow5CoreCNF` via `LeanLRAT.checkLRAT` (`decide`). -/
theorem z4Pow5AllHalf_lrat_ok :
    checkLRAT {res5['n_vars']} z4Pow5CoreCNF z4Pow5AllHalfSteps = true := by
  decide

end Z4Pow5AllHalfCerts
"""
    out_lean5 = LEAN_DIR / "Z4Pow5AllHalf_Certs.lean"
    out_lean5.write_text(lean5_code, encoding="utf-8", newline="\n")

    manifest = {
        "z4_4_half12_sym2": {k: v for k, v in res4.items() if k not in ("clauses", "steps", "used_orig_0idx")},
        "z4_5_allhalf_sym2_core": {k: v for k, v in res5.items() if k not in ("clauses", "steps", "used_orig_0idx")},
    }
    (CERT_DIR / "z4_lrat_manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out_lean4} ({out_lean4.stat().st_size:,} B), {out_lean5} ({out_lean5.stat().st_size:,} B), and manifest!")


if __name__ == "__main__":
    main()
