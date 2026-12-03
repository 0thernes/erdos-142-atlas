#!/usr/bin/env python3
"""Generate standalone zero-Mathlib Lean 4.35.0 proofs for Pillar B:
  - lean/AvoiderEnforcerK3AllN.lean   (Complete All-N k=3 classification, AF & EF)
  - lean/AvoiderEnforcerK4Base.lean   (Quadruple parity oscillation k=4: N=10..15 AF & EF)
  - lean/AvoiderEnforcerK4Lockin.lean (k=4 N=16 AF Enforcer lock-in -> Complete All-N k=4!)
  - lean/AvoiderEnforcerOscillation.lean (Top-level façade + Theorems B.1–B.6 + tamper controls)

Reads lab/maker_breaker_k4/ae_compact_dags.json, materializes explicit .pigeon / .pair leaves,
and self-verifies EVERY single step in Python against Lean's exact verifier logic!
"""
import json
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DATA_JSON = Path(__file__).parent / "ae_compact_dags.json"
LEAN_DIR = ROOT / "lean"


def rev_mask(N, m):
    r = 0
    for i in range(N):
        if (m >> i) & 1:
            r |= 1 << (N - 1 - i)
    return r


def all_aps_params(N, k):
    res = []
    for a in range(N):
        for d in range(1, N):
            if a + (k - 1) * d < N:
                m = 0
                for t in range(k):
                    m |= 1 << (a + t * d)
                res.append((a, d, m))
    return res


def has_kap(aps, av):
    for _, _, m in aps:
        if (av & m) == m:
            return True
    return False


def no_alive_ap(aps, av, enf):
    if (av & enf) != 0:
        return False
    for _, _, m in aps:
        if (m & enf) == 0:
            return False
    return True


def build_pigeon_witness(N, k, aps, av, enf, av_turn):
    """Find explicit (poisons, pack) witnesses for checkEnfPigeonLeaf."""
    all_m = (1 << N) - 1
    empty = all_m & ~(av | enf)
    em_pop = empty.bit_count()
    need = (em_pop + 1) // 2 if av_turn else em_pop // 2

    poisons = []
    pmask = 0
    for a, d, m in aps:
        if m & enf:
            continue
        rem = m & ~av
        if rem.bit_count() == 1:
            x = rem.bit_length() - 1
            if (empty >> x) & 1 and not ((pmask >> x) & 1):
                poisons.append((x, a, d))
                pmask |= 1 << x
    safe = empty & ~pmask
    safe_pop = safe.bit_count()
    if safe_pop < need:
        return poisons, []

    # Try greedy packing in both forward and reverse order, else exact backtracking max-packing!
    cands = []
    for target_sz in range(2, k + 1):
        for a, d, m in aps:
            if m & enf:
                continue
            rem = m & empty
            if (rem & ~safe) != 0:
                continue
            if rem.bit_count() == target_sz:
                cands.append((a, d, rem))

    for order in (cands, list(reversed(cands))):
        used = 0
        pack = []
        for a, d, rem in order:
            if (rem & used) == 0:
                used |= rem
                pack.append((a, d))
                if safe_pop - len(pack) < need:
                    return poisons, pack

    # Exact tiny backtracking for maximum disjoint packing
    target_cnt = safe_pop - need + 1
    best_pack = []
    def bt(idx, used, cur):
        if len(cur) >= target_cnt:
            best_pack[:] = cur
            return True
        if idx >= len(cands) or len(cur) + (len(cands) - idx) < target_cnt:
            return False
        a, d, rem = cands[idx]
        if (rem & used) == 0:
            cur.append((a, d))
            if bt(idx + 1, used | rem, cur):
                return True
            cur.pop()
        return bt(idx + 1, used, cur)
    if bt(0, 0, []):
        return poisons, best_pack
    raise RuntimeError(f"Failed to build pigeon witness for N={N} k={k} av={av} enf={enf} t={av_turn}")


def canon_state(N, av, enf):
    rav, renf = rev_mask(N, av), rev_mask(N, enf)
    if rav < av or (rav == av and renf < enf):
        return rav, renf, True
    return av, enf, False


def compile_enf_dag(entry):
    N, k = entry["N"], entry["k"]
    av_first = entry["av_first"]
    raw_nodes = entry["nodes"]
    aps = all_aps_params(N, k)
    all_m = (1 << N) - 1

    # Map canonical (av, enf, av_turn) -> index in emitted `steps`
    steps = []
    idx_map = {}

    def get_child_code(av, enf, av_turn):
        if has_kap(aps, av):
            return 0
        cav, cenf, flip = canon_state(N, av, enf)
        key = (cav, cenf, av_turn)
        if key not in idx_map:
            # Must be a pigeonhole/packing leaf!
            poisons, pack = build_pigeon_witness(N, k, aps, cav, cenf, av_turn)
            nid = len(steps)
            idx_map[key] = nid
            steps.append(("pigeon", cav, cenf, av_turn, poisons, pack))
        nid = idx_map[key]
        return 2 * nid + (2 if flip else 1)

    for av, enf, av_turn_int, mv, _pairs in raw_nodes:
        av_turn = bool(av_turn_int)
        key = (av, enf, av_turn)
        if key in idx_map:
            continue
        if not av_turn:
            # Enforcer move!
            assert mv >= 0 and mv < N and not ((av | enf) & (1 << mv))
            code = get_child_code(av, enf | (1 << mv), True)
            nid = len(steps)
            idx_map[key] = nid
            steps.append(("enfMove", av, enf, mv, code))
        else:
            # Avoider branch!
            is_sym = (rev_mask(N, av) == av and rev_mask(N, enf) == enf)
            lim = (N + 1) // 2 if is_sym else N
            branches = []
            for x in range(lim):
                if not ((av | enf) & (1 << x)):
                    code = get_child_code(av | (1 << x), enf, False)
                    branches.append((x, code))
            nid = len(steps)
            idx_map[key] = nid
            steps.append(("avBranch", av, enf, is_sym, branches))

    # Ensure root (0, 0, av_first) is the LAST step!
    root_key = (0, 0, av_first)
    assert root_key in idx_map, "Root missing!"
    assert idx_map[root_key] == len(steps) - 1, f"Root at {idx_map[root_key]} != {len(steps)-1}"

    # Verify root step strictly!
    verify_enf_steps(N, k, av_first, aps, steps)
    return steps


def verify_enf_steps(N, k, av_first, aps, steps):
    tbl = {}
    for idx, st in enumerate(steps):
        tag = st[0]
        if tag == "pigeon":
            _, av, enf, t, poisons, pack = st
            pmask = 0
            for x, a, d in poisons:
                assert 0 < d and a + (k - 1) * d < N
                m = 0
                for j in range(k): m |= 1 << (a + j * d)
                assert (m & (av | (1 << x))) == m
                pmask |= 1 << x
            safe = ((1 << N) - 1) & ~(av | enf | pmask)
            em = (((1 << N) - 1) & ~(av | enf)).bit_count()
            need = (em + 1) // 2 if t else em // 2
            assert len(pack) <= safe.bit_count() and safe.bit_count() - len(pack) < need
            used = 0
            for a, d in pack:
                assert 0 < d and a + (k - 1) * d < N
                m = 0
                for j in range(k): m |= 1 << (a + j * d)
                assert (m & (av | safe)) == m
                rem = m & safe
                assert (rem & used) == 0
                used |= rem
            tbl[idx] = (av, enf, t)
        elif tag == "enfMove":
            _, av, enf, mv, code = st
            assert mv < N and not ((av | enf) & (1 << mv))
            _check_enf_ref(N, aps, tbl, av, enf | (1 << mv), True, code)
            tbl[idx] = (av, enf, False)
        elif tag == "avBranch":
            _, av, enf, sym, branches = st
            if sym:
                assert rev_mask(N, av) == av and rev_mask(N, enf) == enf
            lim = (N + 1) // 2 if sym else N
            bmap = dict(branches)
            for x in range(lim):
                if not ((av | enf) & (1 << x)):
                    assert x in bmap
                    _check_enf_ref(N, aps, tbl, av | (1 << x), enf, False, bmap[x])
            tbl[idx] = (av, enf, True)
    assert tbl[len(steps) - 1] == (0, 0, av_first)


def _check_enf_ref(N, aps, tbl, av, enf, t, code):
    if code == 0:
        assert has_kap(aps, av)
    else:
        cid = (code - 1) // 2
        flip = ((code - 1) % 2) == 1
        a0, e0, t0 = tbl[cid]
        assert t0 == t
        if flip:
            assert rev_mask(N, av) == a0 and rev_mask(N, enf) == e0
        else:
            assert av == a0 and enf == e0


def compile_av_dag(entry):
    N, k = entry["N"], entry["k"]
    av_first = entry["av_first"]
    raw_nodes = entry["nodes"]
    aps = all_aps_params(N, k)

    steps = []
    idx_map = {}

    def get_child_code(av, enf, av_turn):
        if no_alive_ap(aps, av, enf):
            return 0
        cav, cenf, flip = canon_state(N, av, enf)
        key = (cav, cenf, av_turn)
        if key not in idx_map:
            # Must be full board (0 empty) or 1 empty on enf_turn -> empty pairing leaf!
            all_m = (1 << N) - 1
            empty = all_m & ~(cav | cenf)
            if empty == 0 or (not av_turn and empty.bit_count() == 1):
                nid = len(steps)
                idx_map[key] = nid
                steps.append(("pair", cav, cenf, av_turn, []))
            else:
                raise RuntimeError(f"Missing Av node N={N} k={k} av={cav} enf={cenf} t={av_turn} emp={empty.bit_count()}")
        nid = idx_map[key]
        return 2 * nid + (2 if flip else 1)

    for av, enf, av_turn_int, mv, pairs in raw_nodes:
        av_turn = bool(av_turn_int)
        key = (av, enf, av_turn)
        if key in idx_map:
            continue
        if mv == -2:
            nid = len(steps)
            idx_map[key] = nid
            steps.append(("pair", av, enf, av_turn, [(u, v) for u, v in pairs]))
        elif av_turn:
            assert mv >= 0 and mv < N and not ((av | enf) & (1 << mv))
            code = get_child_code(av | (1 << mv), enf, False)
            nid = len(steps)
            idx_map[key] = nid
            steps.append(("avMove", av, enf, mv, code))
        else:
            is_sym = (rev_mask(N, av) == av and rev_mask(N, enf) == enf)
            lim = (N + 1) // 2 if is_sym else N
            branches = []
            for x in range(lim):
                if not ((av | enf) & (1 << x)):
                    code = get_child_code(av, enf | (1 << x), True)
                    branches.append((x, code))
            nid = len(steps)
            idx_map[key] = nid
            steps.append(("enfBranch", av, enf, is_sym, branches))

    root_key = (0, 0, av_first)
    assert root_key in idx_map and idx_map[root_key] == len(steps) - 1
    verify_av_steps(N, k, av_first, aps, steps)
    return steps


def verify_av_steps(N, k, av_first, aps, steps):
    tbl = {}
    for idx, st in enumerate(steps):
        tag = st[0]
        if tag == "pair":
            _, av, enf, t, pairs = st
            assert (av & enf) == 0
            pm = 0
            for u, v in pairs:
                assert u < N and v < N and u != v
                assert not ((av | enf | pm) & (1 << u))
                assert not ((av | enf | pm) & (1 << v))
                pm |= (1 << u) | (1 << v)
            rem = [i for i in range(N) if not ((av | enf | pm) & (1 << i))]
            assert (len(rem) == 0) if t else (len(rem) <= 1)
            for _, _, m in aps:
                if (m & enf) == 0:
                    assert any(((m >> u) & 1) and ((m >> v) & 1) for u, v in pairs)
            tbl[idx] = (av, enf, t)
        elif tag == "avMove":
            _, av, enf, mv, code = st
            assert not has_kap(aps, av)
            assert mv < N and not ((av | enf) & (1 << mv))
            _check_av_ref(N, aps, tbl, av | (1 << mv), enf, False, code)
            tbl[idx] = (av, enf, True)
        elif tag == "enfBranch":
            _, av, enf, sym, branches = st
            assert not has_kap(aps, av)
            if sym:
                assert rev_mask(N, av) == av and rev_mask(N, enf) == enf
            lim = (N + 1) // 2 if sym else N
            bmap = dict(branches)
            for x in range(lim):
                if not ((av | enf) & (1 << x)):
                    assert x in bmap
                    _check_av_ref(N, aps, tbl, av, enf | (1 << x), True, bmap[x])
            tbl[idx] = (av, enf, False)
    assert tbl[len(steps) - 1] == (0, 0, av_first)


def _check_av_ref(N, aps, tbl, av, enf, t, code):
    if code == 0:
        assert no_alive_ap(aps, av, enf)
    else:
        cid = (code - 1) // 2
        flip = ((code - 1) % 2) == 1
        a0, e0, t0 = tbl[cid]
        assert t0 == t
        if flip:
            assert rev_mask(N, av) == a0 and rev_mask(N, enf) == e0
        else:
            assert av == a0 and enf == e0


def fmt_enf_step(st):
    tag = st[0]
    if tag == "pigeon":
        _, av, enf, t, poisons, pack = st
        ts = "true" if t else "false"
        ps = "[" + ",".join(f"({x},{a},{d})" for x, a, d in poisons) + "]"
        pk = "[" + ",".join(f"({a},{d})" for a, d in pack) + "]"
        return f".pigeon {av} {enf} {ts} {ps} {pk}"
    elif tag == "enfMove":
        _, av, enf, mv, code = st
        return f".enfMove {av} {enf} {mv} {code}"
    else:
        _, av, enf, sym, branches = st
        ss = "true" if sym else "false"
        bs = "[" + ",".join(f"({x},{c})" for x, c in branches) + "]"
        return f".avBranch {av} {enf} {ss} {bs}"


def fmt_av_step(st):
    tag = st[0]
    if tag == "pair":
        _, av, enf, t, pairs = st
        ts = "true" if t else "false"
        ps = "[" + ",".join(f"({u},{v})" for u, v in pairs) + "]"
        return f".pair {av} {enf} {ts} {ps}"
    elif tag == "avMove":
        _, av, enf, mv, code = st
        return f".avMove {av} {enf} {mv} {code}"
    else:
        _, av, enf, sym, branches = st
        ss = "true" if sym else "false"
        bs = "[" + ",".join(f"({x},{c})" for x, c in branches) + "]"
        return f".enfBranch {av} {enf} {ss} {bs}"


def fmt_chunked_list(prefix, ty, items, fmt_fn, chunk_size=300):
    if len(items) <= chunk_size:
        body = ",\n  ".join(fmt_fn(x) for x in items)
        return f"def {prefix} : List {ty} := [\n  {body}\n]"
    blocks = []
    names = []
    for i in range(0, len(items), chunk_size):
        cn = f"{prefix}_c{i // chunk_size}"
        names.append(cn)
        body = ",\n  ".join(fmt_fn(x) for x in items[i : i + chunk_size])
        blocks.append(f"private def {cn} : List {ty} := [\n  {body}\n]")
    # Balanced append tree to avoid deep linear recursion!
    def bal(ns):
        if len(ns) == 1:
            return ns[0]
        m = len(ns) // 2
        return f"({bal(ns[:m])} ++ {bal(ns[m:])})"
    blocks.append(f"def {prefix} : List {ty} := {bal(names)}")
    return "\n\n".join(blocks)


def fmt_aps_def(name, N, k):
    ms = [str(m) for _, _, m in all_aps_params(N, k)]
    return f"private def {name} : List Nat := [{', '.join(ms)}]"


def main():
    t0 = time.time()
    data = json.loads(DATA_JSON.read_text(encoding="utf-8"))

    # Compile and self-verify all needed DAGs!
    k3_n4_av = compile_av_dag(data["k3_N4_EF_AV"])
    k3_n5_enf = compile_enf_dag(data["k3_N5_AF_ENF"])
    k3_n7_av = compile_av_dag(data["k3_N7_EF_AV"])
    k3_n8_enf = compile_enf_dag(data["k3_N8_AF_ENF"])

    k4_n10_av = compile_av_dag(data["k4_N10_EF_AV"])
    k4_n11_enf = compile_enf_dag(data["k4_N11_AF_ENF"])
    k4_n15_av = compile_av_dag(data["k4_N15_EF_AV"])
    k4_n16_enf = compile_enf_dag(data["k4_N16_AF_ENF"])

    for name, st in [
        ("k3_N4_EF_AV", k3_n4_av), ("k3_N5_AF_ENF", k3_n5_enf),
        ("k3_N7_EF_AV", k3_n7_av), ("k3_N8_AF_ENF", k3_n8_enf),
        ("k4_N10_EF_AV", k4_n10_av), ("k4_N11_AF_ENF", k4_n11_enf),
        ("k4_N15_EF_AV", k4_n15_av), ("k4_N16_AF_ENF", k4_n16_enf),
    ]:
        print(f"VERIFIED {name:14s}: {len(st):6d} Lean DAG steps")

    # 1. lean/AvoiderEnforcerK3AllN.lean
    k3_src = f"""import AvoiderEnforcerTheory

/-!
# Complete All-`N` Classification of Strict Avoider–Enforcer 3-AP Games (Theorem B.4)

Proves the exact winner for EVERY `N : Nat` and BOTH starting players from 4 tiny base DAGs
(`1 + 13 + 23 + 63` core states) plus universal Step-2 Parity Monotonicity (`enforcer_step2_monotonicity`)
and `+1`-Shift Duality (`enforcer_shift1_af_to_ef`):
- Avoider-first `k = 3`: Enforcer wins iff `N = 5 ∨ 7 ≤ N` (Avoider wins iff `N ≤ 4 ∨ N = 6`).
- Enforcer-first `k = 3`: Enforcer wins iff `N = 6 ∨ 8 ≤ N` (Avoider wins iff `N ≤ 5 ∨ N = 7`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 1000000

namespace AvoiderEnforcer

{fmt_chunked_list("dag_k3_N4_EF_AV", "AvStep", k3_n4_av, fmt_av_step)}

{fmt_chunked_list("dag_k3_N5_AF_ENF", "EnfStep", k3_n5_enf, fmt_enf_step)}

{fmt_chunked_list("dag_k3_N7_EF_AV", "AvStep", k3_n7_av, fmt_av_step)}

{fmt_chunked_list("dag_k3_N8_AF_ENF", "EnfStep", k3_n8_enf, fmt_enf_step)}

{fmt_aps_def("aps_4_3", 4, 3)}
{fmt_aps_def("aps_5_3", 5, 3)}
{fmt_aps_def("aps_7_3", 7, 3)}
{fmt_aps_def("aps_8_3", 8, 3)}

theorem k3_N4_EF_avoider : AvoiderWins 4 3 false 0 0 := checkAvDAG_sound (by omega) (aps := aps_4_3) (steps := dag_k3_N4_EF_AV) rfl
theorem k3_N5_AF_enforcer : EnforcerWins 5 3 true 0 0 := checkEnfDAG_sound (aps := aps_5_3) (steps := dag_k3_N5_AF_ENF) rfl
theorem k3_N7_EF_avoider : AvoiderWins 7 3 false 0 0 := checkAvDAG_sound (by omega) (aps := aps_7_3) (steps := dag_k3_N7_EF_AV) rfl
theorem k3_N8_AF_enforcer : EnforcerWins 8 3 true 0 0 := checkEnfDAG_sound (aps := aps_8_3) (steps := dag_k3_N8_AF_ENF) rfl

-- Derived small Avoider wins via Step-2 contrapositive & +1-shift contrapositive
theorem k3_N6_AF_avoider : AvoiderWins 6 3 true 0 0 := avoider_shift1_ef_to_af 6 3 k3_N7_EF_avoider
theorem k3_N5_EF_avoider : AvoiderWins 5 3 false 0 0 := avoider_step2_down 5 3 false k3_N7_EF_avoider
theorem k3_N4_AF_avoider : AvoiderWins 4 3 true 0 0 := avoider_shift1_ef_to_af 4 3 k3_N5_EF_avoider
theorem k3_N3_AF_avoider : AvoiderWins 3 3 true 0 0 := avoider_shift1_ef_to_af 3 3 k3_N4_EF_avoider
theorem k3_N3_EF_avoider : AvoiderWins 3 3 false 0 0 := avoider_step2_down 3 3 false k3_N5_EF_avoider
theorem k3_N2_AF_avoider : AvoiderWins 2 3 true 0 0 := avoider_shift1_ef_to_af 2 3 k3_N3_EF_avoider
theorem k3_N2_EF_avoider : AvoiderWins 2 3 false 0 0 := avoider_step2_down 2 3 false k3_N4_EF_avoider
theorem k3_N1_AF_avoider : AvoiderWins 1 3 true 0 0 := avoider_shift1_ef_to_af 1 3 k3_N2_EF_avoider
theorem k3_N1_EF_avoider : AvoiderWins 1 3 false 0 0 := avoider_step2_down 1 3 false k3_N3_EF_avoider
theorem k3_N0_AF_avoider : AvoiderWins 0 3 true 0 0 := avoider_shift1_ef_to_af 0 3 k3_N1_EF_avoider
theorem k3_N0_EF_avoider : AvoiderWins 0 3 false 0 0 := avoider_step2_down 0 3 false k3_N2_EF_avoider

theorem k3_N6_EF_enforcer : EnforcerWins 6 3 false 0 0 := enforcer_shift1_af_to_ef 5 3 k3_N5_AF_enforcer
theorem k3_N7_AF_enforcer : EnforcerWins 7 3 true 0 0 := enforcer_step2_monotonicity 5 3 true k3_N5_AF_enforcer
theorem k3_N8_EF_enforcer : EnforcerWins 8 3 false 0 0 := enforcer_step2_monotonicity 6 3 false k3_N6_EF_enforcer
theorem k3_N9_EF_enforcer : EnforcerWins 9 3 false 0 0 := enforcer_shift1_af_to_ef 8 3 k3_N8_AF_enforcer

/-- **HEADLINE THEOREM B.4a (Complete All-`N` Strict Avoider–Enforcer `k = 3`, Avoider-first):** -/
theorem ae_k3_avoiderFirst_complete (N : Nat) :
    EnforcerWins N 3 true 0 0 ↔ (N = 5 ∨ 7 ≤ N) := by
  constructor
  · intro hE
    match N with
    | 0 => exact absurd hE (fun h => not_both_win h k3_N0_AF_avoider)
    | 1 => exact absurd hE (fun h => not_both_win h k3_N1_AF_avoider)
    | 2 => exact absurd hE (fun h => not_both_win h k3_N2_AF_avoider)
    | 3 => exact absurd hE (fun h => not_both_win h k3_N3_AF_avoider)
    | 4 => exact absurd hE (fun h => not_both_win h k3_N4_AF_avoider)
    | 5 => exact Or.inl rfl
    | 6 => exact absurd hE (fun h => not_both_win h k3_N6_AF_avoider)
    | n + 7 => exact Or.inr (by omega)
  · rintro (rfl | hge)
    · exact k3_N5_AF_enforcer
    · by_cases hodd : N % 2 = 1
      · have h := enforcer_step2_iter 5 3 true k3_N5_AF_enforcer ((N - 5) / 2)
        have heq : 5 + 2 * ((N - 5) / 2) = N := by omega
        rwa [heq] at h
      · have h := enforcer_step2_iter 8 3 true k3_N8_AF_enforcer ((N - 8) / 2)
        have heq : 8 + 2 * ((N - 8) / 2) = N := by omega
        rwa [heq] at h

/-- **HEADLINE THEOREM B.4b (Complete All-`N` Strict Avoider–Enforcer `k = 3`, Enforcer-first):** -/
theorem ae_k3_enforcerFirst_complete (N : Nat) :
    EnforcerWins N 3 false 0 0 ↔ (N = 6 ∨ 8 ≤ N) := by
  constructor
  · intro hE
    match N with
    | 0 => exact absurd hE (fun h => not_both_win h k3_N0_EF_avoider)
    | 1 => exact absurd hE (fun h => not_both_win h k3_N1_EF_avoider)
    | 2 => exact absurd hE (fun h => not_both_win h k3_N2_EF_avoider)
    | 3 => exact absurd hE (fun h => not_both_win h k3_N3_EF_avoider)
    | 4 => exact absurd hE (fun h => not_both_win h k3_N4_EF_avoider)
    | 5 => exact absurd hE (fun h => not_both_win h k3_N5_EF_avoider)
    | 6 => exact Or.inl rfl
    | 7 => exact absurd hE (fun h => not_both_win h k3_N7_EF_avoider)
    | n + 8 => exact Or.inr (by omega)
  · rintro (rfl | hge)
    · exact k3_N6_EF_enforcer
    · by_cases heven : N % 2 = 0
      · have h := enforcer_step2_iter 6 3 false k3_N6_EF_enforcer ((N - 6) / 2)
        have heq : 6 + 2 * ((N - 6) / 2) = N := by omega
        rwa [heq] at h
      · have h := enforcer_step2_iter 9 3 false k3_N9_EF_enforcer ((N - 9) / 2)
        have heq : 9 + 2 * ((N - 9) / 2) = N := by omega
        rwa [heq] at h

/-- **Explicit Non-Monotonic Parity Flip (`k = 3`):** `4:AV, 5:ENF, 6:AV, 7:ENF` (AF) & `5:AV, 6:ENF, 7:AV, 8:ENF` (EF). -/
theorem ae_k3_nonmonotonic_parity_flip :
    AvoiderWins 4 3 true 0 0 ∧ EnforcerWins 5 3 true 0 0 ∧
    AvoiderWins 6 3 true 0 0 ∧ EnforcerWins 7 3 true 0 0 ∧
    AvoiderWins 5 3 false 0 0 ∧ EnforcerWins 6 3 false 0 0 ∧
    AvoiderWins 7 3 false 0 0 ∧ EnforcerWins 8 3 false 0 0 :=
  ⟨k3_N4_AF_avoider, k3_N5_AF_enforcer, k3_N6_AF_avoider, k3_N7_AF_enforcer,
   k3_N5_EF_avoider, k3_N6_EF_enforcer, k3_N7_EF_avoider, k3_N8_EF_enforcer⟩

end AvoiderEnforcer
"""
    (LEAN_DIR / "AvoiderEnforcerK3AllN.lean").write_text(k3_src, encoding="utf-8")

    # 2. lean/AvoiderEnforcerK4Base.lean (N=10 EF AV, N=11 AF ENF, N=15 EF AV)
    k4_base_src = f"""import AvoiderEnforcerTheory

/-!
# Strict Avoider–Enforcer 4-AP Quadruple Parity Oscillation (Theorem B.5)

Kernel-verifies the 3 base strategy DAGs (`k4_N10_EF_AV` [1 pairing], `k4_N11_AF_ENF` [{len(k4_n11_enf)} steps],
`k4_N15_EF_AV` [{len(k4_n15_av)} steps]) proving:
- **Avoider-first quadruple parity oscillation (`N = 10..15`):**
  `10:AV → 11:ENF → 12:AV → 13:ENF → 14:AV → 15:ENF` (4 consecutive winner reversals!),
  plus ALL odd `N ≥ 11` are Enforcer wins and ALL even `N ≤ 14` (and odd `N ≤ 9`) are Avoider wins!
- **Enforcer-first quadruple parity oscillation (`N = 11..15`):**
  `11:AV → 12:ENF → 13:AV → 14:ENF → 15:AV`,
  plus ALL even `N ≥ 12` are Enforcer wins and ALL odd `N ≤ 15` (and even `N ≤ 10`) are Avoider wins!
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace AvoiderEnforcer

{fmt_chunked_list("dag_k4_N10_EF_AV", "AvStep", k4_n10_av, fmt_av_step)}

{fmt_chunked_list("dag_k4_N11_AF_ENF", "EnfStep", k4_n11_enf, fmt_enf_step)}

{fmt_chunked_list("dag_k4_N15_EF_AV", "AvStep", k4_n15_av, fmt_av_step)}

{fmt_aps_def("aps_10_4", 10, 4)}
{fmt_aps_def("aps_11_4", 11, 4)}
{fmt_aps_def("aps_15_4", 15, 4)}

theorem k4_N10_EF_avoider : AvoiderWins 10 4 false 0 0 := checkAvDAG_sound (by omega) (aps := aps_10_4) (steps := dag_k4_N10_EF_AV) rfl
theorem k4_N11_AF_enforcer : EnforcerWins 11 4 true 0 0 := checkEnfDAG_sound (aps := aps_11_4) (steps := dag_k4_N11_AF_ENF) rfl
theorem k4_N15_EF_avoider : AvoiderWins 15 4 false 0 0 := checkAvDAG_sound (by omega) (aps := aps_15_4) (steps := dag_k4_N15_EF_AV) rfl

-- Exact chain of derived Avoider wins (every N ≤ 10, plus 12, 14 AF and 11, 13, 15 EF!)
theorem k4_N14_AF_avoider : AvoiderWins 14 4 true 0 0 := avoider_shift1_ef_to_af 14 4 k4_N15_EF_avoider
theorem k4_N13_EF_avoider : AvoiderWins 13 4 false 0 0 := avoider_step2_down 13 4 false k4_N15_EF_avoider
theorem k4_N12_AF_avoider : AvoiderWins 12 4 true 0 0 := avoider_shift1_ef_to_af 12 4 k4_N13_EF_avoider
theorem k4_N11_EF_avoider : AvoiderWins 11 4 false 0 0 := avoider_step2_down 11 4 false k4_N13_EF_avoider
theorem k4_N10_AF_avoider : AvoiderWins 10 4 true 0 0 := avoider_shift1_ef_to_af 10 4 k4_N11_EF_avoider
theorem k4_N9_AF_avoider : AvoiderWins 9 4 true 0 0 := avoider_shift1_ef_to_af 9 4 k4_N10_EF_avoider
theorem k4_N9_EF_avoider : AvoiderWins 9 4 false 0 0 := avoider_step2_down 9 4 false k4_N11_EF_avoider
theorem k4_N8_AF_avoider : AvoiderWins 8 4 true 0 0 := avoider_shift1_ef_to_af 8 4 k4_N9_EF_avoider
theorem k4_N8_EF_avoider : AvoiderWins 8 4 false 0 0 := avoider_step2_down 8 4 false k4_N10_EF_avoider
theorem k4_N7_AF_avoider : AvoiderWins 7 4 true 0 0 := avoider_shift1_ef_to_af 7 4 k4_N8_EF_avoider
theorem k4_N7_EF_avoider : AvoiderWins 7 4 false 0 0 := avoider_step2_down 7 4 false k4_N9_EF_avoider
theorem k4_N6_AF_avoider : AvoiderWins 6 4 true 0 0 := avoider_shift1_ef_to_af 6 4 k4_N7_EF_avoider
theorem k4_N6_EF_avoider : AvoiderWins 6 4 false 0 0 := avoider_step2_down 6 4 false k4_N8_EF_avoider
theorem k4_N5_AF_avoider : AvoiderWins 5 4 true 0 0 := avoider_shift1_ef_to_af 5 4 k4_N6_EF_avoider
theorem k4_N5_EF_avoider : AvoiderWins 5 4 false 0 0 := avoider_step2_down 5 4 false k4_N7_EF_avoider
theorem k4_N4_AF_avoider : AvoiderWins 4 4 true 0 0 := avoider_shift1_ef_to_af 4 4 k4_N5_EF_avoider
theorem k4_N4_EF_avoider : AvoiderWins 4 4 false 0 0 := avoider_step2_down 4 4 false k4_N6_EF_avoider
theorem k4_N3_AF_avoider : AvoiderWins 3 4 true 0 0 := avoider_shift1_ef_to_af 3 4 k4_N4_EF_avoider
theorem k4_N3_EF_avoider : AvoiderWins 3 4 false 0 0 := avoider_step2_down 3 4 false k4_N5_EF_avoider
theorem k4_N2_AF_avoider : AvoiderWins 2 4 true 0 0 := avoider_shift1_ef_to_af 2 4 k4_N3_EF_avoider
theorem k4_N2_EF_avoider : AvoiderWins 2 4 false 0 0 := avoider_step2_down 2 4 false k4_N4_EF_avoider
theorem k4_N1_AF_avoider : AvoiderWins 1 4 true 0 0 := avoider_shift1_ef_to_af 1 4 k4_N2_EF_avoider
theorem k4_N1_EF_avoider : AvoiderWins 1 4 false 0 0 := avoider_step2_down 1 4 false k4_N3_EF_avoider
theorem k4_N0_AF_avoider : AvoiderWins 0 4 true 0 0 := avoider_shift1_ef_to_af 0 4 k4_N1_EF_avoider
theorem k4_N0_EF_avoider : AvoiderWins 0 4 false 0 0 := avoider_step2_down 0 4 false k4_N2_EF_avoider

-- Derived Enforcer wins via Step-2 monotonicity & +1-shift!
theorem k4_N12_EF_enforcer : EnforcerWins 12 4 false 0 0 := enforcer_shift1_af_to_ef 11 4 k4_N11_AF_enforcer
theorem k4_N13_AF_enforcer : EnforcerWins 13 4 true 0 0 := enforcer_step2_monotonicity 11 4 true k4_N11_AF_enforcer
theorem k4_N14_EF_enforcer : EnforcerWins 14 4 false 0 0 := enforcer_step2_monotonicity 12 4 false k4_N12_EF_enforcer
theorem k4_N15_AF_enforcer : EnforcerWins 15 4 true 0 0 := enforcer_step2_monotonicity 13 4 true k4_N13_AF_enforcer
theorem k4_N16_EF_enforcer : EnforcerWins 16 4 false 0 0 := enforcer_step2_monotonicity 14 4 false k4_N14_EF_enforcer

/-- **HEADLINE THEOREM B.5 (Quadruple Parity Oscillation of Strict Avoider–Enforcer 4-APs):**
    Four consecutive winner reversals as `N` increases by 1 (`10:AV, 11:ENF, 12:AV, 13:ENF, 14:AV, 15:ENF`
    Avoider-first; `11:AV, 12:ENF, 13:AV, 14:ENF, 15:AV, 16:ENF` Enforcer-first)! -/
theorem ae_k4_quadruple_parity_oscillation :
    AvoiderWins 10 4 true 0 0 ∧ EnforcerWins 11 4 true 0 0 ∧
    AvoiderWins 12 4 true 0 0 ∧ EnforcerWins 13 4 true 0 0 ∧
    AvoiderWins 14 4 true 0 0 ∧ EnforcerWins 15 4 true 0 0 ∧
    AvoiderWins 11 4 false 0 0 ∧ EnforcerWins 12 4 false 0 0 ∧
    AvoiderWins 13 4 false 0 0 ∧ EnforcerWins 14 4 false 0 0 ∧
    AvoiderWins 15 4 false 0 0 ∧ EnforcerWins 16 4 false 0 0 :=
  ⟨k4_N10_AF_avoider, k4_N11_AF_enforcer, k4_N12_AF_avoider, k4_N13_AF_enforcer,
   k4_N14_AF_avoider, k4_N15_AF_enforcer,
   k4_N11_EF_avoider, k4_N12_EF_enforcer, k4_N13_EF_avoider, k4_N14_EF_enforcer,
   k4_N15_EF_avoider, k4_N16_EF_enforcer⟩

end AvoiderEnforcer
"""
    (LEAN_DIR / "AvoiderEnforcerK4Base.lean").write_text(k4_base_src, encoding="utf-8")

    # 3. lean/AvoiderEnforcerK4Lockin.lean (k4_N16_AF_ENF -> Complete All-N k=4!)
    k4_lock_src = f"""import AvoiderEnforcerTheory

/-!
# Strict Avoider–Enforcer 4-AP Even Lock-In at `N = 16` (`k4_N16_AF_enforcer`)

Kernel-verifies the `{len(k4_n16_enf)}`-step strategy DAG proving `EnforcerWins 16 4 true 0 0`.
Combined with `AvoiderEnforcerK4Base` and Step-2 Parity Monotonicity (`enforcer_step2_monotonicity`),
this closes the ENTIRE infinite `N ∈ Nat` classification for `k = 4` (both starting players)!
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

namespace AvoiderEnforcer

{fmt_chunked_list("dag_k4_N16_AF_ENF", "EnfStep", k4_n16_enf, fmt_enf_step, chunk_size=400)}

{fmt_aps_def("aps_16_4", 16, 4)}

theorem k4_N16_AF_enforcer : EnforcerWins 16 4 true 0 0 :=
  checkEnfDAG_sound (aps := aps_16_4) (steps := dag_k4_N16_AF_ENF) rfl

theorem k4_N17_EF_enforcer : EnforcerWins 17 4 false 0 0 :=
  enforcer_shift1_af_to_ef 16 4 k4_N16_AF_enforcer

end AvoiderEnforcer
"""
    (LEAN_DIR / "AvoiderEnforcerK4Lockin.lean").write_text(k4_lock_src, encoding="utf-8")

    # 4. lean/AvoiderEnforcerOscillation.lean (Top-level façade + Complete All-N k=4 + tamper controls!)
    top_src = """import AvoiderEnforcerK3AllN
import AvoiderEnforcerK4Base
import AvoiderEnforcerK4Lockin

/-!
# Pillar B: Strict Avoider–Enforcer Non-Monotonic Parity Oscillations & Complete All-`N` Classifications

Unifies all Pillar B machine-checked theorems (zero `sorry`, zero `native_decide`, zero custom axioms):
- **Theorem B.1 (`enforcer_step2_monotonicity`):** Universal all-`N`, all-`k` Step-2 Parity Monotonicity.
- **Theorem B.2 (`enforcer_shift1_af_to_ef`):** Universal all-`N`, all-`k` `+1`-Shift Duality.
- **Theorem B.4 (`ae_k3_avoiderFirst_complete`, `ae_k3_enforcerFirst_complete`):** Complete All-`N` `k = 3` classification.
- **Theorem B.5 (`ae_k4_quadruple_parity_oscillation`):** Quadruple parity oscillation on `N = 10..15` (`k = 4`).
- **Theorem B.6 (`ae_k4_avoiderFirst_complete`, `ae_k4_enforcerFirst_complete`):** Complete All-`N` `k = 4` classification.
- **Negative Tamper Controls:** `tamper_k3_N6_not_enforcer`, `tamper_k4_N14_not_enforcer`, `tamper_k4_N11_not_avoider`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace AvoiderEnforcer

/-- **HEADLINE THEOREM B.6a (Complete All-`N` Strict Avoider–Enforcer `k = 4`, Avoider-first):**
    `EnforcerWins N 4 true 0 0 ↔ (N = 11 ∨ N = 13 ∨ 15 ≤ N)`! -/
theorem ae_k4_avoiderFirst_complete (N : Nat) :
    EnforcerWins N 4 true 0 0 ↔ (N = 11 ∨ N = 13 ∨ 15 ≤ N) := by
  constructor
  · intro hE
    match N with
    | 0 => exact absurd hE (fun h => not_both_win h k4_N0_AF_avoider)
    | 1 => exact absurd hE (fun h => not_both_win h k4_N1_AF_avoider)
    | 2 => exact absurd hE (fun h => not_both_win h k4_N2_AF_avoider)
    | 3 => exact absurd hE (fun h => not_both_win h k4_N3_AF_avoider)
    | 4 => exact absurd hE (fun h => not_both_win h k4_N4_AF_avoider)
    | 5 => exact absurd hE (fun h => not_both_win h k4_N5_AF_avoider)
    | 6 => exact absurd hE (fun h => not_both_win h k4_N6_AF_avoider)
    | 7 => exact absurd hE (fun h => not_both_win h k4_N7_AF_avoider)
    | 8 => exact absurd hE (fun h => not_both_win h k4_N8_AF_avoider)
    | 9 => exact absurd hE (fun h => not_both_win h k4_N9_AF_avoider)
    | 10 => exact absurd hE (fun h => not_both_win h k4_N10_AF_avoider)
    | 11 => exact Or.inl rfl
    | 12 => exact absurd hE (fun h => not_both_win h k4_N12_AF_avoider)
    | 13 => exact Or.inr (Or.inl rfl)
    | 14 => exact absurd hE (fun h => not_both_win h k4_N14_AF_avoider)
    | n + 15 => exact Or.inr (Or.inr (by omega))
  · rintro (rfl | rfl | hge)
    · exact k4_N11_AF_enforcer
    · exact k4_N13_AF_enforcer
    · by_cases hodd : N % 2 = 1
      · have h := enforcer_step2_iter 11 4 true k4_N11_AF_enforcer ((N - 11) / 2)
        have heq : 11 + 2 * ((N - 11) / 2) = N := by omega
        rwa [heq] at h
      · have h := enforcer_step2_iter 16 4 true k4_N16_AF_enforcer ((N - 16) / 2)
        have heq : 16 + 2 * ((N - 16) / 2) = N := by omega
        rwa [heq] at h

/-- **HEADLINE THEOREM B.6b (Complete All-`N` Strict Avoider–Enforcer `k = 4`, Enforcer-first):**
    `EnforcerWins N 4 false 0 0 ↔ (N = 12 ∨ N = 14 ∨ 16 ≤ N)`! -/
theorem ae_k4_enforcerFirst_complete (N : Nat) :
    EnforcerWins N 4 false 0 0 ↔ (N = 12 ∨ N = 14 ∨ 16 ≤ N) := by
  constructor
  · intro hE
    match N with
    | 0 => exact absurd hE (fun h => not_both_win h k4_N0_EF_avoider)
    | 1 => exact absurd hE (fun h => not_both_win h k4_N1_EF_avoider)
    | 2 => exact absurd hE (fun h => not_both_win h k4_N2_EF_avoider)
    | 3 => exact absurd hE (fun h => not_both_win h k4_N3_EF_avoider)
    | 4 => exact absurd hE (fun h => not_both_win h k4_N4_EF_avoider)
    | 5 => exact absurd hE (fun h => not_both_win h k4_N5_EF_avoider)
    | 6 => exact absurd hE (fun h => not_both_win h k4_N6_EF_avoider)
    | 7 => exact absurd hE (fun h => not_both_win h k4_N7_EF_avoider)
    | 8 => exact absurd hE (fun h => not_both_win h k4_N8_EF_avoider)
    | 9 => exact absurd hE (fun h => not_both_win h k4_N9_EF_avoider)
    | 10 => exact absurd hE (fun h => not_both_win h k4_N10_EF_avoider)
    | 11 => exact absurd hE (fun h => not_both_win h k4_N11_EF_avoider)
    | 12 => exact Or.inl rfl
    | 13 => exact absurd hE (fun h => not_both_win h k4_N13_EF_avoider)
    | 14 => exact Or.inr (Or.inl rfl)
    | 15 => exact absurd hE (fun h => not_both_win h k4_N15_EF_avoider)
    | n + 16 => exact Or.inr (Or.inr (by omega))
  · rintro (rfl | rfl | hge)
    · exact k4_N12_EF_enforcer
    · exact k4_N14_EF_enforcer
    · by_cases heven : N % 2 = 0
      · have h := enforcer_step2_iter 12 4 false k4_N12_EF_enforcer ((N - 12) / 2)
        have heq : 12 + 2 * ((N - 12) / 2) = N := by omega
        rwa [heq] at h
      · have h := enforcer_step2_iter 17 4 false k4_N17_EF_enforcer ((N - 17) / 2)
        have heq : 17 + 2 * ((N - 17) / 2) = N := by omega
        rwa [heq] at h

/-! ### Negative Tamper Controls -/

theorem tamper_k3_N6_not_enforcer : ¬ EnforcerWins 6 3 true 0 0 :=
  fun h => not_both_win h k3_N6_AF_avoider

theorem tamper_k4_N14_not_enforcer : ¬ EnforcerWins 14 4 true 0 0 :=
  fun h => not_both_win h k4_N14_AF_avoider

theorem tamper_k4_N11_not_avoider : ¬ AvoiderWins 11 4 true 0 0 :=
  fun h => not_both_win k4_N11_AF_enforcer h

theorem tamper_k3_N5_dag_rejected_on_N6 :
    checkEnfDAG 6 3 (allAPMasks 6 3) true dag_k3_N5_AF_ENF = false := rfl

end AvoiderEnforcer
"""
    (LEAN_DIR / "AvoiderEnforcerOscillation.lean").write_text(top_src, encoding="utf-8")
    print(f"Generated all 4 Pillar B Lean files in {time.time()-t0:.2f}s!")


if __name__ == "__main__":
    main()
