#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Pure-stdlib RUP-to-LRAT proof compiler, backward trimmer, independent LRAT verifier,
and Lean 4 (`LratSoundness`) certificate exporter for Erdős #142 SAT instances.

Pipeline
--------
1. `rup_to_lrat(n_vars, orig_clauses, rup_steps)`:
   Replays an ASCII RUP proof with 2-watched-literals propagation, recording exact
   antecedent clause IDs (`reason`) for every unit propagation, then traces backward
   from the derived empty clause `0` to prune unused derived clauses and emit a compact
   standard ASCII LRAT proof:
       <cid> <lits...> 0 <hint_cids...> 0
       <cid> d <del_cids...> 0
2. `verify_lrat(cnf_text, lrat_text)`:
   Independent linear-time LRAT checker sharing zero solver or compiler state.
   Checks every step strictly against its explicit hint sequence `H`: every hinted clause
   must be active and either unit (extending the falsifying trail) or falsified (closing
   the conflict). Rejects missing, inactive, out-of-order, or non-unit hints, duplicate
   clause IDs, and proofs that fail to derive the empty clause.
3. `export_lean_lrat(name, orig_clauses, lrat_steps)`:
   Formats a verified LRAT proof as Lean 4 definitions directly compatible with
   `lean/LratSoundness.lean` (`LratSoundness.checkLrat`).

Zero external dependencies (Python standard library only).
"""
from __future__ import annotations

import argparse
import hashlib
import sys
from pathlib import Path


def sha256_lf(text: str) -> str:
    return hashlib.sha256(
        text.replace("\r\n", "\n").replace("\r", "\n").encode("utf-8")
    ).hexdigest()


def parse_dimacs(cnf_text: str) -> tuple[int, list[list[int]]]:
    """Parse DIMACS CNF text into `(n_vars, clauses)` preserving original clause order."""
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
                raise ValueError(f"negative header count: {line!r}")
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
    if n_vars is None or cur:
        raise ValueError("missing 'p cnf' header or unterminated clause")
    return n_vars, clauses


def parse_rup_steps(proof_text: str, n_vars: int) -> list[tuple[str, list[int]]]:
    """Parse ASCII RUP/DRAT text into `[(kind, lits), ...]` where `kind in {'a', 'd'}`."""
    steps: list[tuple[str, list[int]]] = []
    for lineno, raw in enumerate(proof_text.splitlines(), 1):
        line = raw.strip()
        if not line or line.startswith("c"):
            continue
        toks = line.split()
        kind, body = ("d", toks[1:]) if toks[0] == "d" else ("a", toks)
        if not body or body[-1] != "0":
            raise ValueError(f"RUP line {lineno}: missing trailing 0")
        lits = [int(t) for t in body[:-1]]
        if any(lit == 0 or abs(lit) > n_vars for lit in lits):
            raise ValueError(f"RUP line {lineno}: literal out of range 1..{n_vars}")
        steps.append((kind, lits))
    return steps


def _clean_clause(raw: list[int]) -> list[int] | None:
    seen: set[int] = set()
    out: list[int] = []
    for lit in raw:
        if -lit in seen:
            return None
        if lit not in seen:
            seen.add(lit)
            out.append(lit)
    return out


def rup_to_lrat(
    n_vars: int,
    orig_clauses: list[list[int]],
    rup_steps: list[tuple[str, list[int]]],
    *,
    trim: bool = True,
) -> tuple[list[tuple], dict]:
    """Compile a verified RUP proof into compact hinted LRAT steps.

    Returns `(lrat_steps, stats)` where each element of `lrat_steps` is either:
      - `("a", cid, lits, hints)` for clause addition, or
      - `("d", anchor_cid, del_cids)` for clause deletion.
    Original clauses receive 1-based IDs `1..len(orig_clauses)`.
    """
    n_orig = len(orig_clauses)
    db: dict[int, list[int]] = {}
    active: dict[int, bool] = {}
    units: list[int] = []
    watches: dict[int, list[int]] = {s * v: [] for v in range(1, n_vars + 1) for s in (1, -1)}
    by_key: dict[tuple[int, ...], list[int]] = {}
    empty_cid: int | None = None

    def register(cid: int, raw: list[int]) -> None:
        nonlocal empty_cid
        c = _clean_clause(raw)
        if c is None:
            return
        db[cid] = c
        active[cid] = True
        by_key.setdefault(tuple(sorted(c)), []).append(cid)
        if not c:
            if empty_cid is None:
                empty_cid = cid
        elif len(c) == 1:
            units.append(cid)
        else:
            watches[c[0]].append(cid)
            watches[c[1]].append(cid)

    for idx, cl in enumerate(orig_clauses, 1):
        register(idx, cl)

    # Record untrimmed additions as (cid, lits, hints)
    raw_adds: list[tuple[int, list[int], list[int]]] = []
    next_cid = n_orig + 1

    def derive_hints(clause: list[int]) -> list[int] | None:
        if empty_cid is not None:
            return [empty_cid]
        val = [0] * (n_vars + 1)
        reason = [0] * (n_vars + 1)  # 0 = assumption from ¬clause, >0 = unit clause cid
        trail: list[int] = []

        def assign(lit: int, rcid: int) -> tuple[bool, int]:
            v = abs(lit)
            s = 1 if lit > 0 else -1
            cur = val[v]
            if cur == -s:
                return False, rcid
            if cur == 0:
                val[v] = s
                reason[v] = rcid
                trail.append(lit)
            return True, 0

        # Check existing unit clauses first
        conflict_cid: int | None = None
        conflict_var: int | None = None

        for ucid in units:
            if not active.get(ucid, False):
                continue
            lit = db[ucid][0]
            ok, _ = assign(lit, ucid)
            if not ok:
                conflict_cid = ucid
                conflict_var = abs(lit)
                break

        # Negate literals of candidate clause
        if conflict_cid is None:
            for lit in clause:
                ok, _ = assign(-lit, 0)
                if not ok:
                    # -lit contradicted an already propagated literal (or tautological clause)
                    v = abs(lit)
                    if reason[v] > 0:
                        conflict_cid = reason[v]
                        conflict_var = v
                    else:
                        # Candidate clause contains both lit and -lit (tautology)
                        return []
                    break

        head = 0
        while conflict_cid is None and head < len(trail):
            falsified = -trail[head]
            head += 1
            wlist = watches[falsified]
            i = 0
            k = 0
            n = len(wlist)
            while i < n:
                cid = wlist[i]
                i += 1
                if not active.get(cid, False):
                    continue
                c = db[cid]
                if c[0] == falsified:
                    c[0], c[1] = c[1], c[0]
                first = c[0]
                fv = val[first] if first > 0 else -val[-first]
                if fv == 1:
                    wlist[k] = cid
                    k += 1
                    continue
                moved = False
                for j in range(2, len(c)):
                    lit = c[j]
                    lv = val[lit] if lit > 0 else -val[-lit]
                    if lv != -1:
                        c[1], c[j] = lit, c[1]
                        watches[lit].append(cid)
                        moved = True
                        break
                if moved:
                    continue
                wlist[k] = cid
                k += 1
                ok, _ = assign(first, cid)
                if not ok:
                    wlist[k:] = wlist[i:]
                    conflict_cid = cid
                    conflict_var = abs(first)
                    break
            else:
                del wlist[k:]

        if conflict_cid is None:
            return None

        # Trace exact dependency chain backward from the conflict clause!
        needed_vars: set[int] = set()
        if conflict_var is not None and reason[conflict_var] > 0:
            needed_vars.add(conflict_var)
        for lit in db[conflict_cid]:
            v = abs(lit)
            if reason[v] > 0:
                needed_vars.add(v)

        # Walk trail in reverse to collect every antecedent needed to derive conflict_cid
        used_cids_rev: list[int] = [conflict_cid]
        used_set: set[int] = {conflict_cid}
        for lit in reversed(trail):
            v = abs(lit)
            if v in needed_vars:
                rcid = reason[v]
                if rcid > 0:
                    if rcid not in used_set:
                        used_set.add(rcid)
                        used_cids_rev.append(rcid)
                    for clit in db[rcid]:
                        cv = abs(clit)
                        if cv != v and reason[cv] > 0:
                            needed_vars.add(cv)

        used_cids_rev.reverse()
        return used_cids_rev

    derived_empty_cid: int | None = empty_cid
    if derived_empty_cid is not None:
        raw_adds.append((next_cid, [], [derived_empty_cid]))
        derived_empty_cid = next_cid
        next_cid += 1
    else:
        for step_idx, (kind, lits) in enumerate(rup_steps, 1):
            if kind == "d":
                c = _clean_clause(lits)
                if c:
                    cids = by_key.get(tuple(sorted(c)))
                    if cids:
                        active[cids.pop()] = False
                continue
            cleaned = _clean_clause(lits)
            if cleaned is None:
                continue  # skip tautologies
            hints = derive_hints(cleaned)
            if hints is None:
                raise ValueError(f"RUP step {step_idx} failed propagation: {lits}")
            cid = next_cid
            next_cid += 1
            raw_adds.append((cid, cleaned, hints))
            register(cid, cleaned)
            if not cleaned:
                derived_empty_cid = cid
                break

    if derived_empty_cid is None:
        raise ValueError("RUP proof did not derive empty clause 0")

    # Backward trimming: keep ONLY derived clauses reachable from derived_empty_cid!
    if trim:
        by_cid = {cid: (lits, hints) for cid, lits, hints in raw_adds}
        needed: set[int] = {derived_empty_cid}
        stack = [derived_empty_cid]
        while stack:
            cur = stack.pop()
            if cur in by_cid:
                _, hints = by_cid[cur]
                for h in hints:
                    if h not in needed:
                        needed.add(h)
                        if h > n_orig:
                            stack.append(h)
        kept_adds = [(cid, lits, hints) for cid, lits, hints in raw_adds if cid in needed]
    else:
        kept_adds = raw_adds

    # Renumber kept derived clauses densely starting at n_orig + 1
    remap: dict[int, int] = {i: i for i in range(1, n_orig + 1)}
    renumbered: list[tuple[int, list[int], list[int]]] = []
    cur_id = n_orig + 1
    for old_cid, lits, hints in kept_adds:
        new_hints = [remap[h] for h in hints]
        remap[old_cid] = cur_id
        renumbered.append((cur_id, lits, new_hints))
        cur_id += 1

    # Compute last-use step for each clause ID to emit clean LRAT deletion hints
    last_use: dict[int, int] = {}
    for pos, (_, _, hints) in enumerate(renumbered):
        for h in hints:
            last_use[h] = pos
    # Unused original clauses can be deleted immediately before the first step (optional; keep clean)
    dels_after: dict[int, list[int]] = {}
    for cid, pos in last_use.items():
        if pos < len(renumbered) - 1:
            dels_after.setdefault(pos, []).append(cid)

    lrat_steps: list[tuple] = []
    for pos, (cid, lits, hints) in enumerate(renumbered):
        lrat_steps.append(("a", cid, lits, hints))
        to_del = sorted(dels_after.get(pos, ()))
        if to_del:
            lrat_steps.append(("d", cid, to_del))

    stats = {
        "n_vars": n_vars,
        "orig_clauses": n_orig,
        "rup_adds": len(raw_adds),
        "lrat_adds": len(renumbered),
        "lrat_dels": sum(len(s[2]) for s in lrat_steps if s[0] == "d"),
        "trimmed_ratio": (len(raw_adds) / len(renumbered)) if renumbered else 1.0,
    }
    return lrat_steps, stats


def format_lrat(steps: list[tuple]) -> str:
    """Serialize LRAT steps to standard LF-terminated ASCII LRAT."""
    lines: list[str] = []
    for step in steps:
        if step[0] == "a":
            _, cid, lits, hints = step
            l_part = " ".join(str(x) for x in lits)
            h_part = " ".join(str(x) for x in hints)
            if l_part and h_part:
                lines.append(f"{cid} {l_part} 0 {h_part} 0")
            elif l_part:
                lines.append(f"{cid} {l_part} 0 0")
            elif h_part:
                lines.append(f"{cid} 0 {h_part} 0")
            else:
                lines.append(f"{cid} 0 0")
        elif step[0] == "d":
            _, anchor, del_cids = step
            d_part = " ".join(str(x) for x in del_cids)
            lines.append(f"{anchor} d {d_part} 0")
        else:
            raise ValueError(f"unknown LRAT step kind: {step!r}")
    return "\n".join(lines) + "\n"


def parse_lrat(lrat_text: str, n_vars: int) -> list[tuple]:
    """Parse standard ASCII LRAT text into `[('a', cid, lits, hints) | ('d', anchor, dels)]`."""
    steps: list[tuple] = []
    for lineno, raw in enumerate(lrat_text.splitlines(), 1):
        line = raw.strip()
        if not line or line.startswith("c"):
            continue
        toks = line.split()
        if len(toks) < 3:
            raise ValueError(f"LRAT line {lineno}: too few tokens: {line!r}")
        cid = int(toks[0])
        if cid <= 0:
            raise ValueError(f"LRAT line {lineno}: non-positive clause ID {cid}")
        if toks[1] == "d":
            if toks[-1] != "0":
                raise ValueError(f"LRAT line {lineno}: deletion missing trailing 0")
            dels = [int(t) for t in toks[2:-1]]
            if any(d <= 0 for d in dels):
                raise ValueError(f"LRAT line {lineno}: invalid deleted clause ID")
            steps.append(("d", cid, dels))
            continue
        # Addition: <cid> <lits...> 0 <hints...> 0
        nums = [int(t) for t in toks[1:]]
        try:
            z1 = nums.index(0)
        except ValueError as exc:
            raise ValueError(f"LRAT line {lineno}: missing first 0 delimiter") from exc
        if nums[-1] != 0:
            raise ValueError(f"LRAT line {lineno}: missing trailing 0")
        lits = nums[:z1]
        hints = nums[z1 + 1 : -1]
        if any(0 == x or abs(x) > n_vars for x in lits):
            raise ValueError(f"LRAT line {lineno}: literal out of range 1..{n_vars}")
        if any(h <= 0 for h in hints):
            raise ValueError(f"LRAT line {lineno}: non-positive hint ID (RAT negative hints unsupported)")
        steps.append(("a", cid, lits, hints))
    return steps


def verify_lrat(cnf_text: str, lrat_text: str) -> tuple[bool, dict]:
    """Independent, zero-shared-state pure-Python LRAT proof verifier."""
    info = {
        "cnf_sha256": sha256_lf(cnf_text),
        "lrat_sha256": sha256_lf(lrat_text),
        "n_vars": 0,
        "orig_clauses": 0,
        "added": 0,
        "deleted": 0,
        "derived_empty": False,
        "error": None,
    }
    try:
        n_vars, orig = parse_dimacs(cnf_text)
        steps = parse_lrat(lrat_text, n_vars)
    except ValueError as exc:
        info["error"] = str(exc)
        return False, info

    info["n_vars"] = n_vars
    info["orig_clauses"] = len(orig)
    active: dict[int, list[int]] = {i: list(cl) for i, cl in enumerate(orig, 1)}
    max_cid = len(orig)

    for step_idx, step in enumerate(steps, 1):
        if step[0] == "d":
            _, _, dels = step
            for dcid in dels:
                if dcid not in active:
                    info["error"] = f"step {step_idx}: deletion of unknown/inactive clause {dcid}"
                    return False, info
                del active[dcid]
                info["deleted"] += 1
            continue

        _, cid, lits, hints = step
        if cid <= max_cid or cid in active:
            info["error"] = f"step {step_idx}: clause ID {cid} not strictly increasing (max={max_cid})"
            return False, info

        # Assume negation of candidate clause `lits`
        val: dict[int, int] = {}
        contradicted = False
        for lit in lits:
            v = abs(lit)
            s = -1 if lit > 0 else 1  # assign -lit = True
            prev = val.get(v, 0)
            if prev == -s:
                contradicted = True  # tautological clause
                break
            val[v] = s

        if not contradicted:
            for hcid in hints:
                cl = active.get(hcid)
                if cl is None:
                    info["error"] = f"step {step_idx} (cid {cid}): hint {hcid} is inactive or unknown"
                    return False, info
                unassigned: int | None = None
                satisfied = False
                multi_open = False
                for lit in cl:
                    v = abs(lit)
                    s = 1 if lit > 0 else -1
                    cur = val.get(v, 0)
                    if cur == s:
                        satisfied = True
                        break
                    if cur == 0:
                        if unassigned is None:
                            unassigned = lit
                        elif unassigned != lit:
                            multi_open = True
                            break
                if satisfied:
                    info["error"] = f"step {step_idx} (cid {cid}): hint {hcid} already satisfied"
                    return False, info
                if multi_open:
                    info["error"] = f"step {step_idx} (cid {cid}): hint {hcid} has >=2 open literals (not unit)"
                    return False, info
                if unassigned is None:
                    contradicted = True
                    break
                val[abs(unassigned)] = 1 if unassigned > 0 else -1

        if not contradicted:
            info["error"] = f"step {step_idx} (cid {cid}): hints did not produce a conflict"
            return False, info

        active[cid] = list(lits)
        max_cid = cid
        info["added"] += 1
        if not lits:
            info["derived_empty"] = True
            return True, info

    info["error"] = "LRAT proof terminated without deriving empty clause 0"
    return False, info


def export_lean_lrat(name: str, orig_clauses: list[list[int]], lrat_steps: list[tuple]) -> str:
    """Render `(orig_clauses, lrat_steps)` as Lean 4 definitions for `LratSoundness.checkLrat`."""
    f_items = [
        f"({idx}, [{', '.join(str(x) for x in cl)}])"
        for idx, cl in enumerate(orig_clauses, 1)
    ]
    p_items = []
    for step in lrat_steps:
        if step[0] == "a":
            _, cid, lits, hints = step
            ls = ", ".join(str(x) for x in lits)
            hs = ", ".join(str(x) for x in hints)
            p_items.append(f".add {cid} [{ls}] [{hs}]")
        elif step[0] == "d":
            _, _, dels = step
            ds = ", ".join(str(x) for x in dels)
            p_items.append(f".del [{ds}]")
    lines = [
        f"def {name}_formula : Formula := [",
        "  " + ",\n  ".join(f_items),
        "]",
        "",
        f"def {name}_proof : Proof := [",
        "  " + ",\n  ".join(p_items),
        "]",
        "",
        f"theorem {name}_unsat : Unsat {name}_formula :=",
        f"  lrat_unsat_sound {name}_formula {name}_proof (by decide)",
    ]
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cnf", type=Path, help="Input DIMACS CNF file")
    parser.add_argument("--rup", type=Path, help="Input ASCII RUP proof to compile to LRAT")
    parser.add_argument("--lrat", type=Path, help="Input ASCII LRAT proof to verify directly")
    parser.add_argument("--out", type=Path, help="Write compiled LRAT proof to this path")
    parser.add_argument("--no-trim", action="store_true", help="Disable backward clause trimming")
    args = parser.parse_args(argv)

    if args.cnf and args.lrat:
        ok, info = verify_lrat(
            args.cnf.read_text(encoding="utf-8"),
            args.lrat.read_text(encoding="utf-8"),
        )
        print(("VERIFIED LRAT" if ok else f"REJECTED: {info['error']}"), info)
        return 0 if ok else 1

    if args.cnf and args.rup:
        cnf_text = args.cnf.read_text(encoding="utf-8")
        n_vars, clauses = parse_dimacs(cnf_text)
        rup_steps = parse_rup_steps(args.rup.read_text(encoding="utf-8"), n_vars)
        steps, stats = rup_to_lrat(n_vars, clauses, rup_steps, trim=not args.no_trim)
        lrat_text = format_lrat(steps)
        if args.out:
            args.out.write_text(lrat_text, encoding="utf-8", newline="\n")
        ok, vinfo = verify_lrat(cnf_text, lrat_text)
        if not ok:
            print(f"INTERNAL ERROR: compiled LRAT rejected: {vinfo['error']}", file=sys.stderr)
            return 1
        print(
            f"COMPILED & VERIFIED LRAT: rup_adds={stats['rup_adds']} -> "
            f"lrat_adds={stats['lrat_adds']} (trim={stats['trimmed_ratio']:.2f}x), "
            f"dels={stats['lrat_dels']}, sha256={vinfo['lrat_sha256'][:16]}..."
        )
        return 0

    parser.print_help()
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
