#!/usr/bin/env python3
"""
Corecursive Claim-Graph Deduplication Engine for Erdős Problem #142 (DEDUPE.md §9 / PROGRAMS.md P14).

Standard-library only. Implements the ten passes over the typed claim graph:
  1. ingest        (FINDINGS.tsv, BOUND_ZOO.csv, seats/CONFLICTS.tsv, seat reports, 54/202 lattice)
  2. normalize     (conventions, quantifiers, log bases, d>0 vs d!=0)
  3. fingerprint   (canonical SHA-256 merge key; never merges distinct constraints/witnesses)
  4. subsumes      (strength lattice: relative > multiplicative > constant > exponent)
  5. conflict      (retains both sides; never erases disagreement)
  6. scc           (Tarjan SCC cycle taxonomy: definitional / corecursive / vicious / benign + trivial-fill gauge check)
  7. stratify      (object / construction / asymptotic / meta; reflection audit)
  8. fixed_point   (least closure of direct evidence and definitions under support)
  9. self_audit    (zones x seats coverage matrix + schema-violation audit + empty cells)
 10. re_dedupe     (idempotence verification: dedupe(dedupe(C)) == dedupe(C))

Writes `lab/out/dedupe.json` and `lab/out/coverage.csv`.
"""
from __future__ import annotations

import csv
from collections import Counter
import hashlib
import json
import re
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Dict, Iterable, List, Optional, Sequence, Set, Tuple

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "lab" / "out"

VALID_CLASSES: Set[str] = {
    "bug", "error", "issue", "problem", "concern",
    "dilemma", "conflict", "gap", "hole", "blindspot",
}

VALID_LABELS: Set[str] = {
    "verified", "proof-checked", "paper-only", "computer-assisted",
    "conjecture", "speculation", "reported", "derived", "unverified",
    "retracted",
}

VALID_STATUSES: Set[str] = {"open", "fixed", "accepted", "refuted", "unknown"}

STRENGTH_RANK: Dict[str, int] = {
    "exponent": 1,
    "constant": 2,
    "multiplicative": 3,
    "relative": 4,
}

STRATUM_RANK: Dict[str, int] = {
    "object": 0,
    "construction": 1,
    "asymptotic": 2,
    "meta": 3,
}

TWENTY_ZONES: List[str] = [
    "Everything", "Anything", "All", "Nothing", "Opposite",
    "Distorted", "Weird", "Unknown", "Bizarre", "Strange",
    "Insane", "Psycho", "Creepy", "Unusual", "Uncanny Valley",
    "Nonsense", "Illogical", "Irrational", "Unreasonable", "Meta",
]


@dataclass
class Claim:
    id: str
    seat: str
    zone: str
    cls: str
    statement: str
    quantifiers: str = "unspecified"
    conditions: str = "unspecified"
    proof_status: str = "unverified"
    evidence: List[str] = field(default_factory=list)
    confidence: float = 0.5
    supports: List[str] = field(default_factory=list)
    contradicts: List[str] = field(default_factory=list)
    dual_of: Optional[str] = None
    subsumes: List[str] = field(default_factory=list)
    status: str = "open"
    # Merge-key metadata (DEDUPE.md §7)
    host_group: str = "Z"
    length_regime: str = "k=3"
    forbidden_steps: str = "all"
    normalization: str = "natural"
    error_guarantee: str = "unspecified"
    comparison_target: str = ""
    bound_direction: str = ""
    witness_dep: str = "general"
    # Derived graph metadata
    cycle_hint: str = ""
    formula_class_guarded: bool = True
    stratum: str = ""
    fingerprint_hash: str = ""
    merged_from: List[str] = field(default_factory=list)
    lattice_state: str = "unknown"
    schema_errors: List[str] = field(default_factory=list)


# ---------------------------------------------------------------------------
# Pass 2: Normalize
# ---------------------------------------------------------------------------
def normalize_text(text: str) -> str:
    s = text.strip()
    s = s.replace("\u2212", "-").replace("\u2013", "-").replace("\u2014", "-")
    s = s.replace("\u2264", "<=").replace("\u2265", ">=").replace("\u2260", "!=")
    s = s.replace("\u2192", "->").replace("\u21d2", "=>").replace("\u2194", "<->")
    s = re.sub(r"r\s*\(\s*([0-9k]+)\s*,\s*N\s*\)", r"r_\1(N)", s)
    s = re.sub(r"\s+", " ", s)
    return s


# Match a named artifact or publication identifier, not an evidence category such as "lab".
SOURCE_REFERENCE = re.compile(
    r"https?://[^\s/]+/\S+|\b10\.\d{4,9}/\S+|\b\d{4}\.\d{4,5}(?:v\d+)?\b"
    r"|\bA\d{6}\b|\b(?:src|test|lean):(?!(?i:general|unknown|unspecified|none|tbd|todo|n/a)\b)[\w./#-]+"
    r"|[\w.-]+(?:/[\w.-]+)*\.(?:lean|md|py|rs|cpp|pdf|jsonl?|tsv|csv|tex|html)\b"
)


def registry_witness(evidence: Sequence[str], row_identity: str) -> str:
    """Require the same complete, specific citation set before sharing witness identity."""
    sources = set()
    for value in evidence:
        source = value.strip()
        code_span = re.fullmatch(r"`([^`]+)`", source)
        if code_span:
            source = code_span.group(1)
        if source:
            sources.add(source)
    if sources and all(SOURCE_REFERENCE.search(source) for source in sources):
        return "sources:" + json.dumps(sorted(sources), ensure_ascii=False, separators=(",", ":"))
    return row_identity


def infer_stratum(c: Claim) -> str:
    if c.stratum in STRATUM_RANK:
        return c.stratum
    low = f"{c.zone} {c.statement} {c.cls}".lower()
    if any(tok in low for tok in ("formal", "lean", "vacuit", "sorry", "formula class", "meta", "self-model", "dedupe", "schema", "axiom", "teorth", "seat", "peer review")):
        return "meta"
    if any(tok in low for tok in ("asymptot", "liminf", "limsup", "exponent", "raghavan", "behrend", "salem", "o-c1", "slow variation", "window", "kıral", "kiral", "green-tao", "lss", "openai")):
        return "asymptotic"
    if any(tok in low for tok in ("cantor", "base-4", "family", "dilate", "witness", "periodic", "automaton", "beta_", "β_", "constraint", "bridge", "sos", "sherali")):
        return "construction"
    return "object"


def normalize_claim(c: Claim) -> Claim:
    out = Claim(**asdict(c))
    out.statement = normalize_text(out.statement)
    out.quantifiers = normalize_text(out.quantifiers)
    out.conditions = normalize_text(out.conditions)
    out.comparison_target = normalize_text(out.comparison_target)
    out.bound_direction = normalize_text(out.bound_direction)
    out.evidence = sorted({e.strip() for e in out.evidence if e and e.strip()})
    if out.witness_dep in {"", "general", "unspecified"}:
        out.witness_dep = registry_witness(out.evidence, "row:" + out.id)
    out.supports = sorted({x.strip() for x in out.supports if x and x.strip()})
    out.contradicts = sorted({x.strip() for x in out.contradicts if x and x.strip()})
    out.subsumes = sorted({x.strip() for x in out.subsumes if x and x.strip()})
    out.merged_from = sorted({x.strip() for x in out.merged_from if x and x.strip()})
    out.stratum = infer_stratum(out)

    errs: List[str] = []
    if out.cls not in VALID_CLASSES:
        errs.append(f"invalid_class:{out.cls}")
    if out.proof_status not in VALID_LABELS:
        errs.append(f"invalid_label:{out.proof_status}")
    if out.status not in VALID_STATUSES:
        errs.append(f"invalid_status:{out.status}")
    if not out.evidence and out.cycle_hint != "definitional":
        errs.append("missing_direct_evidence")
    out.schema_errors = sorted(set(errs))
    return out


# ---------------------------------------------------------------------------
# Pass 3: Fingerprint & Safe Deduplication (DEDUPE.md §7)
# ---------------------------------------------------------------------------
def compute_fingerprint(c: Claim, contested: bool = False) -> str:
    key = {
        "statement": c.statement,
        "quantifiers": c.quantifiers,
        "conditions": c.conditions,
        "status": c.status,
        "proof_status": c.proof_status,
        "formula_class_guarded": c.formula_class_guarded,
        "cycle_hint": c.cycle_hint,
        "contested_id": c.id if contested else None,
        "host_group": c.host_group,
        "length_regime": c.length_regime,
        "forbidden_steps": c.forbidden_steps,
        "normalization": c.normalization,
        "error_guarantee": c.error_guarantee,
        "comparison_target": c.comparison_target,
        "bound_direction": c.bound_direction,
        "witness_dep": c.witness_dep,
    }
    blob = json.dumps(key, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(blob).hexdigest()


def deduplicate_by_fingerprint(claims: Sequence[Claim]) -> Tuple[List[Claim], Dict[str, str]]:
    """Merge exact duplicates on (canonical statement + 6-part merge key). Returns (merged, id_remap)."""
    by_fp: Dict[str, Claim] = {}
    id_remap: Dict[str, str] = {}
    ordered_fps: List[str] = []
    contested = {target for c in claims for target in c.contradicts}
    contested.update(c.id for c in claims if c.contradicts)

    for raw in claims:
        c = normalize_claim(raw)
        fp = compute_fingerprint(c, c.id in contested)
        c.fingerprint_hash = fp
        if fp not in by_fp:
            by_fp[fp] = c
            id_remap[c.id] = c.id
            ordered_fps.append(fp)
        else:
            keep = by_fp[fp]
            id_remap[c.id] = keep.id
            if c.id != keep.id and c.id not in keep.merged_from:
                keep.merged_from = sorted(set(keep.merged_from) | {c.id} | set(c.merged_from))
            keep.evidence = sorted(set(keep.evidence) | set(c.evidence))
            keep.supports = sorted(set(keep.supports) | set(c.supports))
            keep.contradicts = sorted(set(keep.contradicts) | set(c.contradicts))
            keep.subsumes = sorted(set(keep.subsumes) | set(c.subsumes))
            keep.confidence = max(keep.confidence, c.confidence)
            keep.schema_errors = sorted(set(keep.schema_errors) | set(c.schema_errors))

    merged = [by_fp[fp] for fp in ordered_fps]
    # Rewrite edge targets through id_remap
    for c in merged:
        c.supports = sorted({id_remap.get(x, x) for x in c.supports})
        c.contradicts = sorted({id_remap.get(x, x) for x in c.contradicts})
        c.subsumes = sorted({id_remap.get(x, x) for x in c.subsumes if id_remap.get(x, x) != c.id})
        if c.dual_of:
            c.dual_of = id_remap.get(c.dual_of, c.dual_of)
    return merged, id_remap


# ---------------------------------------------------------------------------
# Pass 4: Subsumption (Strength Lattice)
# ---------------------------------------------------------------------------
def infer_subsumptions(claims: Sequence[Claim]) -> List[Tuple[str, str, str]]:
    """
    Detect strength-lattice subsumption edges: relative > multiplicative > constant > exponent
    only for an explicitly shared comparison target, direction and scope.
    Never deletes weaker claims; links stronger -> weaker.
    """
    edges: Set[Tuple[str, str, str]] = set()
    by_id = {c.id: c for c in claims}
    for c in claims:
        for tgt in c.subsumes:
            if tgt in by_id:
                edges.add((c.id, tgt, "explicit"))

    # Group by domain key for automatic strength-lattice links
    groups: Dict[Tuple[str, ...], List[Claim]] = {}
    for c in claims:
        if (c.error_guarantee in STRENGTH_RANK and c.status != "refuted"
                and c.comparison_target not in {"", "unspecified"}
                and c.bound_direction in {"upper", "lower", "two-sided"}
                and c.quantifiers not in {"", "unspecified"} and c.conditions not in {"", "unspecified"}):
            gkey = (c.host_group, c.length_regime, c.forbidden_steps, c.normalization,
                    c.comparison_target, c.bound_direction, c.quantifiers, c.conditions)
            groups.setdefault(gkey, []).append(c)

    for grp in groups.values():
        if len(grp) < 2:
            continue
        for a in grp:
            for b in grp:
                if a.id != b.id and STRENGTH_RANK[a.error_guarantee] > STRENGTH_RANK[b.error_guarantee]:
                    edges.add((a.id, b.id, f"strength_lattice:{a.error_guarantee}>{b.error_guarantee}"))
    return sorted(edges)


# ---------------------------------------------------------------------------
# Pass 5: Conflict Retention
# ---------------------------------------------------------------------------
def collect_conflicts(claims: Sequence[Claim]) -> List[dict]:
    by_id = {c.id: c for c in claims}
    seen: Set[Tuple[str, str]] = set()
    conflicts: List[dict] = []
    for c in claims:
        for other_id in c.contradicts:
            if other_id not in by_id:
                continue
            pair = (min(c.id, other_id), max(c.id, other_id))
            if pair in seen:
                continue
            seen.add(pair)
            a, b = by_id[pair[0]], by_id[pair[1]]
            conflicts.append({
                "claim_a": a.id,
                "claim_b": b.id,
                "status_a": a.status,
                "status_b": b.status,
                "label_a": a.proof_status,
                "label_b": b.proof_status,
                "retained_both": True,
            })
    return sorted(conflicts, key=lambda x: (x["claim_a"], x["claim_b"]))


# ---------------------------------------------------------------------------
# Pass 6: Cycle Detection (Tarjan SCC) & Taxonomy + Gauge / Trivial-Fill Audit
# ---------------------------------------------------------------------------
def tarjan_scc(nodes: Sequence[str], adj: Dict[str, List[str]]) -> List[List[str]]:
    index = 0
    indices: Dict[str, int] = {}
    lowlink: Dict[str, int] = {}
    stack: List[str] = []
    on_stack: Set[str] = set()
    sccs: List[List[str]] = []

    def strongconnect(v: str) -> None:
        nonlocal index
        indices[v] = index
        lowlink[v] = index
        index += 1
        stack.append(v)
        on_stack.add(v)
        for w in adj.get(v, []):
            if w not in indices:
                strongconnect(w)
                lowlink[v] = min(lowlink[v], lowlink[w])
            elif w in on_stack:
                lowlink[v] = min(lowlink[v], indices[w])
        if lowlink[v] == indices[v]:
            comp: List[str] = []
            while True:
                w = stack.pop()
                on_stack.remove(w)
                comp.append(w)
                if w == v:
                    break
            sccs.append(sorted(comp))

    for n in sorted(nodes):
        if n not in indices:
            strongconnect(n)
    return sorted(sccs)


def grounded_support(claims: Sequence[Claim], blocked: Set[str]) -> Tuple[Set[str], int]:
    """A.supports contains the conclusions supported by A. Follow those arrows from seeds."""
    eligible = {c.id: c for c in claims if c.status != "refuted" and c.id not in blocked}
    frontier = {cid for cid, c in eligible.items() if c.evidence or c.cycle_hint == "definitional"}
    grounded = set(frontier)
    rounds = 1
    while frontier:
        descendants = {target for cid in frontier for target in eligible[cid].supports
                       if target in eligible and target not in grounded}
        if not descendants:
            break
        grounded.update(descendants)
        frontier = descendants
        rounds += 1
    return grounded, rounds


def analyze_cycles(claims: Sequence[Claim]) -> List[dict]:
    by_id = {c.id: c for c in claims}
    eligible = {c.id for c in claims if c.status != "refuted"}
    adj = {cid: [s for s in by_id[cid].supports if s in eligible] for cid in eligible}
    sccs = tarjan_scc(sorted(eligible), adj)
    results: List[dict] = []
    blocked: Set[str] = set()

    for comp in sccs:
        is_cycle = len(comp) > 1 or (len(comp) == 1 and comp[0] in adj.get(comp[0], []))
        if not is_cycle:
            continue
        hints = {by_id[nid].cycle_hint for nid in comp if by_id[nid].cycle_hint}
        has_external_evidence = any(bool(by_id[nid].evidence) for nid in comp)
        unguarded_corec = any(not by_id[nid].formula_class_guarded for nid in comp)

        if "corecursive" in hints or any("answer" in by_id[nid].statement.lower() and "sorry" in by_id[nid].statement.lower() for nid in comp):
            ctype = "corecursive"
            action = "TRIVIAL_FILL_ZERO_MODE_BLOCKED:requires_inductive_formula_class" if unguarded_corec else "gauge_fixed_by_formula_class"
            if unguarded_corec:
                blocked.update(comp)
        elif "definitional" in hints:
            ctype = "definitional"
            action = "keep_no_external_evidence_required"
        elif has_external_evidence:
            ctype = "benign"
            action = "keep_externally_grounded"
        else:
            ctype = "vicious"
            action = "FLAG_VICIOUS:no_external_evidence_path"

        results.append({
            "nodes": comp,
            "size": len(comp),
            "cycle_type": ctype,
            "has_external_evidence": has_external_evidence,
            "trivial_fill_alert": (ctype == "corecursive" and unguarded_corec),
            "action": action,
        })
    # An ordinary cycle can have a rooted incoming support path even if none
    # of its members has a direct citation. Unguarded cycles cannot relay it.
    grounded, _ = grounded_support(claims, blocked)
    for cycle in results:
        cycle["has_grounded_support_path"] = any(n in grounded for n in cycle["nodes"])
        if cycle["cycle_type"] == "vicious" and cycle["has_grounded_support_path"]:
            cycle.update(cycle_type="benign", action="keep_grounded_by_support_path")
    return results


# ---------------------------------------------------------------------------
# Pass 7: Stratification Audit
# ---------------------------------------------------------------------------
def audit_stratification(claims: Sequence[Claim]) -> dict:
    by_id = {c.id: c for c in claims}
    counts = {s: 0 for s in STRATUM_RANK}
    reflections: List[dict] = []
    for c in claims:
        counts[c.stratum] = counts.get(c.stratum, 0) + 1
        for tgt in c.supports:
            if tgt in by_id:
                r_src = STRATUM_RANK[c.stratum]
                r_tgt = STRATUM_RANK[by_id[tgt].stratum]
                if r_src > r_tgt:
                    reflections.append({"from": c.id, "from_stratum": c.stratum, "to": tgt, "to_stratum": by_id[tgt].stratum})
    return {"counts": counts, "reflection_edges": reflections}


# ---------------------------------------------------------------------------
# Pass 8: Reachability from evidence, with a separate conflict layer.
# ---------------------------------------------------------------------------
def compute_fixed_point(claims: Sequence[Claim], cycles: Sequence[dict]) -> dict:
    """
    Least grounded closure from direct evidence and definitions. Claims may
    record alternative grounds. One surviving support path suffices, and
    blocked vertices cannot relay evidence. Citations are source metadata.
    """
    vicious_nodes: Set[str] = set()
    trivial_fill_nodes: Set[str] = set()
    for cyc in cycles:
        if cyc["cycle_type"] == "vicious":
            vicious_nodes.update(cyc["nodes"])
        if cyc["trivial_fill_alert"]:
            trivial_fill_nodes.update(cyc["nodes"])

    by_id = {c.id: c for c in claims}
    in_set, iterations = grounded_support(claims, vicious_nodes | trivial_fill_nodes)

    # Assign 4-valued product lattice states {in, out, unknown, conflict}
    counts = {"in": 0, "out": 0, "unknown": 0, "conflict": 0}
    for c in claims:
        if c.status == "refuted" or c.id in vicious_nodes or c.id in trivial_fill_nodes:
            c.lattice_state = "out"
        elif any(other in by_id and other in in_set for other in c.contradicts) and c.id in in_set:
            c.lattice_state = "conflict"
        elif c.id in in_set:
            c.lattice_state = "in"
        else:
            c.lattice_state = "unknown"
        counts[c.lattice_state] += 1

    return {
        "iterations": iterations,
        "lattice_counts": counts,
        "in_ids": sorted(c.id for c in claims if c.lattice_state == "in"),
        "conflict_ids": sorted(c.id for c in claims if c.lattice_state == "conflict"),
        "out_ids": sorted(c.id for c in claims if c.lattice_state == "out"),
        "unknown_ids": sorted(c.id for c in claims if c.lattice_state == "unknown"),
    }


# ---------------------------------------------------------------------------
# Pass 9: Self-Audit Coverage Matrix & 54/202 Lattice Demo
# ---------------------------------------------------------------------------
def build_coverage_matrix(claims: Sequence[Claim]) -> Tuple[List[str], List[dict]]:
    seats = sorted({c.seat for c in claims})
    zones = sorted(set(TWENTY_ZONES) | {c.zone for c in claims if c.zone})
    rows: List[dict] = []
    for z in zones:
        row: dict = {"zone": z}
        total = 0
        for s in seats:
            cnt = sum(1 for c in claims if c.zone == z and c.seat == s)
            row[s] = cnt
            total += cnt
        row["total"] = total
        rows.append(row)
    return seats, rows


def run_54_202_demo(constraint_cores_path: Path) -> dict:
    """Demonstrate naive value-only merge vs 6-key corecursive merge on the 54/202 lattice."""
    data = json.loads(constraint_cores_path.read_text(encoding="utf-8"))
    raw_min = data["minimal_upper_bound_families"]
    raw_max = data["maximal_higher_density_families"]
    min_suff = [f["steps"] if isinstance(f, dict) and "steps" in f else (f["family"] if isinstance(f, dict) and "family" in f else f) for f in raw_min]
    max_insuff = [f["steps"] if isinstance(f, dict) and "steps" in f else (f["family"] if isinstance(f, dict) and "family" in f else f) for f in raw_max]

    lattice_claims: List[Claim] = []
    for idx, fam in enumerate(min_suff, 1):
        fam_str = ",".join(str(x) for x in fam)
        dual = None
        if fam == [1, 2, 3, 4]:
            dual = "L_MIN_02"
        elif fam == [2, 4, 6, 8]:
            dual = "L_MIN_01"
        lattice_claims.append(Claim(
            id=f"L_MIN_{idx:02d}",
            seat="Astra",
            zone="Weird",
            cls="gap",
            statement="beta_3(S) = 4/9 (minimal sufficient constraint family)",
            proof_status="verified",
            evidence=["erdos142-codex-computation/constraint_cores.json"],
            status="accepted",
            dual_of=dual,
            host_group="Z",
            length_regime="k=3",
            forbidden_steps=f"{{{fam_str}}}",
            normalization="density",
            error_guarantee="exact",
            witness_dep=f"core:{fam_str}",
        ))
    for idx, fam in enumerate(max_insuff, 1):
        fam_str = ",".join(str(x) for x in fam)
        lattice_claims.append(Claim(
            id=f"L_MAX_{idx:02d}",
            seat="Astra",
            zone="Weird",
            cls="gap",
            statement="beta_3(S) > 4/9 (maximal insufficient constraint family)",
            proof_status="verified",
            evidence=["erdos142-codex-computation/constraint_cores.json"],
            status="accepted",
            host_group="Z",
            length_regime="k=3",
            forbidden_steps=f"{{{fam_str}}}",
            normalization="density",
            error_guarantee="strict_inequality",
            witness_dep=f"boundary:{fam_str}",
        ))

    # Naive value-only merge collapses all 13 minimal sufficient families into 1!
    naive_keys = {c.statement for c in lattice_claims if c.id.startswith("L_MIN_")}
    merged, _ = deduplicate_by_fingerprint(lattice_claims)
    kept_min = [c for c in merged if c.id.startswith("L_MIN_")]
    kept_max = [c for c in merged if c.id.startswith("L_MAX_")]
    dilate_links = [(c.id, c.dual_of, c.forbidden_steps) for c in kept_min if c.dual_of]
    return {
        "input_minimal_sufficient": len(min_suff),
        "input_maximal_insufficient": len(max_insuff),
        "naive_value_merge_minimal_count": len(naive_keys),
        "corecursive_6key_minimal_count": len(kept_min),
        "corecursive_6key_maximal_count": len(kept_max),
        "dilate_dual_links": dilate_links,
    }


# ---------------------------------------------------------------------------
# Full 10-pass pipeline (pure function on List[Claim] for idempotence testing!)
# ---------------------------------------------------------------------------
def run_dedupe_pipeline(claims: Sequence[Claim]) -> dict:
    merged, id_remap = deduplicate_by_fingerprint(claims)
    sub_edges = infer_subsumptions(merged)
    conflicts = collect_conflicts(merged)
    cycles = analyze_cycles(merged)
    strat = audit_stratification(merged)
    fp = compute_fixed_point(merged, cycles)
    seats, cov_rows = build_coverage_matrix(merged)

    schema_violations = [
        {"id": c.id, "seat": c.seat, "cls": c.cls, "label": c.proof_status, "errors": c.schema_errors}
        for c in merged if c.schema_errors
    ]

    return {
        "claims": [asdict(c) for c in merged],
        "id_remap": id_remap,
        "counts": {
            "input_claims": len(claims),
            "merged_claims": len(merged),
            "duplicates_merged": len(claims) - len(merged),
            "subsumption_edges": len(sub_edges),
            "conflicts_retained": len(conflicts),
            "cycles_detected": len(cycles),
            "schema_violations": len(schema_violations),
        },
        "subsumptions": [{"stronger": a, "weaker": b, "reason": r} for a, b, r in sub_edges],
        "conflicts": conflicts,
        "cycles": cycles,
        "stratification": strat,
        "fixed_point": fp,
        "schema_violations": schema_violations,
        "coverage_seats": seats,
        "coverage_matrix": cov_rows,
    }


def check_idempotence(claims: Sequence[Claim]) -> Tuple[bool, dict, dict]:
    """Pass 10: verify dedupe(dedupe(C)) == dedupe(C) identically."""
    first = run_dedupe_pipeline(claims)
    re_in = [Claim(**row) for row in first["claims"]]
    second = run_dedupe_pipeline(re_in)
    ok = (
        json.dumps(first["claims"], sort_keys=True) == json.dumps(second["claims"], sort_keys=True)
        and first["fixed_point"] == second["fixed_point"]
        and first["conflicts"] == second["conflicts"]
        and first["cycles"] == second["cycles"]
        and first["subsumptions"] == second["subsumptions"]
    )
    return ok, first, second


# ---------------------------------------------------------------------------
# Pass 1: Ingest Live Repository Artifacts
# ---------------------------------------------------------------------------
def read_conflict_register(path: Path) -> dict:
    """Retain the authored register independently of ID-to-ID graph edges."""
    with path.open(encoding="utf-8-sig", newline="") as stream:
        reader = csv.DictReader(stream, delimiter="\t")
        columns = reader.fieldnames or []
        if not {"id", "status"} <= set(columns) or len(set(columns)) != len(columns):
            raise ValueError(f"invalid conflict-register header in {path}")
        rows = list(reader)
    if any(None in row or None in row.values() for row in rows):
        raise ValueError(f"wrong number of conflict-register fields in {path}")
    return {"columns": columns, "rows": rows, "status_counts": dict(Counter(row["status"] for row in rows))}


def ingest_repo_claims() -> Tuple[List[Claim], List[dict]]:
    claims: List[Claim] = []
    bound_zoo_violations: List[dict] = []
    # A bounded-step interval theorem needs its domain in the claim fingerprint.
    finding_scopes = {
        "CDXPL19": dict(forbidden_steps="1..D", quantifiers="for all q and D",
                        conditions="q a nonnegative integer, 19 <= D <= 26, n = 27q + 14"),
    }

    # 1. FINDINGS.tsv. The AS and GR prefixes retain the originating seat.
    findings_path = ROOT / "FINDINGS.tsv"
    if findings_path.exists():
        with findings_path.open("r", encoding="utf-8", newline="") as fh:
            reader = csv.DictReader(fh, delimiter="\t")
            for row in reader:
                cid = (row.get("id") or "").strip()
                if not cid:
                    continue
                ev = [e.strip() for e in (row.get("evidence") or "").split(";") if e.strip()]
                claims.append(Claim(
                    id=cid,
                    seat={
                        "AS": "Astra", "ASPB": "Astra", "ADL": "Astra", "AML": "Astra",
                        "AAR": "Astra", "ASA": "Astra", "APS": "Astra", "GR": "Grok",
                        "MC": "MCode", "MCGA": "MCode", "CDXPL": "Codex",
                        "SA3A14": "Codex", "UD34F": "Codex", "DSC": "Codex", "EC25F": "Codex", "SAT20F": "Codex", "R7F": "Codex", "P9F": "Codex", "ET16F": "Codex", "A16F": "Codex", "SP46F": "Codex", "SP35F": "Codex", "SP42F": "Codex", "SP43F": "Codex", "ES26F": "Codex", "EX26F": "Codex", "DF17F": "Codex", "TRI142F": "Codex", "MARG6F": "Codex", "ND69F": "Codex", "P11F": "Codex", "SCSTF": "Codex",
                    }.get(cid.rstrip("0123456789"), "GLM"),
                    zone=(row.get("zone") or "Meta").strip(),
                    cls=(row.get("class") or "").strip(),
                    statement=(row.get("finding") or "").strip(),
                    proof_status=(row.get("label") or "").strip(),
                    evidence=ev,
                    status=(row.get("status") or "open").strip(),
                    witness_dep=registry_witness(ev, f"FINDINGS:{cid}"),
                    **finding_scopes.get(cid, {}),
                ))

    # 2. seats/opus-report.md (Fable/Opus markdown table)
    opus_rep = ROOT / "seats" / "opus-report.md"
    if opus_rep.exists():
        # GR83 preserves the author's class and evidence label in a keyed errata table.
        # A later change to either field invalidates the historical mapping for that row.
        class_errata = {}
        errata_path = ROOT / "lab" / "opus-class-errata.tsv"
        if errata_path.is_file():
            with errata_path.open(encoding="utf-8", newline="") as corrections:
                for row in csv.DictReader((line for line in corrections if not line.startswith("#")), delimiter="\t"):
                    key = row["id"], row["authored_class"], row["authored_label"]
                    if key in class_errata or row["graph_class"] not in VALID_CLASSES or not row["reason"]:
                        raise ValueError(f"Invalid Opus class correction for {row['id']}")
                    class_errata[key] = row["graph_class"]
        for line in opus_rep.read_text(encoding="utf-8").splitlines():
            if not line.startswith("| FO"):
                continue
            parts = [p.strip() for p in line.strip("|").split("|")]
            if len(parts) < 6:
                continue
            cid, cls, finding, ev_s, _nxt, lbl = parts[:6]
            evidence = [e.strip() for e in ev_s.split(";") if e.strip() not in {"", "—"}]
            claims.append(Claim(
                id=cid,
                seat="Fable/Opus",
                zone="Meta" if "Lean" in finding or "142.lean" in ev_s else "Everything",
                cls=class_errata.get((cid, cls, lbl), cls),
                statement=finding,
                proof_status=lbl,
                evidence=evidence,
                status="open",
                witness_dep=registry_witness(evidence, f"OPUS:{cid}"),
            ))

    # 3. BOUND_ZOO.csv schema + math audit
    bz_path = ROOT / "BOUND_ZOO.csv"
    if bz_path.exists():
        with bz_path.open("r", encoding="utf-8", newline="") as fh:
            for row in csv.DictReader(fh):
                bid = (row.get("id") or "").strip()
                lbl = (row.get("label") or "").strip()
                bnd = (row.get("bound") or row.get("shape") or "").strip()
                errs = []
                if lbl not in VALID_LABELS:
                    errs.append(f"invalid_label:{lbl}")
                if bid == "B028" and "r_3/r_4" in bnd:
                    errs.append("math_error:B028_states_r3_over_r4_instead_of_r_j_over_r_j_plus_1")
                if errs:
                    bound_zoo_violations.append({"id": bid, "label": lbl, "bound": bnd, "errors": errs})

    # 4. Neon 4 Wave 1 + Wave 2 headline claims (explicit conflicts & corecursive gauge nodes)
    neon_claims = [
        Claim(
            id="N01", seat="Neon", zone="Distorted", cls="gap",
            statement="beta_3(19..26) = 8/27 exact (14,273,328 vertices, 19,925,242 edges, period 27, first_prog_step=27), dual-certified by independent backward/forward zero-float Rust Bellman-Ford verifiers; closes Empty Cell #2",
            proof_status="computer-assisted",
            evidence=["neon4-dossier/lab/results/beta_exact_rust.jsonl", "neon4-dossier/lab/results/verify_beta_independent.log"],
            status="fixed", host_group="Z", length_regime="k=3", forbidden_steps="D=19..26",
            normalization="density", error_guarantee="exact", witness_dep="word:000001011010001000010000011",
        ),
        Claim(
            id="N02", seat="Neon", zone="Distorted", cls="gap",
            statement="beta_4(7..10) = 6/11 (period 11, first_prog_step=11), beta_5(6) = 11/17 (period 34, 7.316M states), beta_6(1..4) = 5/6, 4/5, 4/5, 4/5 dual-certified",
            proof_status="computer-assisted",
            evidence=["neon4-dossier/lab/results/beta_exact_rust.jsonl", "neon4-dossier/lab/results/verify_beta_independent.log"],
            status="fixed", host_group="Z", length_regime="k=4..6", forbidden_steps="D_extended",
            normalization="density", error_guarantee="exact", witness_dep="beta_exact_rust",
        ),
        Claim(
            id="N03", seat="Neon", zone="Opposite", cls="gap",
            statement="Opposite Erdos #142 resolved to exact Theta(sqrt(N)) for all N >= 1 in zero-Mathlib Lean 4.35.0: sqrt(2N/3) <= s_3(N) <= 2*sqrt(N), and s_3(4^t) <= 2^t via shifted base-4 Cantor set Q_t (exact hits s_3(4^t)=2^t and jumps at 4^t+1 verified through N=65; monotone on 1..65)",
            proof_status="proof-checked",
            evidence=["neon4-dossier/lean/Neon4Erdos142/Base4Saturation.lean", "neon4-dossier/lab/results/saturation_s3_1_65.jsonl"],
            status="fixed", host_group="Z", length_regime="k=3", forbidden_steps="all",
            normalization="size", error_guarantee="constant", witness_dep="lean:opposite_erdos_142_theta_sqrt_all_N",
        ),
        Claim(
            id="N04", seat="Neon", zone="Creepy", cls="gap",
            statement="Exact 3-AP-free entropy I_3(N) computed through N=52 (I_3(52)=1,278,115,032; 32/32 match vs lab/out; 0/52 log-concavity failures; peak log2(I_3)/r_3 = 1.8352 at N=50); exact state identity V(3,D) = I_3(2D) verified D=1..19",
            proof_status="computer-assisted",
            evidence=["neon4-dossier/lab/results/entropy_I3_1_52.jsonl", "neon4-dossier/lab/results/probe_wave2_flows.json"],
            status="accepted", host_group="Z", length_regime="k=3", forbidden_steps="all",
            normalization="base2_entropy", error_guarantee="exact", witness_dep="entropy_sat_rust",
        ),
        Claim(
            id="N05", seat="Neon", zone="Uncanny Valley", cls="error",
            statement="Refutation of Opus FO12 and GLM HYPOTHESES.md/lab/analysis.py: true limsup of Salem-Spencer S(N)/N^{log_3 2} is 2^{log_3 2} = 1.54856265 at N=(3^{t+1}+1)/2 (not 2^{1-log_3 2} = 1.29152023 at 2*3^t, a 16.60% understatement), and subsequential limits form the full continuum [1, 2^{log_3 2}]",
            proof_status="verified",
            evidence=["neon4-dossier/lab/results/probe_behrend_horizon.json", "neon4-dossier/lab/results/probe_wave2_flows.json"],
            contradicts=["FO12"],
            status="accepted", host_group="Z", length_regime="k=3", forbidden_steps="all",
            normalization="cantor_density", error_guarantee="exact", witness_dep="salem_spencer_limsup",
        ),
        Claim(
            id="N06", seat="Neon", zone="Distorted", cls="problem",
            statement="Historical compound N06 asserted exact SA_2(H_3(N)) = 2N/3 for every N. At N=4 an integral AP-free witness already has size 3. The separate Lean moment construction is recorded in AAR3.",
            proof_status="derived",
            evidence=["seats/astra-claim-review.md", "neon4-dossier/lab/results/probe_wave2_flows.json"],
            status="refuted", host_group="Z", length_regime="k=3", forbidden_steps="all",
            normalization="size", error_guarantee="constant", witness_dep="lean:sos2_sa2_blindness_barrier",
        ),
        Claim(
            id="N07", seat="Neon", zone="Illogical", cls="bug",
            statement="Hostile review of FORMALIZATION.md s6 & Astra formalisation: (1) adding axiom erdos_142.answer_pos violates zero-custom-axiom integrity; (2) non-inductive structure FormulaClass remains vacuous (eval:=r); (3) Astra lab/sparse_formal/LocalWindows.lean only checks 4 finite 7/9-site bitmasks and leaves 142.lean unpatched; (4) erdos_142.variants.lower is stale open in 142.lean; (5) OAI vs FC diverge at k in {0,1} (Lean-proved)",
            proof_status="proof-checked",
            evidence=["neon4-dossier/lean/Neon4Erdos142/FormalAudit.lean", "FORMALIZATION.md", "lab/sparse_formal/LocalWindows.lean"],
            status="open", host_group="Z", length_regime="all_k", forbidden_steps="all",
            normalization="formal", error_guarantee="exact", witness_dep="lean:FormalAudit",
        ),
        Claim(
            id="N08", seat="Neon", zone="Distorted", cls="problem",
            statement="Neon checked uniform feasible moments giving full first-round SA >= 4N/7 and its PSD strengthening >= N/2. Its floating-point experiment explored N=3..20. ASA1 gives exact rational LP evidence. At N=7 the two lifted optima both equal 4, refuting the earlier reading of these lower bounds as strict separation for every N.",
            proof_status="proof-checked",
            evidence=["neon4-dossier/lean/Neon4Erdos142/SoSBarrier.lean", "neon4-dossier/lab/results/probe_wave3_full_sa2.json", "seats/astra-full-sa.md"],
            status="accepted", host_group="Z", length_regime="k=3", forbidden_steps="all",
            normalization="size", error_guarantee="constant", witness_dep="lean:sos2_sa2_full_barrier",
        ),
        Claim(
            id="N09", seat="Neon", zone="Opposite", cls="gap",
            statement="Opposite Erdos #142 for k=4: zero-Mathlib Lean 4.35.0 proves universal quadratic lower bound N <= |A|^2 (s_4(N) >= ceil(sqrt(N))) AND infinite shifted base-5 {0,1,2} Cantor upper bound s_4(5^t) <= 3^t = (5^t)^{log_5 3}; exact Rust s_4(1..44) (20/20 match vs Astra AS20, 100% monotone) hits s_4(1)=1, s_4(5)=3, s_4(25)=9 with immediate jumps at 2, 6, 26",
            proof_status="proof-checked",
            evidence=["neon4-dossier/lean/Neon4Erdos142/Base5Saturation4.lean", "neon4-dossier/lab/results/saturation_s4_1_44.jsonl"],
            status="accepted", host_group="Z", length_regime="k=4", forbidden_steps="all",
            normalization="size", error_guarantee="exponent", witness_dep="lean:opposite_erdos_142_k4_pow5_sandwich",
        ),
        Claim(
            id="N10", seat="Neon", zone="Illogical", cls="bug",
            statement="Refutation of GLM lean/Erdos142Patched.lean (P10): zero-Classical.choice Lean 4.35.0 proves 2^(Nat.log2 N) fails PatchedRelOne against N (factor-of-2 sawtooth at 2^{k+1}-1), refuting line 101 ('truncation is harmless'); moreover its Nat grammar {+,-,*,/,^,log2} cannot express any stretched-exponential N exp(-c (log N)^alpha) for alpha in (0,1)",
            proof_status="proof-checked",
            evidence=["neon4-dossier/lean/Neon4Erdos142/PatchedGrammarRefutation.lean", "lean/Erdos142Patched.lean"],
            status="open", host_group="Z", length_regime="all_k", forbidden_steps="all",
            normalization="formal", error_guarantee="exact", witness_dep="lean:nat_log2_truncation_not_harmless",
        ),
        Claim(
            id="N11", seat="Neon", zone="Bizarre", cls="gap",
            statement="Positional k-AP game breakthroughs resolving Grok R41 & R71: independent Rust verification confirms Maker-Breaker k=4 Breaker-first=17 (and pushes k=5 Maker-first > 23 past Grok's N=20 OOM); first exact Avoider-Enforcer k=3 exhibits parity non-monotonicity at N=5->6->7 stabilizing at N=8; first exact Waiter-Client k=3 has threshold N=8 (discard-odd & Waiter-Maker) and parity oscillation 5->6->7 (take-odd)",
            proof_status="computer-assisted",
            evidence=["neon4-dossier/rust/wave3_sat4_games.rs", "neon4-dossier/lab/results/wave3_positional_games.jsonl"],
            status="accepted", host_group="Z", length_regime="k=3..5", forbidden_steps="all",
            normalization="game_threshold", error_guarantee="exact", witness_dep="rust:wave3_sat4_games",
        ),
        Claim(
            id="N12", seat="Neon", zone="Meta", cls="error",
            statement="Wave 3 exhaustive 848-file cross-seat audit: (1) scripts/build_white_paper.py line 66 falsely writes |states(beta_k(D))|=I_k(2D) instead of true universal I_k((k-1)D); (2) lab/out/beta3_D19.json & beta3_D20.json were empty at audit time (since repaired in GR77); (3) opus-dossier/DOSSIER_ROUND3.md commits TRUSTED_BUILD_PLACEHOLDER & APAP_PLACEHOLDER; (4) Grok GR61 falsely asserts no saturation values in repo",
            proof_status="verified",
            evidence=["neon4-dossier/WAVE3_EXHAUSTIVE_FORENSIC_AUDIT.md", "scripts/build_white_paper.py", "opus-dossier/DOSSIER_ROUND3.md"],
            status="open", host_group="Z", length_regime="all_k", forbidden_steps="all",
            normalization="meta", error_guarantee="exact", witness_dep="audit:wave3_848_files",
        ),
        Claim(
            id="N13", seat="Neon", zone="Nonsense", cls="error",
            statement="Wave 4 forensic audit of 3,643-line external transcript (Google_AI_Search_Ideas.txt) refutes 12 mathematical/computational errors: base-2 vs nat-log constant confusion (2.828/2.667 vs 2.3548/2.2200/2.2190), 7-order Behrend crossover inflation (4.7e22 vs 5.56e15), false r_3(100)=30 (OEIS exact 27) & false N~100-123 wall (exact r_3(211)=43), spurious factor d in ripple damping, invalid d/dp(p/2)=0 Lp proof, Klein-bottle N=20 bug & false Cantor self-destruction, 142.lean encoding, AC^0 polarity, forcing vs absoluteness, and missed 1977 literature (Davis-Entringer-Graham-Simmons) on #20",
            proof_status="verified",
            evidence=["neon4-dossier/WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md", "opus-dossier/data/b003002.txt"],
            status="fixed", host_group="Z", length_regime="k=3", forbidden_steps="all",
            normalization="meta", error_guarantee="exact", witness_dep="audit:wave4_transcript_12_errors",
        ),
        Claim(
            id="N14", seat="Neon", zone="Weird", cls="gap",
            statement="Wave 4 zero-Classical.choice Lean 4.35.0 resolutions (TranscriptUnstudiedAudits.lean, 12/12 [propext, Quot.sound]): Holographic Membrane r_3^partial(N) = 4 for ALL N >= 5 (unique {0,1,N-2,N-1} for N >= 8); Simultaneous Midpoint Erosion collapses [0,N) to {0,N-1} in 1 step (T(N)=1) for all N >= 3; Carryless Binary XOR Option B refuted with r_3^xor(N) >= floor(N/2) = Theta(N) (exact Rust hits 17/31=0.5484 at N=31); Monotone Permutations r_k^perm(N)=N for all k >= 3; Parity-Locked r_3^alt(N) >= 2*floor(N/4) = Theta(N)",
            proof_status="proof-checked",
            evidence=["neon4-dossier/lean/Neon4Erdos142/TranscriptUnstudiedAudits.lean", "neon4-dossier/lab/results/wave4_transcript_objects.jsonl"],
            status="fixed", host_group="Z", length_regime="k=3", forbidden_steps="deformed",
            normalization="size", error_guarantee="exact", witness_dep="lean:TranscriptUnstudiedAudits_exact",
        ),
        Claim(
            id="N15", seat="Neon", zone="Strange", cls="gap",
            statement="Wave 4 exact sandwiches & 314-record Rust probes: Klein-bottle r_3(floor(N/2)) <= r_3^KB(N) <= r_3(N) with N=41 Cantor crystal survival (16=16); Braid r_3^Braid(N) <= r_3(floor(N/2))+r_3(ceil(N/2)) = o(N); Prime-Omega r_3^Omega(N) <= (floor(log_2 N)+1)*r_3(N) = o(N) despite 24/34=0.706 pre-asymptotic trap; AM-GM (6/pi^2 - o(1))*r_3(floor(N/2)) <= r_3^{AM-GM}(N) <= r_3(N); Syndetic N <= tau*(|L|+1) refuting O(log N) gaps; 2-color disjoint break at W(3,2)=9; Option D greedy oscillates 0.81x-1.28x vs Cantor through N=5000 with zero Behrend emergence",
            proof_status="proof-checked",
            evidence=["neon4-dossier/lean/Neon4Erdos142/TranscriptUnstudiedAudits.lean", "neon4-dossier/rust/wave4_transcript_probes.rs", "neon4-dossier/lab/results/wave4_transcript_objects.jsonl"],
            status="accepted", host_group="Z", length_regime="k=3", forbidden_steps="deformed",
            normalization="size", error_guarantee="constant", witness_dep="lean:TranscriptUnstudiedAudits_sandwiches",
        ),
        # Explicit corecursive gauge zero-mode loop (answer <-> r) to demonstrate Pass 6 detection
        Claim(
            id="GAUGE_ANSWER", seat="GLM", zone="Meta", cls="hole",
            statement="erdos_142.answer := sorry (unconstrained answer node defined by r_k)",
            proof_status="verified",
            evidence=["FormalConjectures/ErdosProblems/142.lean"],
            supports=["GAUGE_R"],
            cycle_hint="corecursive",
            formula_class_guarded=False,
            stratum="meta",
            witness_dep="gauge:answer",
        ),
        Claim(
            id="GAUGE_R", seat="GLM", zone="Meta", cls="hole",
            statement="theorem erdos_142: r_k ~ erdos_142.answer (tautological when answer := r_k)",
            proof_status="proof-checked",
            evidence=["neon4-dossier/lean/Neon4Erdos142/FormalAudit.lean"],
            supports=["GAUGE_ANSWER"],
            cycle_hint="corecursive",
            formula_class_guarded=False,
            stratum="meta",
            witness_dep="gauge:r",
        ),
    ]
    # Add reciprocal conflict edge on FO12 if present
    for c in claims:
        if c.id == "FO12":
            c.contradicts = sorted(set(c.contradicts) | {"N05"})
    claims.extend(neon_claims)
    return claims, bound_zoo_violations


def main() -> None:
    OUT.mkdir(parents=True, exist_ok=True)
    claims, bz_violations = ingest_repo_claims()
    conflict_register = read_conflict_register(ROOT / "seats" / "CONFLICTS.tsv")
    idempotent, first, _second = check_idempotence(claims)
    assert idempotent, "Corecursive dedupe FAILED idempotence check dedupe(dedupe(C)) == dedupe(C)!"

    demo_54_202 = run_54_202_demo(ROOT / "erdos142-codex-computation" / "constraint_cores.json")

    # Cross-engine state identity check V(3, D) == I_3(2D) for D=1..19
    beta_rows = [json.loads(l) for l in (ROOT / "neon4-dossier" / "lab" / "results" / "beta_exact_rust.jsonl").read_text(encoding="utf-8").splitlines() if l.strip()]
    ent_rows = [json.loads(l) for l in (ROOT / "neon4-dossier" / "lab" / "results" / "entropy_I3_1_52.jsonl").read_text(encoding="utf-8").splitlines() if l.strip()]
    ent_by_n = {r["n"]: r["I3"] for r in ent_rows}
    state_id_checks = []
    for r in beta_rows:
        if r["k"] == 3:
            d = r["D"]
            i_2d = ent_by_n[2 * d]
            assert r["vertices"] == i_2d, f"State identity failed at D={d}: V={r['vertices']} vs I_3({2*d})={i_2d}"
            state_id_checks.append({"D": d, "2D": 2 * d, "V": r["vertices"], "I3_2D": i_2d, "match": True})

    output = {
        "meta": {
            "engine": "lab/dedupe.py",
            "seat": "Neon 4 (Gemini)",
            "date": "2026-11-30",
            "idempotent": idempotent,
        },
        "counts": {**first["counts"], "conflict_register_rows": len(conflict_register["rows"])},
        "fixed_point_summary": {
            "iterations": first["fixed_point"]["iterations"],
            "lattice_counts": first["fixed_point"]["lattice_counts"],
        },
        "conflicts": first["conflicts"],
        "conflict_register": conflict_register,
        "cycles": first["cycles"],
        "stratification": first["stratification"],
        "schema_violations_claims": first["schema_violations"],
        "schema_violations_bound_zoo": bz_violations,
        "demo_54_202_lattice": demo_54_202,
        "state_identity_V_eq_I3_2D_D1_19": {
            "verified_count": len(state_id_checks),
            "max_D": 19,
            "max_V_equals_I3_38": state_id_checks[-1]["V"],
            "predicted_V_D26_equals_I3_52": ent_by_n[52],
        },
        "empty_cells_status": {
            "closed_by_neon4_wave2": [
                "large-D beta_3(D) D=14..26 (exact 8/27 at D=19..26)",
                "exact beta_4(7..10)=6/11, beta_5(6)=11/17, beta_6(1..4)",
                "Opposite Erdos #142 s_3(N) = Theta(sqrt(N)) all N >= 1 (Lean 4.35.0)",
                "SoS_2 + SA_2 blindness barrier >= N/2 (Lean 4.35.0)",
            ],
            "remaining_open_empty_cells": [
                "exact beta_3([27])",
                "all-N entropy ratio limit lim log2(I_3(N))/r_3(N)",
                "human verification of Kiral 2026 log-log removal",
                "explicit Raghavan constant",
                "k >= 4 transfer of 1/6 exponent",
                "no-limit theorem for defect exponent",
                "consensus syntactic formula-class AST adoption upstream",
                "exact r_3(212) in {43, 44} DRAT/LRAT exclusion",
            ],
        },
        "claims": first["claims"],
    }

    dedupe_json = OUT / "dedupe.json"
    dedupe_json.write_bytes((json.dumps(output, indent=2) + "\n").encode("utf-8"))

    # Write lab/out/coverage.csv (zones x seats)
    cov_csv = OUT / "coverage.csv"
    fieldnames = ["zone"] + first["coverage_seats"] + ["total"]
    with cov_csv.open("w", encoding="utf-8", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=fieldnames, lineterminator="\n")
        w.writeheader()
        w.writerows(first["coverage_matrix"])

    print(f"Wrote {dedupe_json} (idempotent={idempotent})")
    print(f"Wrote {cov_csv} ({len(first['coverage_matrix'])} zones x {len(first['coverage_seats'])} seats)")
    print(f"Counts: {output['counts']}")
    print(f"Fixed point: {first['fixed_point']['lattice_counts']} in {first['fixed_point']['iterations']} iter(s)")
    print(f"Schema violations: {len(first['schema_violations'])} in claims, {len(bz_violations)} in BOUND_ZOO.csv")
    print(f"54/202 demo: naive={demo_54_202['naive_value_merge_minimal_count']} vs 6-key={demo_54_202['corecursive_6key_minimal_count']} min-suff + {demo_54_202['corecursive_6key_maximal_count']} max-insuff")
    print(f"State identity V(3,D)==I_3(2D): {len(state_id_checks)}/19 EXACT MATCH (D=19: {state_id_checks[-1]['V']}; predicted D=26: {ent_by_n[52]})")


if __name__ == "__main__":
    main()
