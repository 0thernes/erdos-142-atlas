# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-opus-5-5 (finalize pass, register, digest and report synchronizer), 2026-11-30 PT.
"""Finalize pass: dated inline corrections in notes 23, 25 and 97 and in three cluster digests.

Every correction is appended inside the line it corrects, so that no sentence is
deleted and no line number moves (registers cite note lines by number). Each
insertion must match exactly one line and is skipped if already present, so the
script is idempotent. Every number written here is computed below and asserted
against the ledger rows it comes from.

Targets (paths relative to the notes folder):
  23_ratio_question_and_erdos_sources.md   j <= 2048 -> refereed j <= 4096 (E142-X-212, E142-G-0024)
  25_formal_variants_fidelity_bridge.md    the "grammar too weak" reading (SY-G-001)
  97_synthesis_reasoning_modes.md          FV correction share after FV-C-036 was refuted
  reconciled/R_k3-lower_digest.md          EHPS-type crossover row (QA-A-04)
  reconciled/R_analogues-connections_digest.md   delta/n window for F_p^n (QA-A-22)
  reconciled/R_formal-ai_digest.md         docs/159.md -> lean/docs/159.md (QA-A-24)
  92_cross_model_dedup.md                  consensus rows 42 and 43 now cite the new ledger rows (QA-A-05)

Usage: py -3.12 -I -B finalize_text.py --dry-run | --apply
"""
import argparse
import csv
import hashlib
import json
import math
import re
import sys
from pathlib import Path

csv.field_size_limit(10**9)
sys.stdout.reconfigure(encoding="utf-8")

HERE = Path(__file__).resolve()
TOOLS = HERE.parent
RECON = TOOLS.parent
NOTES = RECON.parent
ROOT = NOTES.parents[1]
LOG = TOOLS / "finalize_text_log.json"
BANNER = "AI-assisted working document, not peer-reviewed."
AUTHOR = ("Prepared for the user by claude-opus-5-5 (finalize pass, register, digest and report "
          "synchronizer), 2026-11-30 PT.")
DATE = "2026-11-30"
TAG = "Finalize pass 2026-11-30 PT"
C = f"Correction, {TAG}:"


def rel(p):
    return Path(p).resolve().relative_to(ROOT).as_posix()


def ledger():
    with open(NOTES / "93_claims_ledger.csv", encoding="utf-8", newline="") as fh:
        return {r["global_id"]: r for r in csv.DictReader(fh)}


def values():
    L = ledger()
    # refereed ratio threshold from the exponent 1/12: ceil(log2 k) >= 13
    k = 2 ** 12 + 1
    j = k - 1
    assert math.ceil(math.log2(k)) == 13 and math.ceil(math.log2(j)) == 12
    assert f"k >= {k}, j <= {j}" in L["E142-C-0574"]["statement"]
    assert f"1/{j - 2}" in L["E142-C-0783"]["statement"]
    # EHPS explicit formula against base 3 (E142-C-0716)
    s716 = L["E142-C-0716"]["statement"]
    m = re.search(r"EHPS's explicit \(10\^9 L\^\(3/2\)\) bound at L = ([0-9.]+) \(N ~ 10\^([0-9.]+)\)", s716)
    Lval, e_rec = m.group(1), m.group(2)
    e2 = round(float(Lval) * math.log10(2), 2)
    assert f"{e2:.2f}" == e_rec, (e2, e_rec)
    e1 = f"{float(Lval) * math.log10(2):.1f}"
    s723 = L["E142-C-0723"]["statement"] + " " + L["E142-C-0723"]["qualifier"]
    assert "5416" in s723 and "274" in s723, s723[:200]
    # J_infinity = min_s (e^(s/3) - e^(-2s/3))/s, golden-section search
    f = lambda s: (math.exp(s / 3) - math.exp(-2 * s / 3)) / s
    a, b = 1.0, 4.0
    g = (math.sqrt(5) - 1) / 2
    for _ in range(200):
        c1, c2 = b - g * (b - a), a + g * (b - a)
        if f(c1) < f(c2):
            b = c2
        else:
            a = c1
    J = f((a + b) / 2)
    assert f"{J:.7f}" == "0.8414344" and "0.8414344" in L["E142-C-0706"]["statement"]
    lo6 = -math.log(J)
    assert f"{lo6:.6f}" == "0.172647" and "0.172647" in L["E142-C-0706"]["correction_note"]
    hi = 0.5 * math.log(24 / 7)
    hi5 = 0.5 * math.log(250 / 73)
    down = lambda x: math.floor(x * 1e4) / 1e4
    up = lambda x: math.ceil(x * 1e4) / 1e4
    # FV correction share (FV_claims.csv; note 97 measured it before FV-C-036 was refuted)
    with open(RECON / "FV_claims.csv", encoding="utf-8", newline="") as fh:
        fv = list(csv.DictReader(fh))
    cr = sum(1 for r in fv if r["verify_status"] in ("corrected", "refuted"))
    assert next(r for r in fv if r["local_id"] == "FV-C-036")["verify_status"] == "refuted"
    fv_now = f"{100 * cr / len(fv):.1f}"
    fv_before = f"{100 * (cr - 1) / len(fv):.1f}"
    fin = [r for r in L.values() if r["clusters"] == "finalize-pass"]
    b5 = next(r["global_id"] for r in fin if r["dedup_key"].startswith("DENSITY|k=5|beta_5(D=6)"))
    oeis = next(r["global_id"] for r in fin if r["dedup_key"].startswith("SOURCE|k=-|licence|OEIS"))
    return {"k": k, "j": j, "jd": j - 2, "L": Lval, "e1": e1, "J10": f"{J:.10f}", "lo6": f"{lo6:.6f}",
            "hi6": f"{hi:.6f}", "hi56": f"{hi5:.6f}", "lo": f"{down(lo6):.4f}", "hi": f"{up(hi):.4f}",
            "hi5": f"{up(hi5):.4f}", "fv_now": fv_now, "fv_before": fv_before, "b5": b5, "oeis": oeis}


MZ = ("the grammar contains Mazzanti's basis (binary pow, truncated subtraction and floor division, with 0^0 = 1 "
      "and x/0 = 0), so it expresses r_k itself and `erdos_142_patched` holds by `relOne_refl`: the patched "
      "statement is vacuous, not too weak (SY-C-001 = E142-C-0644; E142-X-216). This is a derived argument (paper "
      "proof of this dossier, unreviewed; Mazzanti's 2002 paper not read), not kernel-checked; the original wording "
      "is kept")


def edits(v):
    """(file, unique line anchor, insert-after substring or None for end of line, text, reason)."""
    J, K = v["j"], v["k"]
    n23 = "23_ratio_question_and_erdos_sources.md"
    n25 = "25_formal_variants_fidelity_bridge.md"
    E = [
        (n23, "- the refereed-only threshold, which is j \u2264 2048, not 512;", None,
         f" **[{C} the refereed-only threshold is j \u2264 {J} (k \u2265 {K}), because the published Bloom\u2013Sisask exposition "
         "states 1/12 and 1/11 is only in its arXiv v1 and v2 abstracts (register E142-X-212; gap E142-G-0024; note "
         "26b \u00a74). The original wording is kept.]**", "E142-G-0024"),
        (n23, "  - Bloom\u2013Sisask exposition: exponent 1/11, Essential Number Theory 2 (2023).", None,
         f" **[{C} the published version states 1/12; 1/11 is only in the arXiv v1 and v2 abstracts (E142-X-212; "
         "ledger E142-C-0116).]**", "E142-G-0024"),
        (n23, "  | Bloom\u2013Sisask exposition (Essential Number Theory 2023, journal) | 1/11 | 2049 |",
         "| [3, 2048]",
         f" **[{C} the journal version states 1/12, so this row is the Kelley\u2013Meka row above: k \u2265 {K} and "
         f"j \u2208 [3, {J}]; E142-X-212]**", "E142-G-0024"),
        (n23, "- **D2 \u2014 the refereed-only answer is j \u2264 2048, not 512** [PROVEN-elementary, own].", None,
         f" **[{C} the refereed-only answer is j \u2264 {J}: the published Essential Number Theory version states 1/12, "
         "so the clause 'j \u2208 [3, 2048] via Essential Number Theory's 1/11' is wrong and only the FOCS clause stands "
         "(E142-X-212, resolved; E142-G-0024; E142-C-0783). The original wording is kept.]**", "E142-G-0024"),
        (n23, "  - Unconditional versions hold with 512 in place of 64 (upper density \u2265 1/510, preprint) or 2048 "
              "(\u2265 1/2046, refereed).", None,
         f" **[{C} the refereed version uses {J}, with upper density \u2265 1/{v['jd']}; E142-X-212.]**", "E142-G-0024"),
        (n23, "  - The telescoping corollary only guarantees limsup r_{j+1}/r_j = \u221e for an unknown j \u2264 64 (or \u2264 2048 "
              "refereed).", None, f" **[{C} refereed j \u2264 {J}; E142-X-212.]**", "E142-G-0024"),
        (n23, "- **dilemma** \u2014 Which threshold to report: refereed only (j \u2264 2048),", None,
         f" **[{C} the refereed-only threshold is j \u2264 {J}; E142-X-212.]**", "E142-G-0024"),
        (n23, "D2 here adds that the *refereed* version is 2049/2048.", None,
         f" **[{C} the refereed version is {K}/{J}; E142-X-212.]**", "E142-G-0024"),
        (n23, "or [3, 2048] (refereed) satisfies liminf", None,
         f" **[{C} refereed [3, {J}]; E142-X-212.]**", "E142-G-0024"),
        (n25, "| F35 | `lean/Erdos142Patched.lean` `erdos_142_patched`",
         "The patched statement may then be false for reasons of the grammar (FV-X-012)",
         f" **[{C} refuted (SY-G-001): {MZ}]**", "SY-G-001"),
        (n25, "| F35 | `lean/Erdos142Patched.lean` `erdos_142_patched`", "| Open (fidelity disputed)",
         f" **[closed {DATE}: vacuous, not too weak; SY-G-001, E142-X-216]**", "SY-G-001"),
        (n25, "- **concern**: the patched statement in `lean/Erdos142Patched.lean` (another model) may be "
              "unsatisfiable for grammar reasons (FV-G-026; FV-X-012).", None,
         f" **[{C} refuted (SY-G-001; FV-G-026 now refuted): {MZ}]**", "SY-G-001"),
        (n25, "- **FV-X-012, open.** `lean/Erdos142Patched.lean` calls its grammar-based statement", None,
         f" **[{C} resolved (SY-G-001; FV-X-012 now resolved): {MZ}]**", "SY-G-001"),
        (n25, "- **A grammar can make #142 false.**", None,
         f" **[{C} not this grammar: {MZ}]**", "SY-G-001"),
        (n25, "- **Proving or refuting that the F35 grammar can express \u221a(log N)**: noted as a conflict only.", None,
         f" **[Update, {TAG}: settled by SY-C-001 (E142-C-0644): the grammar expresses r_k itself, so the patched "
         "statement is vacuous.]**", "SY-G-001"),
        ("97_synthesis_reasoning_modes.md", "- **Corrected or refuted, by cluster:**",
         f"FV {v['fv_before']}%",
         f" [{TAG}: {v['fv_now']}% after FV-C-036 was closed as refuted (SY-G-001)]", "SY-G-001"),
        ("reconciled/R_k3-lower_digest.md", "only beyond ~10^5416, or ~10^274", "| EHPS-type",
         f" **[{TAG} (QA-A-04): this row compares EHPS-type blocks against Behrend's torus construction, not "
         "against the base-3 set]**", "QA-A-04"),
        ("reconciled/R_k3-lower_digest.md", "only beyond ~10^5416, or ~10^274", "| heuristic, not recomputed",
         f" (numerical_approximation, local-CLT heuristic; E142-C-0723, unverified); against the base-3 set, EHPS's "
         f"explicit lower-bound formula wins only from L = log\u2082N = {v['L']} (N \u2248 10^{v['e1']}; E142-C-0716)",
         "QA-A-04"),
        ("reconciled/R_analogues-connections_digest.md", "| F_p^n, p large |", "| \u03b4/n \u2208 [0.1727, log 2)",
         f" **[{TAG} (QA-A-22): read \u03b4/n \u2208 [{v['lo']}, {v['hi']}], or [{v['lo']}, {v['hi5']}] if 555tery's block "
         f"lemma holds: the lower end is \u2212ln J_\u221e = {v['lo6']} (J_\u221e = {v['J10']}) rounded down, the upper end is "
         f"ln(1/\u221a(7/24)) = {v['hi6']}, or ln(1/\u221a(73/250)) = {v['hi56']}, rounded up]**", "QA-A-22"),
        ("reconciled/R_formal-ai_digest.md", "- OpenAI's own labeling conflicts: CONTENTS.md puts", None,
         f" [{TAG} (QA-A-24): the path is lean/docs/159.md in openai/math, corrected here and in \u00a77.]", "QA-A-24"),
    ]
    E.append(("92_cross_model_dedup.md", "| 42 | alpha_{5,6} = beta_5(6) = 11/17 (new to our knowledge) |",
              "states (XMC check A; no ledger row)", f" [{TAG}: ledger row {v['b5']} added]", "QA-A-05"))
    E.append(("92_cross_model_dedup.md", "| 43 | OEIS content is CC BY-SA 4.0 (not CC-BY-NC) |",
              "states (glm-a check; no ledger row)", f" [{TAG}: ledger row {v['oeis']} added]", "QA-A-05"))
    return E


PATH_FIX = ("reconciled/R_formal-ai_digest.md", re.compile(r"(?<!lean/)docs/159\.md"), "lean/docs/159.md", 2, "QA-A-24")


def apply_line_edit(lines, anchor, after, text):
    hits = [i for i, ln in enumerate(lines) if anchor in ln]
    if len(hits) != 1:
        sys.exit(f"anchor matches {len(hits)} lines: {anchor[:80]!r}")
    i = hits[0]
    ln = lines[i]
    if text.strip() in ln:
        return i, False
    if ln.endswith("\r\n"):
        body, nl = ln[:-2], "\r\n"
    elif ln.endswith("\n"):
        body, nl = ln[:-1], "\n"
    else:
        body, nl = ln, ""
    if after is None:
        new = body + text
    else:
        if body.count(after) != 1:
            sys.exit(f"insert point occurs {body.count(after)} times in line {i + 1}: {after[:60]!r}")
        k = body.index(after) + len(after)
        new = body[:k] + text + body[k:]
    lines[i] = new + nl
    return i, True


def main():
    ap = argparse.ArgumentParser()
    g = ap.add_mutually_exclusive_group(required=True)
    g.add_argument("--dry-run", action="store_true")
    g.add_argument("--apply", action="store_true")
    args = ap.parse_args()
    v = values()
    files = {}
    events = []
    for f, anchor, after, text, why in edits(v):
        if f not in files:
            raw = (NOTES / f).read_bytes()
            files[f] = {"raw": raw, "lines": raw.decode("utf-8").splitlines(keepends=True)}
        i, done = apply_line_edit(files[f]["lines"], anchor, after, text)
        events.append({"file": f, "line": i + 1, "applied": done, "reason": why, "text": text.strip()})
    f, rx, repl, count, why = PATH_FIX
    lines = files[f]["lines"]
    n = sum(len(rx.findall(ln)) for ln in lines)
    if n not in (0, count):
        sys.exit(f"{f}: expected {count} bare docs/159.md paths, found {n}")
    for i, ln in enumerate(lines):
        if rx.search(ln):
            lines[i] = rx.sub(repl, ln)
            events.append({"file": f, "line": i + 1, "applied": True, "reason": why, "text": f"docs/159.md -> {repl}"})
    out = []
    for f, d in files.items():
        new = "".join(d["lines"]).encode("utf-8")
        before_n = len(d["raw"].decode("utf-8").splitlines())
        after_n = len(new.decode("utf-8").splitlines())
        assert before_n == after_n, (f, before_n, after_n)
        out.append({"file": rel(NOTES / f), "lines": after_n, "sha256_before": hashlib.sha256(d["raw"]).hexdigest(),
                    "sha256_after": hashlib.sha256(new).hexdigest(), "changed": new != d["raw"]})
        if args.apply and new != d["raw"]:
            (NOTES / f).write_bytes(new)
    for e in events:
        print(("applied " if e["applied"] else "present ") + f"{e['file']}:{e['line']} ({e['reason']})")
    print(json.dumps(v))
    if args.apply:
        run = {"script": rel(HERE), "script_sha256": hashlib.sha256(HERE.read_bytes()).hexdigest(), "values": v,
               "files": out, "events": events}
        runs = []
        if LOG.exists():
            old = json.loads(LOG.read_text(encoding="utf-8"))
            runs = old.get("runs") or [{k: old[k] for k in ("script", "script_sha256", "values", "files", "events")}]
        if any(e["applied"] for e in events) or not runs:
            runs.append(run)
        log = {"banner": BANNER, "author": AUTHOR, "date_pt": DATE, "runs": runs}
        LOG.write_bytes((json.dumps(log, ensure_ascii=True, indent=1) + "\n").encode("ascii"))
        print("written; log:", rel(LOG))


if __name__ == "__main__":
    main()
