#!/usr/bin/env python3
# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-opus-5-5 (workflow 2, merger M1), 2026-11-30 PT.
"""Merge the workflow-2 claim, conflict and cross-model files of the Erdos #142 dossier.

What it does (standard library only; deterministic):

1. Loads every reconciled/*_claims.csv, normalizes the dedup keys (case, whitespace,
   Unicode minus signs and dashes, superscripts, braces, ** -> ^, ln -> log), groups rows
   by normalized key, then joins groups that reconciled/merge_decisions.csv marks
   "merge" (near-duplicates decided by reading the rows).
2. Inside each group, rows that differ in claim_tag, qualifier class or verify_status are
   NOT merged silently: each variant becomes its own global claim and one conflict row
   records the disagreement.  Global IDs E142-C-0001... follow (TYPE, k, key).
3. Loads every reconciled/*_conflicts.csv, the contradictions table of critique 90 (5.1 and
   5.2), and the conflicts generated in step 2; merges exact duplicates and the groups that
   merge_decisions.csv marks "merge" (kind conflict); assigns E142-X-001...
4. Writes one merge-log row per other-model claim of the reconciled/X*_map.csv files and
   links it to a global claim when the key or the wording matches.
5. Writes 93_claims_ledger.csv, 93_CLAIMS.md, 95_conflicts_register.csv,
   95_conflicts_register.md and 92_merge_log.csv, and fills the generated sections of
   92_cross_model_dedup.md (between <!-- BEGIN GEN:x --> and <!-- END GEN:x --> markers).

Usage (from anywhere):
  py -3.12 merge_claims.py                       # default: the notes folder two levels up
  py -3.12 merge_claims.py --notes DIR --out DIR # explicit folders
  py -3.12 merge_claims.py --candidates FILE     # write review lists, write no outputs
  py -3.12 merge_claims.py --build-decisions CLAIM_NOTES CONFLICT_NOTES OUT_CSV
                                                 # turn the merger's review notes (lines
                                                 # "M ids | reason", "K ids | reason",
                                                 # "X ids | reason") into merge_decisions.csv
After writing, it prints integrity checks: every input claim row and conflict row lands in
exactly one output row, every GLM FINDINGS id of XM_glm_findings_idmap.csv appears in an
XG2 map artifact, and every candidate pair has a logged decision.
Nothing here edits, moves or deletes an input file.
"""
import argparse
import collections
import csv
import hashlib
import math
import pathlib
import re
import sys
import unicodedata

BANNER = "AI-assisted working document, not peer-reviewed."
AUTHOR = "Prepared for the user by claude-opus-5-5 (workflow 2, merger M1), 2026-11-30 PT."
REL_NOTES = "research_notes/Erdős 142 Opus research dossier"
TODAY = "2026-11-30"

TYPE_ORDER = ["BOUND", "VALUE", "DENSITY", "STATUS", "FORMAL", "COMPUTE", "CONSTRUCT",
              "HIST", "SOURCE", "METHOD", "ANALOGY", "HYP", "META"]
CLAIM_TAGS = ["kernel-checked", "certificate-checked", "paper proof", "numerical",
              "conjecture", "documentary"]
VERIFY = ["confirmed", "corrected", "refuted", "unverified", "not-checked"]
GLM_LABELS = ["verified", "proof-checked", "paper-only", "computer-assisted", "conjecture",
              "speculation", "reported", "derived", "unverified"]
CONFLICT_STATUS = ["resolved", "open", "source-dependent", "moving-target", "equivocation"]

# Clusters written by the workflow-2 research notes 25-27 and the post-snapshot delta are the
# latest evidence; the nine cluster reconcilers come next; then the cross-model mappers.
RESEARCH_PREFIXES = {"FV", "IL", "IU", "PL", "DL"}
XM_PREFIXES = {"XCA", "XG1", "XG2", "XMC", "XNE", "XOO"}
COLLECTION = {"XG1": "GLM", "XG2": "GLM", "XCA": "Codex/Astra", "XOO": "Opus-lane",
              "XNE": "Neon", "XMC": "mcode"}
COLLECTION_LONG = {"GLM": "GLM atlas", "Codex/Astra": "Codex/Astra", "Opus-lane": "other Opus",
                   "Neon": "Neon 4", "mcode": "mcode-lab"}


# ----------------------------------------------------------------------------- io helpers
def load_csv(path):
    with open(path, encoding="utf-8", newline="") as fh:
        return list(csv.DictReader(fh))


def write_csv(path, header, rows):
    with open(path, "w", encoding="utf-8", newline="") as fh:
        w = csv.writer(fh, quoting=csv.QUOTE_MINIMAL, lineterminator="\r\n")
        w.writerow(header)
        for r in rows:
            w.writerow([r.get(h, "") for h in header])


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        h.update(fh.read())
    return h.hexdigest()


def prefix_of(local_id):
    return local_id.split("-")[0]


def tier_of(local_id):
    p = prefix_of(local_id)
    if p in RESEARCH_PREFIXES:
        return 3
    if p in XM_PREFIXES:
        return 1
    if p == "90":
        return 0
    if p == "M1":
        return 2
    return 2


# ------------------------------------------------------------------------- normalization
SUPERS = {"⁰": "0", "¹": "1", "²": "2", "³": "3", "⁴": "4", "⁵": "5", "⁶": "6", "⁷": "7",
          "⁸": "8", "⁹": "9", "⁻": "-", "⁺": "+", "ⁿ": "n", "ᵏ": "k"}
DASHES = "‐‑‒–—―−﹣－"


def _desuper(s):
    out, i = [], 0
    while i < len(s):
        if s[i] in SUPERS:
            j = i
            buf = []
            while j < len(s) and s[j] in SUPERS:
                buf.append(SUPERS[s[j]])
                j += 1
            out.append("^(" + "".join(buf) + ")" if len(buf) > 1 else "^" + buf[0])
            i = j
        else:
            out.append(s[i])
            i += 1
    return "".join(out)


def norm_text(s):
    s = _desuper(s)
    s = unicodedata.normalize("NFKC", s)
    for d in DASHES:
        s = s.replace(d, "-")
    s = (s.replace("≤", "<=").replace("≥", ">=").replace("√", "sqrt").replace("×", "*")
         .replace("·", "*").replace("∗", "*").replace("**", "^").replace("{", "(")
         .replace("}", ")").replace("≪", "<<").replace("≫", ">>").replace("→", "->")
         .replace("∞", "infinity").replace("’", "'").replace("‘", "'").replace("“", '"')
         .replace("”", '"'))
    s = re.sub(r"\bln\b", "log", s)
    s = re.sub(r"log_\(?2\)?", "log2", s)
    return s


def norm_key(key):
    parts = norm_text(key).split("|")
    parts = [re.sub(r"\s+", "", p).lower() for p in parts]
    if len(parts) >= 5:
        content = "|".join(parts[4:]).replace("*", "")
        parts = parts[:4] + [content]
    return "|".join(parts).rstrip(".;,")


def parse_key(key):
    p = [x.strip() for x in key.split("|")]
    while len(p) < 5:
        p.append("")
    return p[0].upper(), p[1], p[2], p[3], "|".join(p[4:])


def k_sort(k):
    k = k.replace("k=", "").strip()
    m = re.match(r"^(\d+)", k)
    if m:
        return (0, int(m.group(1)), k)
    if k == "*":
        return (1, 0, k)
    if k == "-":
        return (2, 0, k)
    return (3, 0, k)


def type_sort(t):
    return TYPE_ORDER.index(t) if t in TYPE_ORDER else len(TYPE_ORDER)


def qclass(row):
    t = row["claim_tag"]
    q = row["qualifier"].lower()
    if t == "paper proof":
        if "peer" in q:
            return "peer-reviewed"
        if "this dossier" in q:
            return "this dossier"
        if "another model" in q:
            return "another model"
        if any(w in q for w in ("preprint", "arxiv", "zenodo", "report", "manuscript")):
            return "preprint"
        if "thesis" in q:
            return "thesis"
        return "other"
    if t == "numerical":
        return "approximation" if "approx" in q else "exact"
    if t == "documentary":
        for w in ("primary", "secondary", "weak"):
            if w in q:
                return w
        return "other"
    return ""


# ------------------------------------------------------------------------- similarity
STOP = set("the a an of and or in on for to is are be by with as at from that this it its not "
           "no we our than which into has have was were all any per via".split())


def tokens(s):
    s = norm_text(s).lower()
    return [w for w in re.findall(r"[a-z]+|\d+(?:[./]\d+)*", s) if w not in STOP and len(w) > 1]


def tfidf(docs):
    n = len(docs)
    df = collections.Counter()
    for d in docs:
        df.update(d.keys())
    idf = {w: math.log(n / df[w]) for w in df}
    vecs = []
    for d in docs:
        v = {w: (1 + math.log(c)) * idf[w] for w, c in d.items() if idf[w] > 0.5}
        norm = math.sqrt(sum(x * x for x in v.values())) or 1.0
        vecs.append({w: x / norm for w, x in v.items()})
    return vecs, idf


def vec_for(counter, idf):
    v = {w: (1 + math.log(c)) * idf.get(w, 0.0) for w, c in counter.items() if idf.get(w, 0) > 0.5}
    norm = math.sqrt(sum(x * x for x in v.values())) or 1.0
    return {w: x / norm for w, x in v.items()}


def cosine(a, b):
    if len(a) > len(b):
        a, b = b, a
    return sum(x * b.get(w, 0.0) for w, x in a.items())


def all_pairs(vecs, threshold):
    inv = collections.defaultdict(list)
    for i, v in enumerate(vecs):
        for w, x in v.items():
            inv[w].append((i, x))
    out = {}
    for i, v in enumerate(vecs):
        acc = collections.defaultdict(float)
        for w, x in v.items():
            for j, y in inv[w]:
                if j > i:
                    acc[j] += x * y
        for j, s in acc.items():
            if s >= threshold:
                out[(i, j)] = s
    return out


def srcbase(tag):
    t = unicodedata.normalize("NFKD", tag).encode("ascii", "ignore").decode().lower()
    t = t.replace("-", "").replace("_", "")
    m = re.match(r"([a-z]+)[^0-9]*?((?:19|20)\d\d)", t)
    return (m.group(1)[:8] + m.group(2)) if m else re.sub(r"[^a-z0-9]", "", t)


def numbers(s):
    return frozenset(re.findall(r"\d+/\d+|\d+\.\d{2,}|\b\d{3,}\b", norm_text(s)))


def claim_candidates(claims):
    """Near-duplicate candidate pairs among claims with different normalized keys.
    Criteria: (A) same TYPE, k and source base with cosine >= 0.35; (B) cosine >= 0.55;
    (C) same TYPE, k and source base with the same set of distinctive numbers."""
    docs = [collections.Counter(tokens(r["statement"]) + tokens(r["dedup_key"]) * 2) for r in claims]
    vecs, _ = tfidf(docs)
    nk = [norm_key(r["dedup_key"]) for r in claims]
    info = [parse_key(r["dedup_key"]) for r in claims]
    pairs = all_pairs(vecs, 0.30)
    grp = collections.defaultdict(list)
    for i, (t, k, _f, src, _c) in enumerate(info):
        grp[(t, k.lower(), srcbase(src))].append(i)
    cand = {}
    for ids in grp.values():
        if 1 < len(ids) < 40:
            for a in range(len(ids)):
                for b in range(a + 1, len(ids)):
                    i, j = ids[a], ids[b]
                    if nk[i] == nk[j]:
                        continue
                    s = pairs.get((i, j), cosine(vecs[i], vecs[j]))
                    if s >= 0.35:
                        cand[(i, j)] = (s, "A")
                    elif numbers(info[i][4]) and numbers(info[i][4]) == numbers(info[j][4]):
                        cand[(i, j)] = (s, "C")
    for (i, j), s in pairs.items():
        if s >= 0.55 and nk[i] != nk[j] and (i, j) not in cand:
            cand[(i, j)] = (s, "B")
    out = []
    for (i, j), (s, basis) in cand.items():
        a, b = claims[i]["local_id"], claims[j]["local_id"]
        if a > b:
            a, b = b, a
        out.append((a, b, round(s, 3), basis))
    return sorted(out)


# ------------------------------------------------------------------------- union-find
class UF:
    def __init__(self):
        self.p = {}

    def find(self, x):
        self.p.setdefault(x, x)
        while self.p[x] != x:
            self.p[x] = self.p[self.p[x]]
            x = self.p[x]
        return x

    def union(self, a, b):
        ra, rb = self.find(a), self.find(b)
        if ra != rb:
            if ra < rb:
                self.p[rb] = ra
            else:
                self.p[ra] = rb


# ------------------------------------------------------------------------- label rule
def canonical_glm_label(tag, qc, vs, fallback):
    """The UP-cluster mapping (R_k3-upper_digest deviation (c)), applied only when the rows of
    one global claim disagree on glm_label.  Refuted rows keep the original claim's label."""
    if vs == "refuted":
        return fallback
    if tag == "kernel-checked":
        return "proof-checked" if vs in ("confirmed", "corrected") else "reported"
    if tag == "certificate-checked":
        return "computer-assisted"
    if tag == "numerical":
        return "computer-assisted"
    if tag == "conjecture":
        return fallback if fallback in ("conjecture", "speculation") else "conjecture"
    if tag == "paper proof":
        if vs == "unverified":
            return "unverified"
        if qc == "peer-reviewed":
            return "verified" if vs in ("confirmed", "corrected") else "reported"
        if qc == "preprint":
            return "paper-only"
        if qc == "this dossier":
            return "derived"
        return "reported"
    if tag == "documentary":
        if vs in ("confirmed", "corrected"):
            return "verified"
        if vs == "unverified":
            return "unverified"
        return "reported"
    return fallback


def rep_score(r):
    s = 0
    note = r.get("correction_note", "")
    if re.search(r"re-?check|re-?fetch|re-?read|2026-11-30|30 Nov", note, re.I):
        s += 2
    s += {3: 2, 2: 1}.get(tier_of(r["local_id"]), 0)
    if 120 <= len(r["statement"]) <= 700:
        s += 1
    return s


def pick_rep(rows):
    return sorted(rows, key=lambda r: (-rep_score(r), r["local_id"]))[0]


def split_join(values, sep="; "):
    seen, out = set(), []
    for v in values:
        for part in [x.strip() for x in v.split(sep)] if sep else [v.strip()]:
            if part and part not in seen:
                seen.add(part)
                out.append(part)
    return sep.join(out)


# ------------------------------------------------------------------------- critique 90
C90_SIDES = {
    "C-01": ("Bloom-Sisask exposition arXiv v2 abstract exponent",
             "V_meaning-logic B-02 and V_k3-upper V11: 1/12",
             "V_blockbusting C05, V_critique V01 and note 13: 1/11"),
    "C-02": ("Raghavan arXiv:2603.27045 v3 Thm 1.4 log log power",
             "V_k3-upper V21: the power is -1 and Wikipedia's -1/6 is wrong",
             "V_beliefs-games C06, V_blockbusting C07, V_critique V04: (log log N)^(-1/6)"),
    "C-03": ("Last edit of erdosproblems.com/142",
             "V_k3-lower, V_connections, V_structure-variants V22: last edited 4 Apr 2026 with the old KM/GT/LSS sentence",
             "six other ledgers: edited 27 Nov 2026, sentence replaced by 'see [3]'"),
    "C-04": ("Refereed status of the Bloom-Sisask 1/9",
             "V_k3-lower: 1/9 is refereed",
             "V_k3-upper and V_critique V03: arXiv:2309.02353 has one version and no journal reference"),
    "C-05": ("CLP survey's EHPS constant 1.848",
             "V_analogues V23 accepts 1.848",
             "V_connections V39, 07, 08b, V_beliefs-games C24: a typo (EHPS is 2.2200 natural, 2.667 base 2)"),
    "C-06": ("Dyadic criterion for #3",
             "V_formal-ai overclaim 2: summability is only sufficient",
             "V_meaning-logic P2 and V_critique V30: #3(k) iff sum r_k(2^m)/2^m < infinity"),
    "C-07": ("Green-Sawhney barrier",
             "V_beliefs-games M22: density increment cannot do much better than N exp(-c sqrt(log N))",
             "V_structure-variants omission 4: section 9 gives X exp(-c (log X)^(3/4))"),
    "C-08": ("r_1 convention", "note 12, issue #8176, OpenAI: r_1 = 0",
             "formal-conjectures maxCard_one = N; notes 08a, 10, 13"),
    "C-09": ("Crossover where Behrend-type sets beat the base-3 set",
             "GGK: sphere method best for 10^9 <= n <= 10^65; C1/V_computation: N* ~ 1.741e14 rigorous",
             "note 03 counts 10^13.5-10^17; leading terms 10^15.7-10^17.7 (08b, 13)"),
    "C-10": ("Granularity of Ergezer's computation",
             "05: 7,850 worker-hours; 100k of 12.58M chunks",
             "V_structure-variants V13: 45 chunks (25 MIP, 18 DRAT, 2 open); a search summary: millions of CP-SAT subproblems"),
    "C-11": ("Rankin's exponent", "10 section 4 and BLS eq. (3): 1/(k-1)",
             "O'Bryant, MOR, notes 04, 08a, 14: 1/ceil(log2 k)"),
    "C-12": ("Prize payer and the second $10000 problem", "08b and 13: unknown",
             "01 and 10: Combinatorics Foundation (Steve Butler); problem #4"),
    "C-13": ("Whether Er80, Er81 and Er97c were seen", "01: seen", "13 and 08a: not seen"),
    "C-14": ("Forum fetch status", "01 and 10: HTTP 200", "08b: HTTP 403"),
    "C-15": ("Green's survey passage; Gowers 1998 log depth; who built the OpenAI Lean",
             "04: extraction artefact; double log; nobody built it",
             "V_k4plus: the text is real; triple log (double log in 2001); three third-party comparator runs"),
    "C-16": ("JLLOS corners exponent", "06: 1/1200; 08b: 1/600", "12: 1/178"),
    "C-17": ("OpenAI release counts",
             "372, 719, 721, 722, 730, 761, 772 manuscripts; 162 papers / 235 families formalized",
             "about 42% formalized; Bloom counts 25 Erdos problems, Plasma 40"),
    "C-18": ("Cap-set lower bound", "09: 2.2180", "2.2202, 2.2203, Lu 2.2292, LaVerdi 2.2296"),
    "C-19": ("'Behrend shape'", "exponent exactly 1/2 (08b, 12, 13)",
             "quasi-polynomial in general (same notes)"),
    "C-20": ("variants.bloom_sisask and the #7590 fix",
             "08a: bloom_sisask was removed; #7590 fixed by #7990",
             "V_meaning-logic F-13: it never existed on main; the commit says 'Fixes #7977'"),
    "C-21": ("Edit dates of /3 and the OpenAI eta", "14: /3 edited 'April 2026' and 16 Oct 2026; 1+eta <= 8/7",
             "V_openai L10: eta <= 0.0856 for the proof's witness"),
    "C-22": ("Status of #3", "formal-conjectures: research solved; AI sites: closed or settled",
             "teorth: open (Lean); the site: no status since 6 Oct"),
    "C-23": ("Submultiplicativity and the plateau lemma of note 09",
             "09: submultiplicativity holds on all data to 211; plateau-propagation lemma",
             "V_structure-variants V10, V11: fails at N = 9; the lemma is vacuous (r_3(2M) >= r_3(M)+1)"),
    "C-24": ("Note 03's EHPS-to-triangle-removal transfer and its criticism of Kalai",
             "note 03", "V_k3-lower"),
    "C-25": ("01 row 17 'no one asserts Behrend is sharp'; #139/#142 edit gap",
             "01: no one asserts it; 41 s", "Green 'might have speculated' it; 31 s"),
    "C-26": ("Exact values known in 2012", "05 and 09 repeat Dybizbanski: only n <= 27 and 41-43",
             "GGK's pre-2010 survey: exact values to 186"),
    "C-27": ("Whether AI audits work", "10: AI audits work",
             "V_formal-ai V05: the Epoch GPT-6 Astra audit missed the trivial upper answer"),
    "C-28": ("Process: robots.txt and replay before release",
             "V_openai: respect robots.txt; opus-dossier: replay owed before any release",
             "other ledgers used generic-UA curl or extraction services; opus-dossier published the same night"),
    "C-29": ("Green's list and lim J(p)", "12: the list was not opened; lim J(p) recalled",
             "06 and 08b opened the list; 06 computed lim J(p) = 0.8414"),
    "C-30": ("Conflicts closed before critique 90 (omega chain; Teravainen-Wang vs Green-Tao; 1/11)",
             "earlier readings", "V_connections V14 and later versions"),
    "C-31": ("delta_3(19)", "C2 and Codex: [8/27, 875/2774]", "Neon 4: exactly 8/27 for 19 <= D <= 26"),
    "C-32": ("Attribution of ERDOS_142.md", "GLM seats/PROVENANCE.md: Fable/Opus context",
             "X_codex_astra: the Codex lane"),
}
C90_STATUS = {
    "C-01": "resolved", "C-02": "resolved", "C-03": "resolved", "C-04": "resolved",
    "C-05": "resolved", "C-06": "resolved", "C-07": "resolved", "C-08": "source-dependent",
    "C-09": "open", "C-10": "open", "C-11": "resolved", "C-12": "resolved", "C-13": "open",
    "C-14": "source-dependent", "C-15": "resolved", "C-16": "resolved", "C-17": "source-dependent",
    "C-18": "moving-target", "C-19": "equivocation", "C-20": "resolved", "C-21": "resolved",
    "C-22": "open", "C-23": "resolved", "C-24": "resolved", "C-25": "resolved",
    "C-26": "source-dependent", "C-27": "resolved", "C-28": "open", "C-29": "resolved",
    "C-30": "resolved", "C-31": "open", "C-32": "open",
}


def load_critique90(path):
    text = path.read_text(encoding="utf-8")
    sec = text.split("## 5. Contradictions", 1)[1].split("## 6.", 1)[0]
    rows = []
    for line in sec.splitlines():
        m = re.match(r"^\| (C-\d\d) \| (.*) \| (.*) \|\s*$", line)
        if not m:
            continue
        cid, conflict, status_text = m.group(1), m.group(2), m.group(3)
        topic, side_a, side_b = C90_SIDES[cid]
        clean = re.sub(r"\*\*", "", status_text).replace("<br>", " ")
        rows.append({"local_id": "90-" + cid, "topic": topic, "side_a": side_a, "side_b": side_b,
                     "resolution": clean, "status": C90_STATUS[cid],
                     "evidence": "90 §5 " + cid + ": " + re.sub(r"\*\*", "", conflict).replace("<br>", " "),
                     "cluster": "critique-90"})
    return rows


# ------------------------------------------------------------------------- overrides
# Manual resolutions for conflicts generated by splitting a claim group, keyed by the anchor
# local ID of the group (the lexicographically first local ID).  Each value: (status, text).
# Every text below was decided by reading the rows named in it (M1, 2026-11-30 PT).
SPLIT_OVERRIDES = {
    "IL-C-001": ("resolved", "IL (note 26a, the later focused check) grades the claim Partly: statement, constant "
                 "and file hash verified; the proof was not replayed by any lane we can check (author CI and "
                 "another model's replay only). UP's 'confirmed' refers to the statement and the constant. "
                 "verify_status 'unverified' governs for the proof; the label question stays open (IL-X-001)."),
    "IL-C-036": ("resolved", "Gad-Allah's percentage gains are a Zenodo preprint claim; the 3-AP-freeness of the "
                 "two-shell union and the 'constant factor only' verdict are derived in this dossier (notes 24, "
                 "26a). Each qualifier fits its part."),
    "IU-C-044": ("resolved", "Both rows record the same refuted claim of note 23 (the ENT exposition proves "
                 "1/11): IU as a documentary record of a search snippet, KR as the paper-proof claim it "
                 "asserted. Both are refuted (the published ENT version states 1/12, cross-cutting C1). A "
                 "tagging difference only."),
    "IL-C-038": ("resolved", "Hunter v3 section 5.2 asserts the bound for all k without a written proof (a "
                 "'routine adjustment'); under 00 §(a) that is not a paper proof, so LO's 'conjecture' is the "
                 "conservative tag; IL's row records the assertion and its source. No mathematical disagreement."),
    "AC-C-027": ("resolved", "Per cross-cutting C13 the theorem is paper-only: AC, FA and SC confirm that the PDF "
                 "states it; UP and KR mark the mathematics unverified (no human has checked the 198 pages and "
                 "the Lean does not formalize it). Both readings hold. KR's qualifier 'another model's file' is "
                 "replaced by 'preprint (OpenAI GitHub; unrefereed)'."),
    "BG-C-065": ("resolved", "V_beliefs-games C13 confirmed the exponent 1/7 as stated in its checked source; UP's "
                 "'unverified' records that no lane opened the Forum Math. Sigma paper itself. Evidence order: "
                 "a ledger verdict outranks no check; reading the journal paper remains a gap."),
    "KR-C-016": ("resolved", "UP's 'confirmed' refers to the statement read in Model.lean and Conclusions.lean and "
                 "to the third-party kernel reports (C13); KR's 'unverified' to the absence of a replay by this "
                 "workflow (no toolchain installed). The claim stays kernel-checked by third parties, not "
                 "replayed by us (same item as XG1-X-026)."),
    "FA-C-034": ("resolved", "V_formal-ai V14 read the post in a third-party cache (2026-11-21..29) and confirmed "
                 "the quote verbatim; V22-12's failed exact-phrase index search does not contradict a positive "
                 "read. Not re-fetched today (robots.txt). Treat as confirmed from a cache (same item as ML-X-041)."),
    "IU-C-020": ("resolved", "Pollard-Codex is a public Project Diderot preprint (AI-developed, v1 27 Nov 2026), so "
                 "'preprint' is the qualifier; note 26b grades it partly verified (container steps unchecked), "
                 "so 'unverified' governs for the mathematics. ML's 'corrected' refers to an earlier wording in "
                 "its source note."),
    "BG-C-195": ("resolved", "All rows agree the identification is unverified. BG's 'primary' refers to the forum "
                 "page as the record of the account name; FA's and ML's 'weak' to the inference from a handle. "
                 "Do not name a person; cite the account (XCA-G-046)."),
    "FA-C-025": ("resolved", "Note 25 and the cross-model mappers checked GitHub compare: b33be91 is a fork commit "
                 "(2 ahead, 52 behind upstream main; merge base f606af1); FV's confirmed reading governs; FA "
                 "recorded another lane's report without checking."),
}
# Manual resolutions for X (near-duplicate conflict) decisions, keyed by "A|B".
PAIR_OVERRIDES = {
    "BG-C-062|UP-C-015": ("resolved", "Bloom-Sisask 2020 (arXiv:2007.03528) has no journal reference in its arXiv "
                          "metadata or in Crossref (UP-C-015, SC-C-139); BG-C-062's 'peer-reviewed' qualifier is wrong "
                          "for this input. Its corollary (sum r_3(2^m)/2^m < infinity) is unaffected, because refereed "
                          "Kelley-Meka implies it."),
}
# Manual status/resolution for merged conflict groups, keyed by the anchor origin ID (the
# lexicographically smallest origin of the group).
CONFLICT_OVERRIDES = {
    "90-C-01": ("source-dependent", "Version-dependent by design (cross-cutting C1: record both versions): the "
                "exposition's arXiv v1 (14 Feb 2023) and v2 (1 Apr 2025) abstracts state 1/11; the published ENT "
                "version (31 Dec 2023) and arXiv v3 (13 May 2025) state 1/12; Kelley-Meka's own arXiv v1 Theorem 1.2 "
                "has d^11 and v6 has d^12 (SC-C-132, which answers ML-X-050). Critique 90's 'resolved as 1/11' was "
                "wrong for the published version. Cite version and location."),
    "90-C-31": ("resolved", "Note 27 (exact recomputation from its own code; two runs byte-identical; numerical, not "
                "certificate-checked, because generator and checker share an author) settles beta_3(D) = 8/27 for "
                "19 <= D <= 26. The 'open' and 'moving-target' statuses of other origins were written before note 27 "
                "existed."),
    "BG-X-053": ("open", "Author pages (Sauermann; Elsholtz's list, entry 84, per V_k3-lower V9) say 'Duke Math. J., "
                 "to appear'; Hunter's page lists arXiv; arXiv v1 only, no journal-ref, no Crossref DOI; Duke's "
                 "forthcoming list was not checked. Treat as accepted per the authors, unpublished. Cross-cutting C5's "
                 "'per Sauermann's homepage only' omits the Elsholtz list."),
    "BG-X-041": ("open", "The efficiency cap mu(T)^(1/d) <= J_inf is rigorous for fixed-block slices; the class "
                 "constant C >= 1.17524 rests on a heuristic slice-measure estimate (V_blockbusting M28/M46; 91 T-15). "
                 "BG-X-041's 'theorem for the fixed-block class' covers the cap, not the constant (LO-X-031)."),
    "SC-X-058": ("resolved", "Use 6: Bloom 2016 and Kelley-Meka state that the published exponent 5 comes from a "
                 "calculation error (UP-C-009); V_critique V27 read 5 in arXiv v3 Theorem 1.1, which agrees that the "
                 "paper prints 5. The Annals version itself was not re-read (a gap)."),
    "XG2-X-043": ("resolved", "The tautological closure is true by inspection and is the documented value-question "
                  "convention (formal-conjectures AGENTS.md L39-41); note 25 kernel-checks its existential form "
                  "(FV-C-008, FV142V.erdos_142_tautological). Calling it a 'hole' or labelling it 'proof-checked' is "
                  "framing, not a disagreement about the mathematics."),
    "FV-X-012": ("resolved", "M1 read lean/Erdos142Patched.lean (another model's file, lines 91-110): Formula has var, "
                 "const, add, truncated sub, mul, floor div, pow and Nat.log2, evaluated over the naturals. That "
                 "contains Mazzanti's basis {x+y, truncated x-y, xy, floor(x/y), x^y}, which generates every "
                 "Kalmar-elementary function (Mazzanti 2002, via secondary statements). For fixed k, N -> r_k(N) is "
                 "elementary (exhaustive search in 2^N poly(N) steps), so some Formula equals r k and "
                 "erdos_142_patched holds by relOne_refl: the patch is vacuous, not too weak. Note 25's worry is "
                 "answered; the argument is derived, not kernel-checked."),
    "M1-S-FA-C-034": ("resolved", "V_formal-ai V14 confirmed the quote verbatim from a third-party cache of the user page "
                 "(FA-C-034); V22-12's exact-phrase search found nothing, which does not contradict a positive read. "
                 "Not re-fetched today (robots.txt disallows AI crawlers)."),
    "90-C-32": ("open", "Inferred Codex lane (medium-high confidence, X_codex §1.4 and XCA); GLM's PROVENANCE.md gives "
                "no evidence. Not verifiable from git: every commit carries the owner's account."),
    "BG-X-035": ("open", "Since BG wrote this, note 26b has checked all three errata (and found a fourth slip) and "
                 "re-derived Kiral's repaired Lemma 4.2, local Chang lemma, two-case step and bookkeeping on one "
                 "Claude-family reading; Raghavan's Lemmas 4.5-4.8 remain unchecked black boxes. The main claim stays "
                 "unverified (partly verified, correlated check); see the M1-C row on cross-cutting C4."),
    "CO-X-020": ("resolved", "This also corrects cross-cutting C15's wording ('the 18 DRAT proofs assume constraints "
                 "derived from OEIS values'): the DRAT encoding has no window clauses and depends on OEIS only through "
                 "r_3(211) = 43."),
    "BG-X-026": ("resolved", "This corrects cross-cutting C19's 'first beats base-3 at N = 52,406': with arbitrary "
                 "translates the first win is at 51,219 (V_extra-construction V20; LO re-check 2026-11-30); 52,406 "
                 "holds for bottom or symmetric windows."),
    "UP-X-042": ("resolved", "This corrects cross-cutting C4's '29 Nov 2026' to '28 Nov 2026 21:31 PT (29 Nov 05:31 "
                 "UTC)'; Zenodo's publication_date field says 29 Nov."),
    "KR-X-003": ("resolved", "This qualifies cross-cutting C17 ('the earliest print of the remark is Er76g p.288'): "
                 "Er75b p.307 (1975 imprint) prints the question earlier as a joint Erdos-Szemeredi conjecture; Er76g "
                 "p.288 is the earliest located print of the remark credited to Szemeredi. The Er75b OCR is partly "
                 "illegible (KR problems)."),
}

# Conflicts between the cross-cutting resolutions C1-C22 of the task and later evidence that no
# input row records as such.  Each becomes an origin 'M1-C-nnn'.
C_RESOLUTION_CONFLICTS = [
    {"topic": "Cross-cutting C4 understates how much of Kiral's Raghavan errata has been checked",
     "side_a": "C4: of Kiral's Raghavan errata only the Theorem 4.9 counterexample was checked (note 21)",
     "side_b": "Note 26b (IU-X-003; IU-C rows on the errata): all three errata hold on a re-read of Raghavan v3 "
               "(Theorem 4.9 false as printed; Bohr-regularity constants 100 and 1/(100d) versus Schoen-Sisask's 12 "
               "and 1/(12d); Lemma 4.4's proof gives 1+200c and applies Lemma 4.3 to u*u), plus a fourth minor slip; "
               "Kiral's new steps re-derive on one Claude-family reading",
     "resolution": "C4 is superseded on this point by note 26b. Kiral's main claim stays unverified (partly "
                   "verified; Raghavan's Lemmas 4.5-4.8 unchecked; correlated same-family check).",
     "status": "resolved",
     "evidence": f"{REL_NOTES}/26b_imported_upper_structural_claims_novelty.md §1.4-1.6; IU-X-003",
     "cluster": "M1-cross-cutting"},
    {"topic": "Upper bound of beta_5(6) = alpha_{5,6} = 11/17: open (Neon mapper) or confirmed (mcode mapper)",
     "side_a": "XNE (XM_neon §2, XNE-G-042): the lower bound is verified; the upper certificate was not replayed "
               "outside the Gemini lane, so the value stays open",
     "side_b": "XMC check A (XM_mcode §2): our own exact code reaches the Bellman-Ford fixpoint at 11/17 on "
               "7,316,300 states and 13,606,518 edges; the control 16/25 does not converge; the period-34 witness "
               "avoids every 5-AP of step <= 6",
     "resolution": "The upper bound is confirmed by an exact recomputation in workflow 2 (XMC check A); the two "
                   "mappers wrote at the same time and XNE did not see it. Label numerical (exact), not "
                   "certificate-checked: same-family code, no third-family replay. Neon (C17) and MCode both report "
                   "the value; it is absent from the Raff-Zeilberger table and OEIS (new to our knowledge).",
     "status": "resolved",
     "evidence": f"{REL_NOTES}/reconciled/XM_mcode.md §2; {REL_NOTES}/reconciled/XM_neon.md §2; XMC-C-046; "
                 "XNE-C-042; XNE-G-042",
     "cluster": "M1-cross-mapper"},
]

# Headline claims for 93_CLAIMS.md: (local ID of a row in the claim, optional note).
HEADLINE = [
    ("BG-C-081", "(cross-cutting C8)"), ("FA-C-026", ""), ("FA-C-041", "(C10)"), ("SC-C-183", "(C12)"),
    ("FV-C-008", ""), ("KR-C-026", "(C12)"), ("FV-C-010", "(C12)"), ("UP-C-024", "(C2)"), ("IU-C-035", "(C1)"),
    ("UP-C-050", "(C2)"), ("UP-C-057", "(C3)"), ("UP-C-056", "(C3)"), ("UP-C-077", "(C4)"), ("UP-C-113", ""),
    ("BG-C-093", "(C6)"), ("UP-C-117", "(C5)"), ("AC-C-127", "(C5)"), ("UP-C-118", "(C5)"), ("UP-C-119", "(C5)"),
    ("IL-C-001", "(C5)"), ("UP-C-122", "(C5)"), ("AC-C-033", "(C5)"), ("BG-C-026", "(C19)"), ("LO-C-054", "(C19)"),
    ("CO-C-025", "(C19)"), ("LO-C-078", "(C19)"), ("CO-C-106", "(C19; 51,219 with translates)"),
    ("UP-C-128", ""), ("UP-C-129", ""), ("UP-C-130", ""), ("KR-C-004", ""), ("UP-C-093", "(C13)"),
    ("UP-C-094", "(C13)"), ("FA-C-028", "(C13)"), ("UP-C-131", "(C9)"), ("FA-C-139", "(C9; refuted row kept)"),
    ("KR-C-050", ""), ("UP-C-114", "(C17)"), ("KR-C-057", "(C17)"), ("KR-C-159", "(C17; refuted row kept)"),
    ("FA-C-017", "(C7)"), ("UP-C-133", "(C20)"), ("CO-C-001", "(C14)"), ("UP-C-138", "(C14, C15)"),
    ("CO-C-006", "(C14)"), ("CO-C-007", "(C14)"), ("CO-C-009", "(C14)"), ("CO-C-008", "(C14)"),
    ("CO-C-161", "(C16)"), ("CO-C-164", "(C16)"), ("PL-C-003", "(C16; note 27)"), ("CO-C-167", "(C16)"),
    ("AC-C-003", "(C21)"), ("AC-C-004", "(C21)"), ("BG-C-204", "(C11)"), ("ML-C-111", "(C18)"),
    ("CO-C-060", "(C22)"), ("ML-C-109", ""),
]

# Facts for the cross-model consensus table in 92: (label, our local ID or None, regex over a map
# row's dedup_key and model_claim, text for our column when no ledger row exists).
FACTS = [
    ("#142 is open (teorth database; the site shows no status label since 6 Oct 2026)", "FA-C-026",
     r"STATUS\|k=\*\|erdos-142|#142 (is |remains )?open|\b142\b.{0,40}\bopen\b", None),
    ("Prize: $10000 shown (Er81); Er97c offered $1000; payer Combinatorics Foundation", "FA-C-041",
     r"\$ ?10,?000|\$ ?1,?000\b|prize", None),
    ("formal-conjectures erdos_142 is vacuous (answer := r closes it)", "SC-C-183",
     r"vacuous (statement|formal|theorem|headline)|answer ?:= ?r\b|IsEquivalent\.refl|tautolog|erdos_142.{0,40}vacu|vacu.{0,40}erdos_142",
     None),
    ("formal-conjectures erdos_142 lacks 3 <= k", "SC-C-183", r"3 ?<= ?k|lacks 3|3 ≤ k|hk ?: ?3", None),
    ("r_1 convention: formal-conjectures N, OpenAI and #8176 0", "FV-C-010",
     r"r_1\(N\)|r_1 ?= ?(0|N)\b|maxCard_one|extremalNumber 1 N|\br 1 N\b", None),
    ("Kelley-Meka: refereed exponent 1/12", "UP-C-024", r"\b1/12\b", None),
    ("Bloom-Sisask exposition: 1/11 only in arXiv v1/v2 abstracts; 1/12 published", "IU-C-035", r"\b1/11\b", None),
    ("Bloom-Sisask 1/9 is an unrefereed single-version preprint", "UP-C-050", r"\b1/9\b|2309\.02353", None),
    ("Raghavan v3 Thm 1.4 has (log log N)^(-1/6); abstract -1; unrefereed", "UP-C-057",
     r"Raghavan|2603\.27045", None),
    ("Kiral's loss-free 1/6 is AI-generated and unverified", "UP-C-077", r"Kiral|Kıral|24643030", None),
    ("k=3 window: [1/12, 1/2] refereed; [1/6, 1/2] with Raghavan", "UP-C-113",
     r"window|\[1/6, ?1/2\]|\[1/12, ?1/2\]|1/6 ?<=", None),
    ("Behrend: C = 2 sqrt(2 ln 2) = 2.354820", "UP-C-117", r"Behrend1946|2\.3548|2 ?sqrt ?\(?2 ?ln ?2", None),
    ("EHPS: C = 2 sqrt(ln(24/7)) = 2.220039 (accepted per authors; no DOI)", "UP-C-118",
     r"EHPS|2\.22003|24/7|2406\.12290", None),
    ("555tery: any C > 2.219010 (claimed; no independent replay)", "IL-C-001", r"555tery|2\.21901|250/73", None),
    ("Strjker: 2.219927, weaker than 555tery (claimed)", "UP-C-122", r"Strjker|Strijker|2\.21992", None),
    ("Hunter (Jan 2024) first improved Behrend's constant", "AC-C-127",
     r"Hunter.{0,80}(first|2\.70|2\.25|break|improv)|2401\.16106", None),
    ("Green-Tao: r_4(N) << N/(log N)^c (refereed k=4 record)", "UP-C-128", r"Green.?Tao|\br_4\(N\)|k=4\|upper", None),
    ("Leng-Sah-Sawhney: k=5 refereed; k>=6 arXiv only", "UP-C-130", r"Leng.Sah|\bLSS\b|2402\.17995|2312\.10776",
     None),
    ("Gowers' c_k = 2^(-2^(k+9)) is explicit", "KR-C-004", r"Gowers", None),
    ("OpenAI family 159 Thm 1.1 is paper-only", "UP-C-093",
     r"OpenAI(?! Codex)|family ?159|Quasipolynomial Bounds|openai/math", None),
    ("OpenAI Lean: (log log N)^(1+eta) for all k; comparator checks #3 only", "UP-C-094",
     r"log log N\)?\^\(?1 ?\+|QDT|QuantitativeDensity|ErdosReciprocal|comparator", None),
    ("#3: teorth 'open (Lean)'; formal-conjectures 'research solved'", "FA-C-028",
     r"STATUS\|k=\*\|erdos-3|#3\b.{0,40}(open|solved|proved)|open \(Lean\)", None),
    ("Rankin/O'Bryant lower exponent 1/ceil(log2 k) (Er73's 1/(k-1) is a misprint)", "UP-C-131",
     r"Rankin|1/ceil\(log2 ?k\)|1/\(k-1\)", None),
    ("Ratio question open; thresholds 4097 (refereed) / 513 / 65", "UP-C-114",
     r"r_k/r_\(?k\+1|r_j/r_\(?j\+1|r_3 ?= ?o\(r_|ratio question|ratio remark|\b4097\b|\b2048\b", None),
    ("Dyadic criterion: #3(k) iff sum r_k(2^m)/2^m < infinity", "FA-C-017",
     r"dyadic criterion|#3.{0,60}\b(iff|equivalen)|r_k\(2\^m\)/2\^m", None),
    ("Morris-Ortega-Rue: log2 #(k-AP-free subsets) = Theta(r_k)", "UP-C-133",
     r"\bMOR\b|Morris|Ortega|Cameron.Erd", None),
    ("r_3 known exactly to N = 211; r_3(211) = 43", "CO-C-001", r"\b211\b|A003002", None),
    ("r_3(212) in {43, 44} (Ergezer; closure uncertified)", "UP-C-138", r"\b212\b|Ergezer", None),
    ("r_4(142) = 58, r_5(115) = 67, r_6(147) = 95", "CO-C-006",
     r"r_4\(142\)|\(142\) ?= ?58|r_5\(115\)|\(115\) ?= ?67|\(147\) ?= ?95|A003003|A003004|A003005", None),
    ("beta_3(D) for D = 1..13 (2/3 ... 6/19)", "CO-C-161", r"56/177|4/11", None),
    ("beta_3(D) = 6/19 for 13 <= D <= 18 (published to D = 17)", "CO-C-164", r"\b6/19\b", None),
    ("beta_3(D) = 8/27 for 19 <= D <= 26 (note 27)", "PL-C-003", r"\b8/27\b", None),
    ("beta_3 at cutoff 27: [2/7, 517/1746], later 25/86 (unchecked)", "CO-C-167",
     r"517/1746|25/86|16/55|cutoff 27|\[27\]", None),
    ("Cap-set capacity: Lu 2.2292, LaVerdi 2.2296*, upper 2.756", "AC-C-003",
     r"cap.?set|2\.229|2\.756|2\.2202", None),
    ("JLLOS corners: 1/600 ([N]^2, abelian), 1/178 (F_2^n), 1/1200 (nonabelian)", "BG-C-204",
     r"JLLOS|1/600|1/178|corners? (theorem|bound|exponent|upper)", None),
    ("Whether r_k has any asymptotic (regular variation) is open", "ML-C-111",
     r"regular(ly)? vari|\bRV\b|asymptotic (exist|formula exist)|exist.{0,20}asymptotic", None),
    ("Submultiplicativity of r_3 fails at N = 9", "CO-C-060", r"submultiplic", None),
    ("Base-3 counting ratio: limit points fill [1, 1.548563]", "ML-C-109", r"1\.5485|1\.2915|Salem.Spencer", None),
    ("Behrend-versus-base-3 crossovers depend on the construction family", "LO-C-078",
     r"crossover|first (beats?|overtakes)|first wins? (over|against)|174,?104|52,?406|51,?219|27\^11|3\^33|Behrend horizon", None),
    ("GGK Theorem 4.18 is false as stated (proof version valid)", "CO-C-025", r"4\.18", None),
    ("Torus-slice wall: per-coordinate efficiency <= 0.841434 for fixed blocks", "BG-C-026",
     r"\bwall\b|J_inf|0\.8414|1\.1752", None),
    ("alpha_{5,6} = beta_5(6) = 11/17 (new to our knowledge)", None, r"11/17",
     "states (XMC check A; no ledger row)"),
    ("OEIS content is CC BY-SA 4.0 (not CC-BY-NC)", None, r"OEIS.{0,60}(CC|licen)|(CC.?BY|licen).{0,60}OEIS",
     "states (glm-a check; no ledger row)"),
    ("The GLM repository's grammar-patched #142 statement is vacuous (Mazzanti)", None,
     r"\bP10\b|Mazzanti|Erdos142Patched|Formula grammar|patched statement",
     "states (glm-a; derived; M1 read of the grammar)"),
    ("s_3(N) <= 2 sqrt(N) for all N (Neon; Lean not rebuilt)", None,
     r"s_3\(N\) ?<= ?2 ?sqrt|<= ?2 ?sqrt ?\(?N|Theta\(sqrt ?\(?N|Base4Saturation|s_3.{0,30}sqrt",
     "open (09 item 18; not rebuilt)"),
]



# ------------------------------------------------------------------------- claims merge
def load_claims(rec):
    rows = []
    for f in sorted(rec.glob("*_claims.csv")):
        for r in load_csv(f):
            r["_file"] = f.name
            rows.append(r)
    return rows


def load_decisions(rec):
    path = rec / "merge_decisions.csv"
    if not path.exists():
        return []
    return load_csv(path)


def split_resolution(variants):
    """Rule-based resolution for a claim group whose rows differ in tag, qualifier class or
    verify_status.  Returns (status, text) or (None, text) when a manual decision is needed."""
    tags = {v["tag"] for v in variants}
    qcs = {v["qc"] for v in variants}
    vss = {v["vs"] for v in variants}
    parts, manual = [], False
    if len(tags) > 1:
        manual = True
        parts.append("The clusters tagged the same claim differently (" + " vs ".join(sorted(tags)) + ").")
    if len(qcs) > 1:
        q = qcs
        if q <= {"peer-reviewed", "this dossier"}:
            parts.append("Qualifier: the statement is derived in this dossier from refereed inputs; "
                         "'peer-reviewed' describes the inputs, 'this dossier' the derivation.")
        elif q <= {"primary", "secondary"}:
            parts.append("Tier: the source is the primary record of its own wording and a secondary "
                         "source for the underlying fact; both tiers are correct for their reading.")
        elif q <= {"exact", "approximation"}:
            parts.append("Qualifier: exact comparisons (integers, fractions) versus decimal displays "
                         "of the same values.")
        elif q <= {"preprint", "another model"}:
            parts.append("Qualifier: an AI-generated public preprint is a preprint, not another "
                         "model's project file (00 §(a)); 'preprint' is used.")
        elif q <= {"preprint", "other"} or q <= {"primary", "other"} or q <= {"peer-reviewed", "other"}:
            parts.append("Qualifier: one row gave a free-text qualifier outside the 00 §(a) list; "
                         "no disagreement about the claim.")
        else:
            manual = True
            parts.append("The clusters disagree on the qualifier (" + " vs ".join(sorted(qcs)) + ").")
    if len(vss) > 1:
        v = vss
        if v <= {"confirmed", "not-checked", "corrected"}:
            if "not-checked" in v:
                parts.append("Evidence order: the confirmed or corrected verdict (a ledger or a primary "
                             "re-check) governs; 'not-checked' only records that one cluster did not check.")
            if {"confirmed", "corrected"} <= v:
                parts.append("'corrected' records that one cluster's source note had erred; the corrected "
                             "content and the confirmed content agree.")
        elif v <= {"unverified", "not-checked"}:
            parts.append("Neither row was checked; both mean unverified.")
        else:
            manual = True
            parts.append("The clusters disagree on the verify status (" + " vs ".join(sorted(vss)) + ").")
    return (None if manual else "resolved"), " ".join(parts)


def build_claims(claims, decisions):
    by_id = {r["local_id"]: r for r in claims}
    uf = UF()
    for r in claims:
        uf.find(r["local_id"])
    nk_groups = collections.defaultdict(list)
    for r in claims:
        nk_groups[norm_key(r["dedup_key"])].append(r["local_id"])
    for ids in nk_groups.values():
        for x in ids[1:]:
            uf.union(ids[0], x)
    xpairs = []
    for d in decisions:
        if d.get("kind") != "claim":
            continue
        a, b = d["id_a"], d["id_b"]
        if a not in by_id or b not in by_id:
            print("WARNING: decision refers to unknown claim", a, b, file=sys.stderr)
            continue
        if d["decision"] == "merge":
            uf.union(a, b)
        elif d["decision"] == "conflict":
            xpairs.append((a, b, d["reason"]))
    groups = collections.defaultdict(list)
    for r in claims:
        groups[uf.find(r["local_id"])].append(r)

    globals_ = []
    split_conflicts = []
    for anchor, rows in groups.items():
        rows = sorted(rows, key=lambda r: r["local_id"])
        grp_rep = pick_rep(rows)
        subs = collections.defaultdict(list)
        for r in rows:
            subs[(r["claim_tag"], qclass(r), r["verify_status"])].append(r)
        sub_list = []
        for sig in sorted(subs, key=lambda s: (CLAIM_TAGS.index(s[0]) if s[0] in CLAIM_TAGS else 9,
                                               s[1], VERIFY.index(s[2]) if s[2] in VERIFY else 9)):
            srows = subs[sig]
            rep = pick_rep(srows)
            labels = collections.OrderedDict()
            for r in srows:
                labels.setdefault(r["glm_label"], []).append(r["local_id"])
            if len(labels) == 1:
                glm = next(iter(labels))
                label_note = ""
            else:
                glm = canonical_glm_label(sig[0], sig[1], sig[2], rep["glm_label"])
                label_note = ("glm_label variants: " + "; ".join(
                    f"{lab} ({', '.join(ids)})" for lab, ids in labels.items())
                    + f"; set to '{glm}' by the M1 mapping rule (95 register, label-mapping row).")
            others = [r for r in srows if r is not rep]
            quals = [rep["qualifier"]] + [r["qualifier"] for r in others if r["qualifier"] != rep["qualifier"]]
            qual = rep["qualifier"]
            extra_q = [q for q in dict.fromkeys(quals[1:]) if q]
            if extra_q:
                qual = (qual + " [variants: " + " | ".join(extra_q) + "]").strip()
            notes = [f"[{rep['local_id']}] {rep['correction_note']}".strip()] if rep["correction_note"] else []
            for r in others:
                if r["correction_note"] and r["correction_note"] != rep["correction_note"]:
                    notes.append(f"[{r['local_id']}] {r['correction_note']}")
            if label_note:
                notes.append(label_note)
            if len(srows) > 1:
                notes.insert(0, f"Merged {len(srows)} rows; statement from {rep['local_id']}.")
            fals = [rep["falsifier"]] + [f"[{r['local_id']}] {r['falsifier']}" for r in others
                                         if r["falsifier"] and r["falsifier"] != rep["falsifier"]]
            g = {
                "anchor": anchor, "group_rep": grp_rep, "rep": rep, "rows": srows, "sig": sig,
                "dedup_key": rep["dedup_key"], "statement": rep["statement"],
                "claim_tag": sig[0], "qualifier": qual, "glm_label": glm,
                "verify_status": sig[2], "correction_note": " || ".join(n for n in notes if n),
                "sources": split_join([r["sources"] for r in srows]),
                "where_in_dossier": split_join([r["where_in_dossier"] for r in srows]),
                "falsifier": " || ".join(f for f in fals if f),
                "merged_from": "; ".join(r["local_id"] for r in srows),
                "clusters": split_join([r["cluster"] for r in srows]),
                "label_variants": len(labels) > 1,
            }
            sub_list.append(g)
        globals_.extend(sub_list)
        if len(sub_list) > 1:
            split_conflicts.append((anchor, grp_rep, sub_list))

    def sort_key(g):
        t, k, _f, _s, _c = parse_key(g["group_rep"]["dedup_key"])
        return (type_sort(t), k_sort(k), norm_key(g["group_rep"]["dedup_key"]),
                CLAIM_TAGS.index(g["claim_tag"]) if g["claim_tag"] in CLAIM_TAGS else 9,
                g["sig"][1], VERIFY.index(g["verify_status"]) if g["verify_status"] in VERIFY else 9,
                g["rep"]["local_id"])

    globals_.sort(key=sort_key)
    for i, g in enumerate(globals_, 1):
        g["global_id"] = f"E142-C-{i:04d}"
    local_to_global = {}
    for g in globals_:
        for r in g["rows"]:
            local_to_global[r["local_id"]] = g["global_id"]

    gen_conflicts = []
    for anchor, grp_rep, subs in sorted(split_conflicts, key=lambda x: x[2][0]["global_id"]):
        variants = [{"gid": s["global_id"], "tag": s["claim_tag"], "qc": s["sig"][1],
                     "vs": s["verify_status"], "ids": s["merged_from"]} for s in subs]
        status, text = split_resolution(variants)
        key = min(r["local_id"] for s in subs for r in s["rows"])
        if key in SPLIT_OVERRIDES:
            status, extra = SPLIT_OVERRIDES[key]
            text = (text + " " + extra).strip()
        if status is None:
            status = "open"
            text += " No manual resolution recorded; left open."

        def desc(v):
            return f"{v['gid']}: {v['tag']}, {v['qc'] or 'no qualifier'}, {v['vs']} ({v['ids']})"
        gen_conflicts.append({
            "local_id": f"M1-S-{key}",
            "topic": "Same claim, different tag/qualifier/status: " + parse_key(grp_rep["dedup_key"])[4][:140],
            "side_a": desc(variants[0]),
            "side_b": " ; ".join(desc(v) for v in variants[1:]),
            "resolution": text, "status": status,
            "evidence": f"{REL_NOTES}/93_claims_ledger.csv; {REL_NOTES}/reconciled/merge_decisions.csv",
            "cluster": "M1-claims-merge", "_anchor": key})
    for a, b, reason in xpairs:
        key = f"{a}|{b}" if a < b else f"{b}|{a}"
        status, text = PAIR_OVERRIDES.get(key, ("open", "No manual resolution recorded."))
        ga, gb = local_to_global[a], local_to_global[b]
        ra, rb = by_id[a], by_id[b]
        gen_conflicts.append({
            "local_id": "M1-P-" + key.replace("|", "+"),
            "topic": "Near-duplicate claims that disagree: " + reason[:160],
            "side_a": f"{ga} ({a}): {ra['claim_tag']}, {ra['qualifier']}, {ra['verify_status']}",
            "side_b": f"{gb} ({b}): {rb['claim_tag']}, {rb['qualifier']}, {rb['verify_status']}",
            "resolution": text, "status": status,
            "evidence": f"{REL_NOTES}/reconciled/merge_decisions.csv ({a} vs {b})",
            "cluster": "M1-claims-merge", "_anchor": key})
    for i, c in enumerate(C_RESOLUTION_CONFLICTS, 1):
        row = dict(c)
        row["local_id"] = f"M1-C-{i:03d}"
        row["_anchor"] = row["local_id"]
        gen_conflicts.append(row)
    label_claims = [g["global_id"] for g in globals_ if g["label_variants"]]
    if label_claims:
        gen_conflicts.append({
            "local_id": "M1-L-labels",
            "topic": "glm_label mapping differs between cluster reconcilers for the same claim",
            "side_a": "Some clusters map refereed paper proofs to 'paper-only', third-party kernel checks "
                      "to 'proof-checked' or documentary facts to 'reported'",
            "side_b": "The UP-cluster rule (R_k3-upper_digest deviation (c)): refereed and confirmed -> "
                      "verified; arXiv-only -> paper-only; dossier derivations -> derived; kernel checks "
                      "not replayed by us -> reported",
            "resolution": "For the " + str(len(label_claims)) + " merged global claims whose rows disagree "
                          "on glm_label, 93_claims_ledger.csv applies the UP rule and keeps every variant in "
                          "correction_note: " + ", ".join(label_claims) + ".",
            "status": "resolved",
            "evidence": f"{REL_NOTES}/reconciled/R_k3-upper_digest.md §0 (c); {REL_NOTES}/93_claims_ledger.csv",
            "cluster": "M1-claims-merge", "_anchor": "label-mapping"})
    return globals_, local_to_global, gen_conflicts


# ------------------------------------------------------------------------- maps
def load_maps(rec):
    rows = []
    for f in sorted(rec.glob("X*_map.csv")):
        for r in load_csv(f):
            r["_prefix"] = f.name.split("_")[0]
            rows.append(r)
    return rows


def match_maps(maps, claims, local_to_global, globals_by_id):
    """Link each map row to a global claim: exact normalized key first, then wording."""
    nk_to_globals = collections.defaultdict(list)
    for r in claims:
        g = local_to_global[r["local_id"]]
        k = norm_key(r["dedup_key"])
        if g not in nk_to_globals[k]:
            nk_to_globals[k].append(g)
    docs = [collections.Counter(tokens(r["statement"]) + tokens(r["dedup_key"]) * 2) for r in claims]
    vecs, idf = tfidf(docs)
    inv = collections.defaultdict(list)
    for i, v in enumerate(vecs):
        for w, x in v.items():
            inv[w].append((i, x))
    out = []
    for m in maps:
        k = norm_key(m["dedup_key"])
        if k in nk_to_globals:
            out.append((nk_to_globals[k][0], "key"))
            continue
        q = vec_for(collections.Counter(tokens(m["model_claim"]) + tokens(m["dedup_key"]) * 2), idf)
        acc = collections.defaultdict(float)
        for w, x in q.items():
            for j, y in inv.get(w, ()):
                acc[j] += x * y
        best = max(acc.items(), key=lambda kv: kv[1], default=(None, 0.0))
        mt, mk = parse_key(m["dedup_key"])[0], parse_key(m["dedup_key"])[1]
        if best[0] is not None:
            ct, ck = parse_key(claims[best[0]]["dedup_key"])[0], parse_key(claims[best[0]]["dedup_key"])[1]
            same_tk = (mt == ct and mk.lower() == ck.lower())
            if best[1] >= 0.62 or (best[1] >= 0.5 and same_tk):
                out.append((local_to_global[claims[best[0]]["local_id"]], f"wording {best[1]:.2f}"))
                continue
        out.append(("", ""))
    return out


def decision_word(md):
    s = md.strip().lower()
    if s.startswith("not adopted"):
        return "not adopted"
    if s.startswith("adopted") or s.startswith("merged"):
        return "adopted"
    if s.startswith("open"):
        return "open"
    if s.startswith("reverted"):
        return "reverted"
    return "open"


# ------------------------------------------------------------------------- conflicts merge
def load_conflicts(rec, notes):
    rows = []
    for f in sorted(rec.glob("*_conflicts.csv")):
        for r in load_csv(f):
            r["_file"] = f.name
            rows.append(r)
    c90 = notes / "90_completeness_critique.md"
    if c90.exists():
        for r in load_critique90(c90):
            r["_file"] = "90_completeness_critique.md"
            rows.append(r)
    return rows


def norm_conflict(r):
    return "|".join(re.sub(r"[^a-z0-9/.]+", " ", norm_text(r[x]).lower()).strip()
                    for x in ("topic", "side_a", "side_b"))


WITHDRAW_RE = re.compile(r"[^.;]*withdr[^.;]*", re.I)


def withdrawn_phrases(r):
    found = []
    for field in ("resolution", "side_a", "side_b", "evidence"):
        for m in WITHDRAW_RE.finditer(r.get(field, "")):
            p = m.group(0).strip(" ()")
            if p and p not in found:
                found.append(p)
    return found


def conflict_candidates(conf):
    docs = [collections.Counter(tokens(r["topic"]) * 3 + tokens(r["side_a"]) + tokens(r["side_b"]))
            for r in conf]
    vecs, _ = tfidf(docs)
    pairs = all_pairs(vecs, 0.42)
    return [(conf[i]["local_id"], conf[j]["local_id"], round(s, 3)) for (i, j), s in sorted(pairs.items())]


def build_conflicts(conf, decisions):
    by_id = {r["local_id"]: r for r in conf}
    uf = UF()
    for r in conf:
        uf.find(r["local_id"])
    exact = collections.defaultdict(list)
    for r in conf:
        exact[norm_conflict(r)].append(r["local_id"])
    for ids in exact.values():
        for x in ids[1:]:
            uf.union(ids[0], x)
    for d in decisions:
        if d.get("kind") != "conflict" or d["decision"] != "merge":
            continue
        if d["id_a"] in by_id and d["id_b"] in by_id:
            uf.union(d["id_a"], d["id_b"])
        else:
            print("WARNING: conflict decision refers to unknown row", d["id_a"], d["id_b"], file=sys.stderr)
    groups = collections.defaultdict(list)
    for r in conf:
        groups[uf.find(r["local_id"])].append(r)
    out = []
    for anchor, rows in groups.items():
        rows = sorted(rows, key=lambda r: (-tier_of(r["local_id"]), r["local_id"]))
        rep = rows[0]
        status = rep["status"] if rep["status"] in CONFLICT_STATUS else "open"
        resolution = rep["resolution"]
        others = [r for r in rows[1:] if r["status"] != status]
        if others:
            resolution += " (Status in other origins: " + "; ".join(
                f"{r['local_id']} {r['status']}" for r in others) + ".)"
        key = min(r["local_id"] for r in rows)
        if key in CONFLICT_OVERRIDES:
            status, extra = CONFLICT_OVERRIDES[key]
            resolution = (resolution + " M1 decision: " + extra).strip()
        wd = []
        for r in rows:
            for p in withdrawn_phrases(r):
                if p not in wd:
                    wd.append(f"{p} [{r['local_id']}]")
        out.append({
            "topic": rep["topic"], "side_a": rep["side_a"], "side_b": rep["side_b"],
            "resolution": resolution, "status": status,
            "evidence": split_join([r["evidence"] for r in rows]),
            "withdrawn_by": " | ".join(wd) if wd else "not stated",
            "origins": "; ".join(r["local_id"] for r in sorted(rows, key=lambda r: r["local_id"])),
            "_clusters": split_join([r.get("cluster", "") for r in rows]),
            "_rep": rep["local_id"], "_n": len(rows),
        })
    out.sort(key=lambda g: (CONFLICT_STATUS.index(g["status"]), g["_clusters"].split("; ")[0], g["_rep"]))
    for i, g in enumerate(out, 1):
        g["global_id"] = f"E142-X-{i:03d}"
    return out


# ------------------------------------------------------------------------- markdown helpers
def md_cell(s, limit=None):
    s = (s or "").replace("\r", " ").replace("\n", " ").replace("|", "\\|").strip()
    if limit and len(s) > limit:
        s = s[:limit - 1].rstrip() + "…"
    return s


def counts_table(title, counter, order=None):
    lines = [f"| {title} | Rows |", "|---|---:|"]
    keys = order if order else sorted(counter, key=lambda k: (-counter[k], k))
    for k in keys:
        if counter.get(k):
            lines.append(f"| {md_cell(k) or '(blank)'} | {counter[k]} |")
    for k in sorted(counter):
        if order and k not in order and counter[k]:
            lines.append(f"| {md_cell(k) or '(blank)'} | {counter[k]} |")
    lines.append(f"| **total** | **{sum(counter.values())}** |")
    return "\n".join(lines)


def replace_gen(text, name, body):
    pat = re.compile(r"(<!-- BEGIN GEN:" + re.escape(name) + r" -->)(.*?)(<!-- END GEN:" + re.escape(name) + r" -->)",
                     re.S)
    if not pat.search(text):
        print(f"WARNING: GEN:{name} markers not found", file=sys.stderr)
        return text
    return pat.sub(lambda m: m.group(1) + "\n" + body.strip() + "\n" + m.group(3), text)


# ------------------------------------------------------------------------- decisions file
def parse_review(path):
    """Review notes, one decision per line:  M ids... | reason   (merge group)
                                              X idA idB | reason  (same quantity, different values)
                                              K ids... | reason   (keep apart, with the reason)"""
    out = []
    for line in pathlib.Path(path).read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        head, _, reason = line.partition("|")
        parts = head.split()
        out.append((parts[0], parts[1:], reason.strip()))
    return out


def auto_reason(ra, rb):
    ta, ka, fa, sa, ca = parse_key(ra["dedup_key"])
    tb, kb, fb, sb, cb = parse_key(rb["dedup_key"])
    bits = []
    if ra["claim_tag"] != rb["claim_tag"]:
        bits.append(f"different claim tags ({ra['claim_tag']} vs {rb['claim_tag']})")
    if ta != tb:
        bits.append(f"different TYPE ({ta} vs {tb})")
    if ka != kb:
        bits.append(f"different k ({ka} vs {kb})")
    if srcbase(sa) != srcbase(sb):
        bits.append(f"different sources ({sa} vs {sb})")
    if fa.lower() != fb.lower():
        bits.append(f"different facets ({fa} vs {fb})")
    na, nb = numbers(ca), numbers(cb)
    if na and nb and na != nb:
        bits.append("different values (" + ", ".join(sorted(na))[:60] + " vs " + ", ".join(sorted(nb))[:60] + ")")
    if not bits:
        bits.append("different content on reading")
    return "Read both rows: " + "; ".join(bits) + "."


def build_claim_decisions(claims, review, cands):
    by_id = {r["local_id"]: r for r in claims}
    groups, xs, ks = [], [], []
    for code, ids, reason in review:
        for i in ids:
            if i not in by_id:
                raise SystemExit(f"review refers to unknown claim {i}")
        if code == "M":
            groups.append((ids, reason))
        elif code == "X":
            xs.append((ids, reason))
        elif code == "K":
            ks.append((ids, reason))
    member = {}
    for gi, (ids, _r) in enumerate(groups):
        for i in ids:
            if i in member and member[i] != gi:
                raise SystemExit(f"{i} is in two merge groups")
            member[i] = gi
    rows, seen = [], set()

    def add(a, b, decision, reason, sim="", basis=""):
        if a > b:
            a, b = b, a
        if (a, b) in seen:
            return
        seen.add((a, b))
        rows.append({"kind": "claim", "pair": f"{a} | {b}", "decision": decision, "reason": reason,
                     "id_a": a, "id_b": b, "key_a": by_id[a]["dedup_key"], "key_b": by_id[b]["dedup_key"],
                     "similarity": sim, "basis": basis})
    nk = collections.defaultdict(list)
    for r in claims:
        nk[norm_key(r["dedup_key"])].append(r["local_id"])
    for ids in nk.values():
        for x in ids[1:]:
            add(ids[0], x, "merge", "Identical dedup key after normalization (case, whitespace, dashes, "
                "superscripts, ** to ^, ln to log).", "", "exact-key")
    cand_map = {(a, b): (s, basis) for a, b, s, basis in cands}
    for ids, reason in groups:
        for x in ids[1:]:
            s, basis = cand_map.get(tuple(sorted((ids[0], x))), ("", "review"))
            add(ids[0], x, "merge", reason, s, basis or "review")
    for ids, reason in xs:
        s, basis = cand_map.get(tuple(sorted(ids[:2])), ("", "review"))
        add(ids[0], ids[1], "conflict", reason, s, basis or "review")
    for (a, b), (s, basis) in sorted(cand_map.items()):
        if (a, b) in seen:
            continue
        if a in member and member.get(b) == member[a]:
            add(a, b, "merge", groups[member[a]][1], s, basis)
            continue
        reason = None
        for ids, kr in ks:
            if a in ids and b in ids:
                reason = kr
                break
        if reason is None:
            reason = auto_reason(by_id[a], by_id[b])
        add(a, b, "keep-apart", reason, s, basis)
    return rows


def build_conflict_decisions(conf, review_path):
    """Conflict review notes use the same line format (M ids | reason; K ids | reason)."""
    by_id = {r["local_id"]: r for r in conf}
    review = parse_review(review_path) if review_path and pathlib.Path(review_path).exists() else []
    groups, ks = [], []
    for code, ids, reason in review:
        for i in ids:
            if i not in by_id:
                raise SystemExit(f"conflict review refers to unknown row {i}")
        (groups if code == "M" else ks).append((ids, reason))
    member = {}
    for gi, (ids, _r) in enumerate(groups):
        for i in ids:
            if i in member and member[i] != gi:
                raise SystemExit(f"{i} is in two conflict merge groups")
            member[i] = gi
    rows, seen = [], set()

    def add(a, b, decision, reason, sim=""):
        if a > b:
            a, b = b, a
        if (a, b) in seen:
            return
        seen.add((a, b))
        rows.append({"kind": "conflict", "pair": f"{a} | {b}", "decision": decision, "reason": reason,
                     "id_a": a, "id_b": b, "key_a": by_id[a]["topic"], "key_b": by_id[b]["topic"],
                     "similarity": sim, "basis": "review" if sim == "" else "cosine"})
    exact = collections.defaultdict(list)
    for r in conf:
        exact[norm_conflict(r)].append(r["local_id"])
    for ids in exact.values():
        for x in ids[1:]:
            add(ids[0], x, "merge", "Identical topic and sides after normalization.", "")
    cands = {(a, b): s for a, b, s in conflict_candidates(conf)}
    for ids, reason in groups:
        for x in ids[1:]:
            add(ids[0], x, "merge", reason, cands.get(tuple(sorted((ids[0], x))), ""))
    for (a, b), s in sorted(cands.items()):
        if (a, b) in seen:
            continue
        if a in member and member.get(b) == member[a]:
            add(a, b, "merge", groups[member[a]][1], s)
            continue
        reason = None
        for ids, kr in ks:
            if a in ids and b in ids:
                reason = kr
                break
        if reason is None:
            reason = ("Read both rows: different disagreements (" + md_cell(by_id[a]["topic"], 70) + " / "
                      + md_cell(by_id[b]["topic"], 70) + ").")
        add(a, b, "keep-apart", reason, s)
    return rows


DECISION_HEADER = ["pair", "decision", "reason", "kind", "id_a", "id_b", "key_a", "key_b", "similarity",
                   "basis"]


# ------------------------------------------------------------------------- rendering
def other_models_summary(entries):
    by = collections.OrderedDict()
    for coll, verdict in entries:
        by.setdefault(coll, collections.Counter())[verdict] += 1
    out = []
    for coll, c in by.items():
        vs = ",".join(f"{v}" + (f"x{n}" if n > 1 else "") for v, n in sorted(c.items()))
        out.append(f"{coll}:{vs}")
    return "; ".join(out)


LEDGER_HEADER = ["global_id", "dedup_key", "statement", "claim_tag", "qualifier", "glm_label",
                 "verify_status", "correction_note", "sources", "where_in_dossier", "falsifier",
                 "merged_from", "clusters", "other_models"]
CONFLICT_HEADER = ["global_id", "topic", "side_a", "side_b", "resolution", "status", "evidence",
                   "withdrawn_by", "origins"]
MERGELOG_HEADER = ["map_row", "model", "artifact", "claim", "dedup_key", "global_claim_id", "match_basis",
                   "verdict", "decision", "reason"]


def render_all(out, notes, rec, claims, decisions, globals_, l2g, gen_conf, conf_rows, conflicts, maps,
               links, helpers=None):
    by_gid = {g["global_id"]: g for g in globals_}
    # ---- other_models per global claim (from linked map rows)
    om = collections.defaultdict(list)
    for m, (gid, basis) in zip(maps, links):
        if gid:
            om[gid].append((COLLECTION[m["_prefix"]], m["our_verdict"]))
    ledger_rows = []
    for g in globals_:
        row = {h: g.get(h, "") for h in LEDGER_HEADER}
        row["other_models"] = other_models_summary(om.get(g["global_id"], []))
        ledger_rows.append(row)
    write_csv(out / "93_claims_ledger.csv", LEDGER_HEADER, ledger_rows)
    # ---- conflicts
    write_csv(out / "95_conflicts_register.csv", CONFLICT_HEADER, conflicts)
    # ---- merge log
    ml = []
    for m, (gid, basis) in zip(maps, links):
        dec = decision_word(m["merge_decision"])
        reason = m["merge_decision"].strip()
        if m.get("evidence"):
            reason += ". Evidence: " + m["evidence"].strip()
        if m.get("our_reference"):
            reason += ". Our reference: " + m["our_reference"].strip()
        if m.get("finding_class"):
            reason += ". Finding class: " + m["finding_class"].strip()
        ml.append({"map_row": m["local_id"], "model": m["model"], "artifact": m["artifact"],
                   "claim": m["model_claim"], "dedup_key": m["dedup_key"], "global_claim_id": gid,
                   "match_basis": basis, "verdict": m["our_verdict"], "decision": dec, "reason": reason})
    write_csv(out / "92_merge_log.csv", MERGELOG_HEADER, ml)
    stats = render_93(out, notes, rec, claims, decisions, globals_, l2g, gen_conf, links, maps)
    render_95(out, conf_rows, gen_conf, conflicts, decisions)
    render_92(out, maps, links, by_gid, globals_, l2g)
    return stats


def file_inventory(rec, pattern):
    rows = []
    for f in sorted(rec.glob(pattern)):
        n = len(load_csv(f))
        rows.append((f.name, n))
    return rows


def render_93(out, notes, rec, claims, decisions, globals_, l2g, gen_conf, links, maps):
    cd = [d for d in decisions if d.get("kind") == "claim"]
    dec_counts = collections.Counter(d["decision"] for d in cd)
    basis_counts = collections.Counter(d["basis"] for d in cd)
    n_split = sum(1 for c in gen_conf if c["local_id"].startswith("M1-S"))
    merged_groups = sum(1 for g in globals_ if len(g["rows"]) > 1)
    rows_in_merged = sum(len(g["rows"]) for g in globals_ if len(g["rows"]) > 1)
    linked = sum(1 for gid, _b in links if gid)
    by_key = collections.Counter(b.split()[0] for _g, b in links if b)
    L = [BANNER, AUTHOR, "",
         "# 93 · Merged claims ledger of the Erdős #142 dossier", "",
         "This file and its CSV twin `93_claims_ledger.csv` hold every claim recorded in the "
         "`reconciled/*_claims.csv` files (the nine cluster reconcilers, the workflow-2 research notes 25, "
         "26a, 26b and 27, the post-snapshot delta and the synthesis role; §1.1), merged into one ledger "
         "with global IDs `E142-C-0001`…. It is also the digest that carries the banner and author line "
         "for `93_claims_ledger.csv` and `reconciled/merge_decisions.csv`. "
         "Every count and table below is generated by "
         f"`{REL_NOTES}/reconciled/tools/merge_claims.py`; none was typed by hand. Paths are relative "
         "to the project root. Nothing here claims progress on #142: the problem is open "
         "(teorth database; the site shows no status since 6 Oct 2026).", "",
         "## 0. How the ledger was built", "",
         "1. **Inputs.** All `reconciled/*_claims.csv` files (table in §1.1). Each row keeps the "
         "shared schema (local_id, dedup_key, statement, claim_tag, qualifier, glm_label, "
         "verify_status, correction_note, sources, where_in_dossier, falsifier, cluster).",
         "2. **Key normalization.** Case, whitespace, Unicode minus signs and dashes, superscripts, "
         "braces, `**` → `^`, `ln` → `log`, `log_2` → `log2`, and `*` inside the content field. Rows "
         "with the same normalized key form one group.",
         "3. **Near-duplicates.** The script lists candidate pairs with different keys: (A) same TYPE, "
         "k and source base with TF-IDF cosine ≥ 0.35; (B) cosine ≥ 0.55 across everything; (C) same "
         "TYPE, k and source base with the same distinctive numbers. I read every candidate pair and "
         "every row of every connected component and logged a decision (merge, keep-apart with a "
         "reason, or conflict) in `reconciled/merge_decisions.csv`. Merges join groups. Rows with "
         "different claim types (for example documentary 'source X says Y' against paper proof 'Y "
         "holds') were kept apart, because they are different claims.",
         "4. **No silent merges.** Inside a merged group, rows that differ in claim_tag, qualifier "
         "class or verify_status become separate global claims, and one conflict row (prefix `M1-S` in "
         "the origins of `95_conflicts_register.csv`) records the disagreement and its resolution. "
         "Rows that agree are merged; their statement comes from one representative row (preferring "
         "a row re-checked on 30 Nov 2026 and a workflow-2 research note), and `merged_from`, "
         "`correction_note`, `sources`, `where_in_dossier` and `falsifier` keep every other row's content.",
         "5. **glm_label.** When merged rows disagree only on glm_label, the ledger applies one rule "
         "(the k3-upper digest's mapping: refereed and confirmed → verified; arXiv-only → paper-only; "
         "dossier derivations → derived; kernel checks not replayed by us → reported) and keeps every "
         "variant in correction_note. One register row records this mapping conflict.",
         "6. **Global IDs** run in the order (TYPE, k, key) with TYPE in the grammar order "
         "BOUND, VALUE, DENSITY, STATUS, FORMAL, COMPUTE, CONSTRUCT, HIST, SOURCE, METHOD, ANALOGY, HYP, "
         "META; rows of one merged group stay adjacent.",
         "7. **other_models** summarizes the cross-model map rows (`reconciled/X*_map.csv`) linked to the "
         "claim, as collection:verdict. A map row links by identical normalized key, or by wording "
         "(cosine ≥ 0.62, or ≥ 0.50 with the same TYPE and k). Links by wording are leads; "
         "`92_merge_log.csv` gives the basis of every link.", "",
         "**Deviations.** (a) `documentary` is a claim tag added to 00 §(a) (claims about what a source "
         "says, when something happened, or the state of a page or database). (b) The ledger adds the "
         "columns merged_from, clusters and other_models. (c) Merged qualifiers keep the variants in "
         "brackets. (d) A claim's statement is one representative wording; the other wordings stay in "
         "the cluster CSVs, named in merged_from.", "",
         "**Limits.** Near-duplicate detection is lexical, so true duplicates with very different "
         "wording can remain as separate rows (a gap, not an error: no disagreement is hidden). Links "
         "to map rows by wording can be wrong. Nothing in the inputs was re-derived here except the "
         "checks named in the cited rows; this merge adds no new mathematics.", "",
         "## 1. Counts (generated)", ""]
    inv = file_inventory(rec, "*_claims.csv")
    L += ["### 1.1 Input files", "", "| File | Rows |", "|---|---:|"]
    L += [f"| `reconciled/{n}` | {c} |" for n, c in inv]
    L += [f"| **total** | **{sum(c for _n, c in inv)}** |", ""]
    L += ["### 1.2 Merge statistics", "",
          "| Quantity | Value |", "|---|---:|",
          f"| claim rows in | {len(claims)} |",
          f"| global claims out | {len(globals_)} |",
          f"| global claims built from 2 or more rows | {merged_groups} |",
          f"| rows inside those claims | {rows_in_merged} |",
          f"| decision rows in merge_decisions.csv (kind claim) | {len(cd)} |"]
    for k in ("merge", "keep-apart", "conflict"):
        L.append(f"| … {k} | {dec_counts.get(k, 0)} |")
    for k, v in sorted(basis_counts.items()):
        L.append(f"| … basis {k or '(none)'} | {v} |")
    L += [f"| merged groups split because rows disagree (conflict rows M1-S) | {n_split} |",
          f"| map rows linked to a global claim | {linked} of {len(maps)} |"]
    for k, v in sorted(by_key.items()):
        L.append(f"| … linked by {k} | {v} |")
    L.append("")
    tag_c = collections.Counter(g["claim_tag"] for g in globals_)
    vs_c = collections.Counter(g["verify_status"] for g in globals_)
    gl_c = collections.Counter(g["glm_label"] for g in globals_)
    ty_c = collections.Counter(parse_key(g["dedup_key"])[0] for g in globals_)
    L += ["### 1.3 Global claims by claim_tag", "", counts_table("claim_tag", tag_c, CLAIM_TAGS), "",
          "### 1.4 Global claims by verify_status", "", counts_table("verify_status", vs_c, VERIFY), "",
          "### 1.5 Global claims by glm_label", "", counts_table("glm_label", gl_c, GLM_LABELS), "",
          "### 1.6 Global claims by TYPE", "", counts_table("TYPE", ty_c, TYPE_ORDER), ""]
    cross = collections.Counter((g["claim_tag"], g["verify_status"]) for g in globals_)
    L += ["### 1.7 claim_tag × verify_status", "",
          "| claim_tag | " + " | ".join(VERIFY) + " |", "|---|" + "---:|" * len(VERIFY)]
    for t in CLAIM_TAGS:
        L.append(f"| {t} | " + " | ".join(str(cross.get((t, v), 0)) for v in VERIFY) + " |")
    L.append("")
    cl_c = collections.Counter()
    for g in globals_:
        for c in g["clusters"].split("; "):
            cl_c[c] += 1
    L += ["### 1.8 Global claims touched by each cluster (a claim can count for several)", "",
          counts_table("cluster", cl_c), ""]
    # ---- headline table
    L += ["## 2. Headline claims", "",
          "The facts a reader most needs, chosen by hand and rendered from the ledger. The tag is the "
          "00 §(a) claim tag with its qualifier class; the status is verify_status. 'Source' gives the "
          "first primary identifiers of the row; the full list is in the CSV.", "",
          "| # | Global ID | Statement | Tag | Status | Source | Falsifier |", "|---:|---|---|---|---|---|---|"]
    for n, (lid, note) in enumerate(HEADLINE, 1):
        gid = l2g.get(lid)
        if not gid:
            print("WARNING: headline local id not found:", lid, file=sys.stderr)
            continue
        g = next(x for x in globals_ if x["global_id"] == gid)
        stmt = g["statement"] + (f" *{note}*" if note else "")
        src = "; ".join(g["sources"].split("; ")[:3])
        tag = g["claim_tag"] + (f" ({g['sig'][1]})" if g["sig"][1] else "")
        L.append(f"| {n} | {gid} | {md_cell(stmt)} | {md_cell(tag)} | {g['verify_status']} | "
                 f"{md_cell(src, 220)} | {md_cell(g['falsifier'].split(' || ')[0], 300)} |")
    L.append("")
    # ---- per TYPE tables
    L += ["## 3. All claims, by TYPE", "",
          "Columns: global ID; statement; claim tag (qualifier class); verify status; GLM label; "
          "local rows merged (cluster CSV IDs). Corrections, sources, falsifiers and cross-model "
          "verdicts are in `93_claims_ledger.csv`.", ""]
    by_type = collections.defaultdict(list)
    for g in globals_:
        by_type[parse_key(g["dedup_key"])[0]].append(g)
    for t in TYPE_ORDER + sorted(set(by_type) - set(TYPE_ORDER)):
        if not by_type.get(t):
            continue
        L += [f"### 3.{(TYPE_ORDER.index(t) + 1) if t in TYPE_ORDER else 99} {t} ({len(by_type[t])})", "",
              "| Global ID | Statement | Tag | Status | GLM | From |", "|---|---|---|---|---|---|"]
        for g in by_type[t]:
            tag = g["claim_tag"] + (f" ({g['sig'][1]})" if g["sig"][1] else "")
            L.append(f"| {g['global_id']} | {md_cell(g['statement'])} | {md_cell(tag)} | "
                     f"{g['verify_status']} | {g['glm_label']} | {md_cell(g['merged_from'])} |")
        L.append("")
    (out / "93_CLAIMS.md").write_text("\n".join(L) + "\n", encoding="utf-8")
    return {"claims_in": len(claims), "globals": len(globals_)}


def render_95(out, conf_rows, gen_conf, conflicts, decisions):
    src_c = collections.Counter()
    for r in conf_rows:
        src_c[r["_file"]] += 1
    st = collections.Counter(c["status"] for c in conflicts)
    cdec = collections.Counter(d["decision"] for d in decisions if d.get("kind") == "conflict")
    merged = sum(1 for c in conflicts if c["_n"] > 1)
    L = [BANNER, AUTHOR, "",
         "# 95 · Conflicts register of the Erdős #142 dossier (merged)", "",
         "Every disagreement recorded by the cluster reconcilers, the workflow-2 research notes "
         "(25, 26a, 26b, 27), the cross-model mappers and critique 90 (its §5 contradictions table), "
         "plus the conflicts that the claims merge generated, deduplicated into one register with "
         "global IDs `E142-X-001`…. The CSV twin is `95_conflicts_register.csv`; this file carries its "
         "banner and author line. Counts are generated by "
         f"`{REL_NOTES}/reconciled/tools/merge_claims.py`.", "",
         "## 0. How the register was built", "",
         "1. **Inputs.** Every `reconciled/*_conflicts.csv` row, the 32 rows C-01…C-32 of critique 90 §5 "
         "(origin IDs `90-C-xx`; their two sides were transcribed by hand from the table cell), and "
         "the rows generated by the claims merge (`M1-S-nnn`: one claim recorded with different tag, "
         "qualifier or status; `M1-P-nnn`: near-duplicate claims that disagree; `M1-L-nnn`: the glm_label "
         "mapping).",
         "2. **Deduplication.** Rows with the same normalized topic and sides merge automatically. "
         "Beyond that, the script lists candidate pairs (TF-IDF cosine ≥ 0.42 on topic and sides); I read "
         "every candidate component and logged each merge or keep-apart decision in "
         "`reconciled/merge_decisions.csv` (kind conflict). Rows merge only when they describe the same "
         "disagreement; disagreement between rows about a conflict's status is not merged away: the "
         "merged row states the status of its most recent origin and lists the other statuses.",
         "3. **Status of a merged row.** The status and resolution come from the origin with the latest "
         "evidence (research notes 25-27 > cluster reconcilers > claims-merge rows > cross-model mappers "
         "> critique 90), unless an M1 decision (marked 'M1 decision:') settles it by a check recorded in "
         "the evidence. Settled by checking, never by vote; if no check was possible the row stays open.",
         "4. **withdrawn_by** quotes every phrase of the origins that says which side withdrew; 'not "
         "stated' means no origin said.", "",
         "## 1. Counts (generated)", "",
         "| Input | Rows |", "|---|---:|"]
    for n, c in sorted(src_c.items()):
        L.append(f"| `{n}` | {c} |")
    L += [f"| claims-merge rows (M1) | {len(gen_conf)} |",
          f"| **total rows in** | **{len(conf_rows) + len(gen_conf)}** |", "",
          "| Register | Value |", "|---|---:|",
          f"| global conflicts | {len(conflicts)} |",
          f"| … built from 2 or more origins | {merged} |"]
    for k in ("merge", "keep-apart"):
        L.append(f"| conflict decisions logged: {k} | {cdec.get(k, 0)} |")
    L.append("")
    L.append(counts_table("status", st, CONFLICT_STATUS))
    L.append("")
    names = {"resolved": "Resolved", "open": "Open", "source-dependent": "Source-dependent",
             "moving-target": "Moving target", "equivocation": "Equivocation"}
    for s in CONFLICT_STATUS:
        rows = [c for c in conflicts if c["status"] == s]
        L += [f"## {CONFLICT_STATUS.index(s) + 2}. {names[s]} ({len(rows)})", ""]
        for c in rows:
            L += [f"### {c['global_id']} · {md_cell(c['topic'])}", "",
                  f"- **Side A:** {md_cell(c['side_a'])}",
                  f"- **Side B:** {md_cell(c['side_b'])}",
                  f"- **Resolution:** {md_cell(c['resolution'])}",
                  f"- **Evidence:** {md_cell(c['evidence'])}",
                  f"- **Withdrawn by:** {md_cell(c['withdrawn_by'])}",
                  f"- **Origins:** {md_cell(c['origins'])}", ""]
    (out / "95_conflicts_register.md").write_text("\n".join(L) + "\n", encoding="utf-8")


VERDICT_CELL = {"agree": "states", "partly": "states (partly)", "new-to-us": "states (new to us)",
                "unverifiable": "states (unverifiable)", "disagree": "disagrees", "error-in-model": "error"}


def render_92(out, maps, links, by_gid, globals_, l2g):
    path = out / "92_cross_model_dedup.md"
    if not path.exists():
        print("NOTE: 92_cross_model_dedup.md not found; GEN sections not filled", file=sys.stderr)
        return
    text = path.read_text(encoding="utf-8")
    colls = ["GLM", "Codex/Astra", "Opus-lane", "Neon", "mcode"]
    # counts
    vc = collections.defaultdict(collections.Counter)
    dc = collections.defaultdict(collections.Counter)
    lk = collections.Counter()
    tot = collections.Counter()
    for m, (gid, _b) in zip(maps, links):
        c = COLLECTION[m["_prefix"]]
        vc[c][m["our_verdict"]] += 1
        dc[c][decision_word(m["merge_decision"])] += 1
        tot[c] += 1
        if gid:
            lk[c] += 1
    verdicts = ["agree", "partly", "new-to-us", "unverifiable", "disagree", "error-in-model"]
    T = ["| Collection | Map rows | " + " | ".join(verdicts) + " | adopted | not adopted | open | linked to ledger |",
         "|---|---:|" + "---:|" * (len(verdicts) + 4)]
    for c in colls:
        T.append(f"| {COLLECTION_LONG[c]} | {tot[c]} | " + " | ".join(str(vc[c].get(v, 0)) for v in verdicts)
                 + f" | {dc[c].get('adopted', 0)} | {dc[c].get('not adopted', 0)} | {dc[c].get('open', 0)} | {lk[c]} |")
    T.append(f"| **all** | **{sum(tot.values())}** | " + " | ".join(
        str(sum(vc[c].get(v, 0) for c in colls)) for v in verdicts) + f" | {sum(dc[c].get('adopted', 0) for c in colls)}"
        f" | {sum(dc[c].get('not adopted', 0) for c in colls)} | {sum(dc[c].get('open', 0) for c in colls)} | {sum(lk.values())} |")
    text = replace_gen(text, "counts", "\n".join(T))
    # consensus table
    C = ["| # | Fact (our wording) | Our dossier | GLM atlas | Codex/Astra | other Opus | Neon 4 | mcode-lab |",
         "|---:|---|---|---|---|---|---|---|"]
    dbg = []
    for n, (label, lid, pattern, ours_text) in enumerate(FACTS, 1):
        gid = l2g.get(lid, "") if lid else ""
        g = by_gid.get(gid)
        if g:
            ours = f"states ({gid}; {g['claim_tag']}, {g['verify_status']})"
        else:
            ours = ours_text or "states"
        rx = re.compile(pattern, re.I)
        cells = []
        for c in colls:
            hits = [m for m in maps if COLLECTION[m["_prefix"]] == c and
                    rx.search(m["dedup_key"] + " || " + m["model_claim"])]
            if not hits:
                cells.append("silent")
                continue
            vs = []
            for m in hits:
                v = VERDICT_CELL.get(m["our_verdict"], m["our_verdict"])
                if v not in vs:
                    vs.append(v)
            cells.append("; ".join(vs) + " (" + ", ".join(m["local_id"] for m in hits[:3])
                         + (", …" if len(hits) > 3 else "") + ")")
            dbg.append((n, c, [(m["local_id"], m["our_verdict"], m["model_claim"][:120]) for m in hits]))
        C.append(f"| {n} | {md_cell(label)} | {ours} | " + " | ".join(md_cell(x) for x in cells) + " |")
    text = replace_gen(text, "consensus", "\n".join(C))
    # errors and disagreements per collection
    E = []
    for c in colls:
        rows = [m for m in maps if COLLECTION[m["_prefix"]] == c and m["our_verdict"] in ("error-in-model", "disagree")]
        E += [f"**{COLLECTION_LONG[c]}** ({len(rows)} rows)", "",
              "| Map row | Verdict | Artifact | Model claim | Evidence |", "|---|---|---|---|---|"]
        for m in rows:
            E.append(f"| {m['local_id']} | {m['our_verdict']} | {md_cell(m['artifact'], 80)} | "
                     f"{md_cell(m['model_claim'], 220)} | {md_cell(m['evidence'], 260)} |")
        E.append("")
    text = replace_gen(text, "errors", "\n".join(E))
    U = []
    for c in colls:
        rows = [m for m in maps if COLLECTION[m["_prefix"]] == c and m["our_verdict"] == "new-to-us"]
        U += [f"**{COLLECTION_LONG[c]}** ({len(rows)} rows; decision in brackets)", ""]
        for m in rows:
            U.append(f"- {m['local_id']} [{decision_word(m['merge_decision'])}]: {md_cell(m['model_claim'], 240)}")
        U.append("")
    text = replace_gen(text, "unique", "\n".join(U))
    path.write_text(text, encoding="utf-8")
    dbgp = out / "_m1_consensus_debug.txt"
    if os_environ_debug():
        with open(dbgp, "w", encoding="utf-8") as fh:
            for n, c, hits in dbg:
                fh.write(f"FACT {n} {c}\n")
                for h in hits:
                    fh.write(f"   {h}\n")


def os_environ_debug():
    import os
    return os.environ.get("M1_DEBUG") == "1"


# ------------------------------------------------------------------------- main
def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    here = pathlib.Path(__file__).resolve()
    ap.add_argument("--notes", default=str(here.parents[2]) if len(here.parents) > 2 else ".")
    ap.add_argument("--out", default=None)
    ap.add_argument("--candidates", default=None, help="write review lists to this file and stop")
    ap.add_argument("--decisions", default=None,
                    help="merge_decisions.csv to read (default: reconciled/merge_decisions.csv)")
    ap.add_argument("--build-decisions", nargs=3, metavar=("CLAIM_REVIEW", "CONFLICT_REVIEW", "OUT_CSV"),
                    help="turn the review notes into a merge_decisions.csv and stop")
    args = ap.parse_args(argv)
    notes = pathlib.Path(args.notes)
    rec = notes / "reconciled"
    out = pathlib.Path(args.out) if args.out else notes

    claims = load_claims(rec)
    decisions = load_csv(args.decisions) if args.decisions else load_decisions(rec)
    conf_rows = load_conflicts(rec, notes)
    maps = load_maps(rec)

    if args.candidates:
        cands = claim_candidates(claims)
        with open(args.candidates, "w", encoding="utf-8", newline="") as fh:
            w = csv.writer(fh, lineterminator="\r\n")
            w.writerow(["kind", "id_a", "id_b", "similarity", "basis"])
            for a, b, s, basis in cands:
                w.writerow(["claim", a, b, s, basis])
            _g, _l2g, gen_conf = build_claims(claims, decisions)
            for a, b, s in conflict_candidates(conf_rows + gen_conf):
                w.writerow(["conflict", a, b, s, "cosine"])
        print(f"claims {len(claims)}; claim candidate pairs {len(cands)} -> {args.candidates}")
        return 0

    if args.build_decisions:
        claim_review, conflict_review, out_csv = args.build_decisions
        rows = build_claim_decisions(claims, parse_review(claim_review), claim_candidates(claims))
        _g, _l2g, gen_conf = build_claims(claims, [r for r in rows])
        rows += build_conflict_decisions(conf_rows + gen_conf, conflict_review)
        write_csv(pathlib.Path(out_csv), DECISION_HEADER, rows)
        print(f"wrote {len(rows)} decision rows -> {out_csv}")
        return 0

    globals_, l2g, gen_conf = build_claims(claims, decisions)
    by_gid = {g["global_id"]: g for g in globals_}
    links = match_maps(maps, claims, l2g, by_gid)
    conf_all = conf_rows + gen_conf
    conflicts = build_conflicts(conf_all, decisions)
    render_all(out=out, notes=notes, rec=rec, claims=claims, decisions=decisions, globals_=globals_,
               l2g=l2g, gen_conf=gen_conf, conf_rows=conf_rows, conflicts=conflicts, maps=maps,
               links=links, helpers=sys.modules[__name__])
    # integrity checks: every input row lands in exactly one output row
    seen = collections.Counter(i for g in globals_ for i in g["merged_from"].split("; "))
    bad_claims = [r["local_id"] for r in claims if seen[r["local_id"]] != 1]
    seen_c = collections.Counter(i for c in conflicts for i in c["origins"].split("; "))
    bad_conf = [r["local_id"] for r in conf_all if seen_c[r["local_id"]] != 1]
    idmap = rec / "XM_glm_findings_idmap.csv"
    missing_f = []
    if idmap.exists():
        arts = " ".join(m["artifact"] for m in maps if m["_prefix"] == "XG2")
        missing_f = [r["glm_finding_id"] for r in load_csv(idmap)
                     if not re.search(r"\b" + re.escape(r["glm_finding_id"]) + r"\b", arts)]
    cand = claim_candidates(claims)
    decided = {(d["id_a"], d["id_b"]) for d in decisions if d.get("kind") == "claim"}
    undecided = [(a, b) for a, b, _s, _b in cand if tuple(sorted((a, b))) not in decided]
    cc = conflict_candidates(conf_all)
    decided_c = {(d["id_a"], d["id_b"]) for d in decisions if d.get("kind") == "conflict"}
    undecided_c = [(a, b) for a, b, _s in cc if tuple(sorted((a, b))) not in decided_c]
    print(f"claims in {len(claims)} -> global {len(globals_)}; conflicts in {len(conf_all)} -> global "
          f"{len(conflicts)}; merge-log rows {len(maps)}")
    print(f"check: claim rows not placed exactly once: {len(bad_claims)}; conflict rows not placed exactly "
          f"once: {len(bad_conf)}; FINDINGS ids missing from XG2: {len(missing_f)}; undecided claim "
          f"candidates: {len(undecided)}; undecided conflict candidates: {len(undecided_c)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
