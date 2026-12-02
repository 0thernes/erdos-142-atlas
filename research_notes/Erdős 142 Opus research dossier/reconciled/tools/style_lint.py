#!/usr/bin/env python3
# -*- coding: utf-8 -*-
# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (repo campaign, notation, terminology and style standard), 2026-12-01 PT.
"""style_lint.py: reference runner for the Erdos #142 style lint (report-only).

The rules are data. They live in a fenced block labelled ``json e142-style-rules``
inside reconciled/STYLE_lint_spec.md, or in a plain .json file with the same
content. This script only executes them.

Usage
  py -3.12 style_lint.py --spec STYLE_lint_spec.md --selftest
  py -3.12 style_lint.py --spec STYLE_lint_spec.md --root <checkout> --files README.md "papers/suite/*.md" --out <dir>

Outputs (UTF-8): hits.csv, counts.csv, mix.csv, summary.json in --out.
The exit status is 0 unless --strict is given and an error-level hit exists.
Standard library only. Python 3.10 or later.
"""
import argparse
import bisect
import csv
import fnmatch
import json
import re
import sys
from collections import Counter, defaultdict
from pathlib import Path

C_MASK = "ℭ"   # code
M_MASK = "ℳ"   # math
U_MASK = "℧"   # url, path, html

PATH_EXT = ("md|py|lean|tsv|csv|json|jsonl|txt|cpp|c|h|rs|yml|yaml|pdf|tex|html|sh|ps1|toml|bib|png|svg|zip|"
            "xz|gz|lock|cff|sha256|sexp|dot|bbl|xsd|xml|xlsx|log|out|err|cnf|lrat|drat|olean|ipynb|js|css|lua")

FENCE = re.compile(r"^[ ]{0,3}(`{3,}|~{3,})[ ]*([^\s`]*)")
GH_MATH = re.compile(r"\$`[^`\n]+`\$")
DISP_MATH = re.compile(r"(?<!\\)\$\$(?:(?!\n\s*\n).){1,6000}?\$\$", re.S)
BR_MATH = re.compile(r"\\\((?:(?!\n\s*\n).){1,2000}?\\\)|\\\[(?:(?!\n\s*\n).){1,4000}?\\\]", re.S)
INL_MATH = re.compile(r"(?<![\\$\w])\$(?![\s$])(?:\\.|[^$\\\n]|\n(?!\s*\n)){1,800}?(?<![\s\\])\$(?![\d$])")
CODE_SPAN = re.compile(r"(?<!`)(`+)(?!`)((?:[^\n]|\n(?!\s*\n)){1,1200}?)(?<!`)\1(?!`)")
HTML_COMMENT = re.compile(r"<!--.*?-->", re.S)
HTML_TAG = re.compile(r"</?[A-Za-z][A-Za-z0-9:-]*(?:\s[^<>]*)?/?>")
URL = re.compile(r"<https?://[^>\s]+>|https?://[^\s)>\]\"']+|\]\([^)\s]*(?:\s+\"[^\"]*\")?\)|^\[[^\]\n]+\]:\s*\S+", re.M)
PATH = re.compile(r"(?<![\w/])(?:[A-Za-z0-9_.\-]+/)+(?:[A-Za-z0-9_.\-]*\.(?:%s)\b|)" % PATH_EXT)
FILENAME = re.compile(r"\b[\w\-]+(?:[_\-][\w\-]+)*\.(?:%s)\b" % PATH_EXT)


def load_rules(spec_path):
    raw = Path(spec_path).read_text(encoding="utf-8")
    if spec_path.lower().endswith(".json"):
        return json.loads(raw)
    m = re.search(r"```json e142-style-rules\s*\n(.*?)\n```", raw, re.S)
    if not m:
        raise SystemExit("no ```json e142-style-rules block in %s" % spec_path)
    return json.loads(m.group(1))


class Doc:
    """One document, split into prose / math / code / url classes."""

    def __init__(self, text):
        self.text = text
        n = len(text)
        cls = bytearray(n)  # 0 prose, 1 code, 2 math, 3 url/html
        self.line_starts = [0] + [i + 1 for i, ch in enumerate(text) if ch == "\n"]
        # 1. fenced blocks
        work = list(text)
        pos = 0
        lines = text.split("\n")
        in_fence = None
        fence_info = ""
        block_start = 0
        for ln in lines:
            end = pos + len(ln)
            if in_fence is None:
                m = FENCE.match(ln)
                if m:
                    in_fence = (m.group(1)[0], len(m.group(1)))
                    fence_info = m.group(2).strip().lower()
                    block_start = pos
            else:
                m = re.match(r"^[ ]{0,3}(%s{%d,})\s*$" % (re.escape(in_fence[0]), in_fence[1]), ln)
                if m:
                    c = 2 if fence_info.startswith("math") else 1
                    for i in range(block_start, min(end, n)):
                        if text[i] != "\n":
                            cls[i] = c
                    in_fence = None
            pos = end + 1
        if in_fence is not None:  # unterminated fence: mask to end
            c = 2 if fence_info.startswith("math") else 1
            for i in range(block_start, n):
                if text[i] != "\n":
                    cls[i] = c
        for i in range(n):
            if cls[i]:
                work[i] = " " if text[i] != "\n" else "\n"
        w = "".join(work)

        def mark(rx, c, src):
            for m in rx.finditer(src):
                a, b = m.span()
                if any(cls[a:b]):
                    continue
                for i in range(a, b):
                    if text[i] != "\n":
                        cls[i] = c

        def blank(span_c):
            return "".join(" " if (cls[i] == span_c and text[i] != "\n") else w[i] for i in range(n))

        mark(HTML_COMMENT, 3, w)
        w = "".join(" " if (cls[i] and text[i] != "\n") else w[i] for i in range(n))
        mark(GH_MATH, 2, w)
        w = "".join(" " if (cls[i] and text[i] != "\n") else w[i] for i in range(n))
        mark(DISP_MATH, 2, w)
        w = "".join(" " if (cls[i] and text[i] != "\n") else w[i] for i in range(n))
        mark(CODE_SPAN, 1, w)
        w = "".join(" " if (cls[i] and text[i] != "\n") else w[i] for i in range(n))
        mark(INL_MATH, 2, w)
        w = "".join(" " if (cls[i] and text[i] != "\n") else w[i] for i in range(n))
        mark(URL, 3, w)
        mark(HTML_TAG, 3, w)
        mark(PATH, 3, w)
        mark(FILENAME, 3, w)
        self.cls = cls
        self.prose = "".join((C_MASK if cls[i] == 1 else M_MASK if cls[i] == 2 else U_MASK if cls[i] == 3 else text[i])
                             if text[i] != "\n" else "\n" for i in range(n))
        self.math = "".join(text[i] if (cls[i] == 2 or text[i] == "\n") else " " for i in range(n))
        self.code = "".join(text[i] if (cls[i] == 1 or text[i] == "\n") else " " for i in range(n))
        self.views = {"prose": self.prose, "math": self.math, "code": self.code, "raw": text}

    def lc(self, off):
        ln = bisect.bisect_right(self.line_starts, off) - 1
        return ln + 1, off - self.line_starts[ln] + 1

    def line_text(self, ln):
        a = self.line_starts[ln - 1]
        b = self.line_starts[ln] - 1 if ln < len(self.line_starts) else len(self.text)
        return self.text[a:b]


def skip_line(rule, line):
    sk = rule.get("skip_line")
    return bool(sk and re.search(sk, line))


def run_regex_rule(rule, doc):
    flags = re.M | (re.I if rule.get("ignorecase") else 0)
    rx = re.compile(rule["pattern"], flags)
    view = doc.views[rule["scope"]]
    hits = []
    for m in rx.finditer(view):
        a = m.start()
        if m.end() == a:
            continue
        ln, col = doc.lc(a)
        line = doc.line_text(ln)
        if skip_line(rule, line):
            continue
        if rule.get("skip_if_line") and re.search(rule["skip_if_line"], line):
            continue
        mt, lt = doc.text[a:m.end()].replace("\n", " ")[:80], line.strip()[:240]
        if rule.get("redact"):
            mt, lt = "[redacted]", "[redacted]"
        hits.append((rule["id"], ln, col, mt, lt))
    return hits


def run_mix_rule(rule, doc):
    view = doc.views[rule["scope"]]
    counts = {}
    first = {}
    for name, pat in rule["variants"].items():
        rx = re.compile(pat, re.M | (re.I if rule.get("ignorecase") else 0))
        ms = list(rx.finditer(view))
        counts[name] = len(ms)
        if ms:
            first[name] = doc.lc(ms[0].start())[0]
    used = [k for k, v in counts.items() if v > 0]
    non_canon = [k for k in used if k not in rule.get("canonical", [])]
    flagged = len(used) >= 2 and bool(non_canon)
    return counts, first, flagged, non_canon


def run_para_mix(rule, doc):
    hits = []
    ra = re.compile(rule["pattern_a"])
    rb = re.compile(rule["pattern_b"])
    va, vb = doc.views[rule["scope_a"]], doc.views[rule["scope_b"]]
    pos = 0
    for para in re.split(r"\n\s*\n", doc.text):
        a, b = pos, pos + len(para)
        pos = b + 2
        ma = ra.search(va[a:b])
        mb = rb.search(vb[a:b])
        if ma and mb:
            ln, col = doc.lc(a + ma.start())
            hits.append((rule["id"], ln, col, doc.text[a + ma.start():a + ma.end()][:80], doc.line_text(ln).strip()[:240]))
    return hits


def lint_text(text, rules, only=None, skip=None):
    doc = Doc(text)
    hits, mixes = [], {}
    for r in rules["rules"]:
        if only and r["id"] not in only:
            continue
        if skip and r["id"] in skip:
            continue
        k = r["kind"]
        if k == "regex":
            hits += run_regex_rule(r, doc)
        elif k == "para_mix":
            hits += run_para_mix(r, doc)
        elif k == "mix":
            mixes[r["id"]] = run_mix_rule(r, doc)
    return hits, mixes, doc


def selftest(rules):
    bad = 0
    total = 0
    for r in rules["rules"]:
        for t in r.get("tests", []):
            total += 1
            hits, mixes, _ = lint_text(t["text"], rules, only={r["id"]})
            if r["kind"] == "mix":
                counts, first, flagged, non_canon = mixes[r["id"]]
                got = 1 if flagged else 0
            else:
                got = len(hits)
            want = t["expect"]
            if got != want:
                bad += 1
                print("SELFTEST FAIL %s: got %s want %s for %r" % (r["id"], got, want, t["text"][:90].encode("ascii", "backslashreplace").decode()))
    print("selftest: %d cases, %d failures, %d rules" % (total, bad, len(rules["rules"])))
    return bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--spec", required=True)
    ap.add_argument("--root", default=".")
    ap.add_argument("--files", nargs="*", default=[])
    ap.add_argument("--out", default=None)
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--strict", action="store_true")
    ap.add_argument("--only", nargs="*", default=None)
    ap.add_argument("--no-profiles", action="store_true", help="ignore the profile table in the spec")
    a = ap.parse_args()
    rules = load_rules(a.spec)
    if a.selftest:
        sys.exit(1 if selftest(rules) else 0)
    root = Path(a.root)
    paths = []
    for pat in a.files:
        for p in sorted(root.glob(pat)):
            if p.is_file() and p not in paths:
                paths.append(p)
    sev = {r["id"]: r["severity"] for r in rules["rules"]}
    all_hits, counts, mixrows = [], defaultdict(Counter), []
    nerr = 0
    for p in paths:
        text = p.read_text(encoding="utf-8", errors="replace").replace("\r\n", "\n")
        rel = p.relative_to(root).as_posix()
        skip = set()
        if not a.no_profiles:
            for pat, prof in rules.get("assign", []):
                if fnmatch.fnmatch(rel, pat):
                    skip = set(rules.get("profiles", {}).get(prof, {}).get("disable", []))
                    break
        hits, mixes, doc = lint_text(text, rules, set(a.only) if a.only else None, skip)
        for h in hits:
            all_hits.append((rel,) + h)
            counts[rel][h[0]] += 1
            if sev.get(h[0]) == "error":
                nerr += 1
        for rid, (c, first, flagged, non_canon) in mixes.items():
            mixrows.append((rel, rid, json.dumps(c, ensure_ascii=False), flagged, ";".join(non_canon)))
        counts[rel]["_lines"] = len(doc.line_starts)
        counts[rel]["_prose_chars"] = sum(1 for c in doc.cls if c == 0)
    if a.out:
        out = Path(a.out)
        out.mkdir(parents=True, exist_ok=True)
        with open(out / "hits.csv", "w", newline="", encoding="utf-8") as f:
            w = csv.writer(f)
            w.writerow(["file", "rule", "line", "col", "match", "line_text"])
            w.writerows(all_hits)
        ids = [r["id"] for r in rules["rules"] if r["kind"] != "mix"]
        with open(out / "counts.csv", "w", newline="", encoding="utf-8") as f:
            w = csv.writer(f)
            w.writerow(["file", "lines", "prose_chars"] + ids)
            for rel in counts:
                w.writerow([rel, counts[rel]["_lines"], counts[rel]["_prose_chars"]] + [counts[rel][i] for i in ids])
        with open(out / "mix.csv", "w", newline="", encoding="utf-8") as f:
            w = csv.writer(f)
            w.writerow(["file", "rule", "variant_counts", "mixed", "non_canonical_used"])
            w.writerows(mixrows)
        summ = {"files": len(paths), "hits": len(all_hits), "error_hits": nerr,
                "by_rule": Counter(h[1] for h in all_hits), "by_file": Counter(h[0] for h in all_hits)}
        (out / "summary.json").write_text(json.dumps(summ, ensure_ascii=False, indent=1), encoding="utf-8")
    print("files=%d hits=%d error_hits=%d" % (len(paths), len(all_hits), nerr))
    if a.strict and nerr:
        sys.exit(1)


if __name__ == "__main__":
    main()
