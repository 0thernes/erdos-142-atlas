# SPDX-License-Identifier: Apache-2.0
"""Refresh the claim table and the counts line in seats/grok-report.md from build.py outputs."""
import json, os, re
H = os.path.dirname(os.path.abspath(__file__)); P = os.path.join(H, "..", "..", "seats", "grok-report.md")
S = json.load(open(os.path.join(H, "build_summary.json"))); T = open(os.path.join(H, "report_table.md")).read()
t = open(P).read()
a = t.index("## 1. Claim table\n\n") + len("## 1. Claim table\n\n"); b = t.index("\n## 2.")
t = t[:a] + T + t[b:]
cnt = f"**Counts.** {S['rows']} rows. By class: " + ", ".join(f"{k} {v}" for k, v in S['by_class'].items()) + ". By label: " + ", ".join(f"{k} {v}" for k, v in S['by_label'].items()) + "."
t = re.sub(r"(?m)^\*\*Counts\.\*\*.*$", cnt, t)
open(P, "w").write(t); print(cnt)
