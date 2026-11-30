"""Update the '11-page' paper-length claim to 12-page in CURRENT-STATE surfaces only.

Historical records (CHANGELOG, HARDENING_LOG, dated review notes, the run log) are left
untouched: rewriting a dated historical statement would be falsification, not maintenance.
"""
import pathlib
import re

ROOT = pathlib.Path(r"Z:\unsolved-problems-mega-atlas")
SKIP = {
    "CHANGELOG.md",
    "HARDENING_LOG.md",
    "docs/run-log.md",
    "docs/reviews/2026-11-25-redteam-hardening.md",
}
PATTERN = re.compile(r"11([ -]page)", re.IGNORECASE)

TARGETS = [
    ".zenodo.json", "AGENTS.md", "ARCHITECTURE.md", "CITATION.cff", "CLAIMS.md",
    "docs/architecture.md", "docs/DATASHEET.md", "docs/faq.md", "docs/WHITE_PAPER.md",
    "EVIDENCE.md", "README.md", "scripts/generate_fair_metadata.py",
]

changed = []
for rel in TARGETS:
    if rel in SKIP:
        continue
    path = ROOT / rel
    if not path.exists():
        print("  MISSING:", rel)
        continue
    body = path.read_text(encoding="utf-8")
    hits = PATTERN.findall(body)
    if not hits:
        continue
    new = PATTERN.sub(lambda m: "12" + m.group(1), body)
    path.write_text(new, encoding="utf-8", newline="")
    changed.append((rel, len(hits)))

for rel, n in changed:
    print(f"  updated {rel} ({n} site(s))")
print("files updated:", len(changed))
