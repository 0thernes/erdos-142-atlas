#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Find, and optionally redact, AWS-access-key-shaped literals in tracked text files.

History: the first version (a71ded0) replaced one literal once and then rewrote
its own OLD string, so OLD == NEW and it became a no-op; its ROOT was scripts/,
so it never walked the repository (OI28). This version walks the repository root,
matches the token shape with a regex, and reports by default. Pass --apply to
rewrite matches to 'AKIA<redacted>'. Paths allowed by .gitleaks.toml are skipped.
Standard library only.
"""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TEXT = {".md", ".tsv", ".csv", ".json", ".py", ".txt", ".html", ".xml", ".yaml", ".yml", ".cff", ".toml"}
TOKEN = re.compile(r"AKIA[0-9A-Z]{16}")
ALLOW = re.compile(r"AKIACX8A{15}")  # same allowlist regex as .gitleaks.toml


def tracked():
    out = subprocess.run(["git", "ls-files", "-z"], cwd=ROOT, capture_output=True, check=True).stdout
    return [ROOT / p for p in out.decode("utf-8").split("\0") if p]


def main(apply=False):
    hits = 0
    for p in tracked():
        if p.suffix.lower() not in TEXT or not p.is_file():
            continue
        try:
            t = p.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            continue
        found = [m for m in TOKEN.findall(t) if not ALLOW.fullmatch(m)]
        if not found:
            continue
        hits += len(found)
        print(f"{p.relative_to(ROOT)}: {len(found)}")
        if apply:
            p.write_text(TOKEN.sub(lambda m: m.group(0) if ALLOW.fullmatch(m.group(0)) else "AKIA<redacted>", t), encoding="utf-8", newline="")
    print(f"{'redacted' if apply else 'found'} {hits} literal(s)")
    return 1 if hits and not apply else 0


if __name__ == "__main__":
    sys.exit(main("--apply" in sys.argv))
