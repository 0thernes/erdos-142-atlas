# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-opus-5-5 (finalize pass, register, digest and report synchronizer), 2026-11-30 PT.
"""Report markdown table rows whose column count differs from the header. Read-only.

Preserved in the finalize pass (2026-11-30 PT) from the report writer's ephemeral session
scratchpad (original SHA-256 41437a2a2de8d98bf68f5b3645438275423ba73e42d8ba167665f93ff758829e).
Change: without an argument it checks the report, whose path resolves from this file's location.

Usage: py -3.12 -I -B check_tables.py [<markdown_file>]
"""
import re
import sys
from pathlib import Path

sys.stdout.reconfigure(encoding="utf-8")
HERE = Path(__file__).resolve()
REPORT = HERE.parents[5] / "reports" / "Erd\u0151s 142 Opus research dossier.md"

PIPE = re.compile(r"(?<!\\)\|")
SEP = re.compile(r"^\|[-:| ]+\|\s*$")


def ncols(s):
    # ignore pipes inside inline code spans
    s = re.sub(r"`[^`]*`", "", s)
    return len(PIPE.findall(s))


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else str(REPORT)
    lines = open(path, encoding="utf-8").read().splitlines()
    i = 0
    bad = 0
    tables = 0
    while i < len(lines):
        if lines[i].startswith("|") and i + 1 < len(lines) and SEP.match(lines[i + 1]):
            tables += 1
            h = ncols(lines[i])
            j = i + 2
            while j < len(lines) and lines[j].startswith("|"):
                if ncols(lines[j]) != h:
                    bad += 1
                    print("MISMATCH line", j + 1, ncols(lines[j]), "vs", h, ":", lines[j][:150])
                j += 1
            i = j
        else:
            i += 1
    print("tables", tables, "bad rows", bad)


if __name__ == "__main__":
    main()
