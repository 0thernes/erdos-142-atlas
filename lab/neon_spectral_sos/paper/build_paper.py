#!/usr/bin/env python3
"""
Compile paper/main.tex via Tectonic inside a bracket-free temporary directory
(working around XeTeX/xdvipdfmx bracket path issues on Windows), save the frozen
PDF as paper/Donahue_2026_erdos142_spectral_sos_frontier.pdf, and audit main.log
for Overfull hboxes and warnings.
"""
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

PAPER = Path(__file__).resolve().parent
TECTONIC = Path(os.path.expanduser(r"~\.local\bin\tectonic.exe"))
OUT_PDF = PAPER / "Donahue_2026_erdos142_spectral_sos_frontier.pdf"
OUT_LOG = PAPER / "main.log"


def main():
    with tempfile.TemporaryDirectory(prefix="erdos142_tex_") as td:
        tdir = Path(td)
        shutil.copy2(PAPER / "main.tex", tdir / "main.tex")
        for fig in list(PAPER.glob("fig*.png")) + list(PAPER.glob("fig*.pdf")):
            shutil.copy2(fig, tdir / fig.name)
        p = subprocess.run(
            [str(TECTONIC), "-X", "compile", "main.tex", "--keep-logs"],
            cwd=str(tdir),
            capture_output=True,
            text=True,
            check=False,
        )
        print("tectonic rc=", p.returncode)
        if p.stdout:
            print(p.stdout)
        if p.stderr:
            print(p.stderr)
        log_src = tdir / "main.log"
        if log_src.exists():
            shutil.copy2(log_src, OUT_LOG)
        assert p.returncode == 0, "Tectonic compilation failed!"
        shutil.copy2(tdir / "main.pdf", OUT_PDF)

    log_txt = OUT_LOG.read_text(encoding="utf-8", errors="ignore")
    overfulls = re.findall(r"Overfull \\[hv]box .*", log_txt)
    warnings = [l for l in log_txt.splitlines() if "Warning:" in l]
    pages_m = re.search(r"Output written on main\.pdf \((\d+) pages?", log_txt)
    print(f"\nBuilt {OUT_PDF} ({OUT_PDF.stat().st_size:,} bytes)")
    if pages_m:
        print(f"Pages: {pages_m.group(1)}")
    print(f"Overfull boxes ({len(overfulls)}):")
    for o in overfulls:
        print(" ", o)
    print(f"LaTeX/Package warnings ({len(warnings)}):")
    for w in warnings[:25]:
        print(" ", w)


if __name__ == "__main__":
    main()
