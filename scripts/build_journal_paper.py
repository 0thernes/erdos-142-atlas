"""Compile a single-topic AMS-LaTeX journal paper under papers/journal/<dir>/
with Tectonic, package a clean-room arXiv tarball (main.tex, main.bbl, refs.bib),
and seal dist/SHA256SUMS."""

from __future__ import annotations

import hashlib
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile

TECTONIC = Path(Path.home() / '.local' / 'bin' / 'tectonic.exe')


def build_paper(paper_dir: Path, pdf_stem: str) -> int:
    tex = paper_dir / "main.tex"
    bib = paper_dir / "refs.bib"
    assert tex.is_file(), f"Missing {tex}"
    assert bib.is_file(), f"Missing {bib}"

    build_dir = paper_dir / "build"
    dist_dir = paper_dir / "dist"
    if build_dir.exists():
        shutil.rmtree(build_dir)
    build_dir.mkdir(parents=True, exist_ok=True)
    dist_dir.mkdir(parents=True, exist_ok=True)

    cmd = [
        str(TECTONIC),
        "--keep-intermediates",
        "--outdir",
        str(build_dir),
        str(tex),
    ]
    proc = subprocess.run(cmd, cwd=str(paper_dir), capture_output=True, text=True)
    combined = proc.stdout + "\n" + proc.stderr
    if proc.returncode != 0:
        print(combined)
        return proc.returncode

    overfulls = re.findall(r"Overfull \\hbox[^\n]*", combined)
    warnings = [ln for ln in combined.splitlines() if "warning:" in ln.lower()]

    pdf_src = build_dir / "main.pdf"
    bbl_src = build_dir / "main.bbl"
    assert pdf_src.is_file(), f"Missing compiled PDF: {pdf_src}"
    assert bbl_src.is_file(), f"Missing compiled BBL: {bbl_src}"

    pdf_dst = dist_dir / f"{pdf_stem}.pdf"
    shutil.copy2(pdf_src, pdf_dst)

    tar_dst = dist_dir / "arxiv_submission.tar.gz"
    with tarfile.open(tar_dst, "w:gz") as tf:
        tf.add(bbl_src, arcname="main.bbl")
        tf.add(tex, arcname="main.tex")
        tf.add(bib, arcname="refs.bib")

    # Seal dist/SHA256SUMS
    entries = []
    for fname in (pdf_dst.name, tar_dst.name):
        p = dist_dir / fname
        h = hashlib.sha256(p.read_bytes()).hexdigest()
        entries.append(f"{h}  {fname}")
    (dist_dir / "SHA256SUMS").write_text("\n".join(entries) + "\n", encoding="utf-8")

    # Clean build artifacts
    shutil.rmtree(build_dir)

    # Report page count via pypdf if available
    pages = "?"
    try:
        from pypdf import PdfReader
        pages = str(len(PdfReader(str(pdf_dst)).pages))
    except Exception:
        pass

    sz = pdf_dst.stat().st_size
    pdf_sha = hashlib.sha256(pdf_dst.read_bytes()).hexdigest()
    tar_sha = hashlib.sha256(tar_dst.read_bytes()).hexdigest()
    print(f"BUILT {paper_dir.name}: {pdf_dst.name} ({pages} pp, {sz:,} B, sha256={pdf_sha[:16]}...)")
    print(f"  tarball: {tar_dst.name} ({tar_dst.stat().st_size:,} B, sha256={tar_sha[:16]}...)")
    print(f"  warnings={len(warnings)}, overfull_hbox={len(overfulls)}")
    for w in warnings[:10]:
        print("  WARN:", w)
    for o in overfulls[:10]:
        print("  OVERFULL:", o)
    return 0


if __name__ == "__main__":
    if len(sys.argv) != 3:
        print("Usage: build_journal_paper.py <paper_dir> <pdf_stem>")
        sys.exit(2)
    sys.exit(build_paper(Path(sys.argv[1]).resolve(), sys.argv[2]))
