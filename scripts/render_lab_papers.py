"""Render five Atlas working papers in a new directory. Requires Python 3.12 and Tectonic."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

PAPERS = {
    "erdos142_sa_suite/IntervalSA": "167888139716d732e35828b792c01c22b22d31bed28c44703118135d5075a586",
    "erdos142_sa_suite/ProgressionBounds": "9fb7071f254c8b070b95e20d35b7391ad062abbaac8db9237e5591b551f3ba95",
    "erdos142_sa_suite/ProgressionFrontier": "88a141a352d305fd9df6d286ac1d35d5d0c98292195f62cf2ac9b1b6299ae3f1",
    "remark67/FourSite": "87e437bf727289bfc496e70c94fc30424b5a5640e4b0d79d5be3a075fc2a2a9b",
    "remark67/Seam": "9c853c0046d27591a33f749dc99bf7a0d1c369e9d8d1b03a8fc1b0f1c926ebda",
}

# TeX layout only. Apply the insertions to temporary copies of the dated sources.
INSERT = {
    "ProgressionBounds": (r"\maketitle", "", r"\enlargethispage{4pt}"),
    "ProgressionFrontier": ("of the previous interval ", "", r"\linebreak "),
    "Seam": (r"\section*{Acknowledgment}", r"\enlargethispage{2\baselineskip}", ""),
}


def prepare(name, data, digest):
    """Accept the LF source and checkouts that converted it to CRLF."""
    data = data.replace(b"\r\n", b"\n")
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"{name} differs from the recorded TeX edition")
    source = data.decode("utf-8")
    if name in INSERT:
        anchor, left, right = INSERT[name]
        if source.count(anchor) != 1:
            raise ValueError(f"{name} lost its layout anchor")
        source = source.replace(anchor, left + anchor + right)
    return source.encode("utf-8")


def render(root, out):
    out.mkdir(parents=True, exist_ok=False)
    for rel, digest in PAPERS.items():
        path = (root / rel).with_suffix(".tex")
        name = path.stem
        source = prepare(name, path.read_bytes(), digest)
        with tempfile.TemporaryDirectory(dir=out) as folder:
            work = Path(folder)
            (work / path.name).write_bytes(source)
            subprocess.run(
                ["tectonic", "--untrusted", "--keep-logs", path.name],
                cwd=work, check=True, timeout=180,
                env={**os.environ, "SOURCE_DATE_EPOCH": "1797724800"},
            )
            log = (work / f"{name}.log").read_text("utf-8", errors="replace")
            flags = re.findall(
                r"^.*(?:Overfull|undefined|multiply defined|Missing character).*$",
                log, re.IGNORECASE | re.MULTILINE,
            )
            if flags:
                raise ValueError(f"{name} has typesetting problems {flags}")
            result = (work / f"{name}.pdf").read_bytes()
            if not result.startswith(b"%PDF-") or b"%%EOF" not in result[-1024:]:
                raise ValueError(f"{name} is missing PDF delimiters")
            (out / f"{name}.pdf").write_bytes(result)
            print(hashlib.sha256(result).hexdigest(), f" {name}.pdf")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="New directory for the five rendered PDFs")
    render(Path(__file__).resolve().parents[1] / "lab", parser.parse_args().output.resolve())
