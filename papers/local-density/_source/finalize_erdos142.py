"""Bundle the checked-in paper formats and the four publication notes."""
from pathlib import Path
import hashlib
import os
import zipfile

BASE = "ERDOS_142_WHITE_PAPER"
OUT = Path(os.getenv("WP_OUT", Path(__file__).resolve().parent.parent))
FORMATS = "md html pdf tex json yaml xml xsd csv xlsx txt".split()
FORMAT_FILES = [f"{BASE}.{ext}" for ext in FORMATS]
PUBLIC_NOTES = ["CHANGELOG.md", "HARDENING_LOG.md", "INDEX.md", "LINK_STATUS.tsv"]
RELEASE_FILES = sorted(FORMAT_FILES + PUBLIC_NOTES + [BASE + ".zip", "MANIFEST.sha256"])


def manifest(names):
    return "".join(
        f"{hashlib.sha256((OUT / name).read_bytes()).hexdigest()}  {name}\n"
        for name in names
    )


def main():
    (OUT / "MANIFEST.sha256").write_text(manifest(FORMAT_FILES), encoding="utf-8", newline="\n")
    with zipfile.ZipFile(OUT / (BASE + ".zip"), "w", zipfile.ZIP_DEFLATED, compresslevel=9) as z:
        for name in FORMAT_FILES + ["MANIFEST.sha256"]:
            z.write(OUT / name, name)
    (OUT / "RELEASE_MANIFEST.sha256").write_text(manifest(RELEASE_FILES), encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
