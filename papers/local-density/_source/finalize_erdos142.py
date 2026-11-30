"""Bundle the current edition. Validation runs separately."""
from pathlib import Path
import hashlib
import os
import zipfile

BASE = "ERDOS_142_WHITE_PAPER"
OUT = Path(os.getenv("WP_OUT", Path(__file__).resolve().parent.parent))
FORMATS = "md html pdf tex json yaml xml xsd csv xlsx txt".split()

def digest(data):
    return hashlib.sha256(data).hexdigest()

def write_lines(name, lines):
    (OUT / name).write_text("\n".join(lines)+"\n", encoding="utf-8", newline="\n")

def main():
    paths = [BASE+"."+ext for ext in FORMATS]
    write_lines("MANIFEST.sha256", [digest((OUT/p).read_bytes())+"  "+p for p in paths])
    with zipfile.ZipFile(OUT/(BASE+".zip"),"w",zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for p in paths+["MANIFEST.sha256"]:
            z.write(OUT/p,p)
    files = sorted(p.relative_to(OUT).as_posix() for p in OUT.rglob("*") if p.is_file()
                   and p.name != "RELEASE_MANIFEST.sha256" and "__pycache__" not in p.parts and "Atlas editions" not in p.parts)
    write_lines("RELEASE_MANIFEST.sha256", [digest((OUT/p).read_bytes())+"  "+p for p in files])

if __name__ == "__main__":
    main()
