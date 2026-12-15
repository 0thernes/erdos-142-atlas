"""Verify the package payload and recompute its content SWHIDs locally."""
from pathlib import Path
import hashlib

base = Path(__file__).resolve().parent
def check(manifest, swh):
    seen = set()
    for line in (base/manifest).read_text(encoding="utf8").splitlines():
        expected, name = line.split("  ",1)
        f = (base/name).resolve()
        if base not in f.parents or name in seen:
            raise SystemExit("Unsafe or repeated path " + name)
        seen.add(name)
        data = f.read_bytes()
        if swh:
            actual = "swh:1:cnt:" + hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        else:
            actual = hashlib.sha256(data).hexdigest()
        if actual != expected:
            raise SystemExit("Mismatch: "+name)
    if not seen:
        raise SystemExit("Empty manifest")
    print(manifest, len(seen), "entries verified")
    return seen

if __name__ == "__main__":
    if check("SHA256SUMS",False) != check("SWHIDS.txt",True) | {"SWHIDS.txt"}:
        raise SystemExit("Manifest coverage differs")
