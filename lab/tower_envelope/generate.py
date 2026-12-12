"""Regenerate the pinned witness in pure Python. No network or C++ dependency."""
from array import array
from hashlib import sha256
from pathlib import Path
import sys

from check import COUNT, HASH, STRIDE, F, require, scan


def generate(path):
    require(not path.exists(), "output already exists")
    w = array("Q", [10**10])*COUNT
    require(w.itemsize == 8, "expected 64-bit elements")
    for step in range(1, 8):
        w = scan(w, 0, 0, [F(0)]*STRIDE, generate=True)
        print("step", step, "min", min(w), "max", max(w), flush=True)
    if sys.byteorder != "little":
        w.byteswap()
    require(sha256(w).hexdigest() == HASH, "unexpected generated witness")
    with path.open("xb") as out:
        w.tofile(out)
    print("PASS", HASH)


if __name__ == "__main__":
    generate(Path(sys.argv[1] if len(sys.argv) > 1 else "new_witness.bin"))
