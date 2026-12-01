"""Replay the deposited four-term cutoff-22 certificate (C++17 and Python 3)."""
import argparse
import hashlib
import lzma
import os
from pathlib import Path
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
RAW_SHA = "afe1f3a6cca1d55493ca9779c49a936fcd42d1dde2b4768f38114c57af6922f6"
ARCHIVE_SHA = "bdf23bb77f243c49785accfdfe27180ba3fdf4a6dd1038053d279c33a6f99515"
ORIGINAL_RAW_SHA = "ad2b1509fd602e05b5f39f010b6e0d5ed4d53cf57a5eb5c1e2a7e423f1fba5ba"
ORIGINAL_ARCHIVE_SHA = "f46883f564ccff537cf0b3f521d1d73d836c5fb0f9a4e8ad92a2edae42d47e91"
ROW = struct.Struct("<QII")
EXPECTED = ("VERIFIED D=22 p=16 q=39 max=236 checkpoints=1130075 "
            "checked=811806470 leaves=1654840")


def build(name, folder):
    exe = folder / (name + (".exe" if os.name == "nt" else ""))
    flags = ["-static"] if os.name == "nt" else []
    subprocess.run([os.environ.get("CXX", "g++"), "-std=c++17", "-O3", *flags,
                    str(HERE / (name + ".cpp")), "-o", str(exe)], check=True)
    return exe


def verify_output(command, expected):
    proc = subprocess.run(command, check=True, capture_output=True, text=True)
    if proc.stdout.strip() != expected:
        raise ValueError(f"unexpected checker output: {proc.stdout!r}")
    print(expected)


def controls(exe, folder):
    sample = folder / "control.ap4"
    header = struct.pack("<8s7I", b"AP4BLOCK", 1, 3, 4, 2, 2, 3, 1)
    # With D=1 a run of three ones blocks the next site; neither positive
    # one- nor two-gap continuations reach the next two-one checkpoint.
    row = struct.pack("<QII", 3, 1, 3)
    sample.write_bytes(header + row)
    verify_output([exe, sample], "VERIFIED D=1 p=3 q=4 max=3 checkpoints=1 checked=4 leaves=1")
    for why, data in {
        "missing reachable leaf": header[:-4] + struct.pack("<I", 0),
        "underlabelled leaf": header + struct.pack("<QII", 3, 1, 2),
        "duplicate": header[:-4] + struct.pack("<I", 2) + row + row,
        "missing prohibition": header + struct.pack("<QII", 3, 0, 3),
        "too small a cap": header[:-8] + struct.pack("<II", 2, 1) + row,
        "truncated": (header + row)[:-1], "trailing bytes": header + row + b"!",
        "zero block length": header[:24] + bytes(4) + header[28:] + row,
    }.items():
        sample.write_bytes(data)
        if subprocess.run([exe, sample], capture_output=True).returncode == 0:
            raise ValueError(f"false certificate accepted: {why}")
    print("8 malformed or false certificates rejected")


def compare_original(path, raw):
    archive = path.read_bytes()
    if hashlib.sha256(archive).hexdigest() != ORIGINAL_ARCHIVE_SHA:
        raise ValueError("historical archive digest mismatch")
    original = lzma.decompress(archive)
    if hashlib.sha256(original).hexdigest() != ORIGINAL_RAW_SHA:
        raise ValueError("historical payload digest mismatch")
    ordered = sorted(ROW.iter_unpack(memoryview(original)[36:]), key=lambda row: row[:2])
    if original[:36] != raw[:36] or any(
        old != new for old, new in zip(ordered, ROW.iter_unpack(memoryview(raw)[36:]), strict=True)
    ):
        raise ValueError("canonical row key or label differs from the historical certificate")
    print(f"Historical header and all {len(ordered):,} full rows match")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", action="store_true", help="also regenerate and compare all certificate bytes")
    parser.add_argument("--lean-checker", type=Path, help="also replay controls and the complete certificate in native Lean")
    parser.add_argument("--compare-original", type=Path, metavar="OLD_XZ",
                        help="compare the header and all row triples with the archived edition")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        folder = Path(directory)
        exe = build("verify", folder)
        controls(exe, folder)
        archive = (HERE / "cutoff22.ap4.xz").read_bytes()
        if hashlib.sha256(archive).hexdigest() != ARCHIVE_SHA:
            raise ValueError("compressed certificate digest mismatch")
        raw = lzma.decompress(archive)
        if len(raw) != 18081236 or hashlib.sha256(raw).hexdigest() != RAW_SHA:
            raise ValueError("uncompressed certificate size or digest mismatch")
        # The public artifact is sorted by numeric key; native readers also
        # accept earlier valid files whose physical order followed hash slots.
        previous = None
        for occupied, forbidden, _ in ROW.iter_unpack(memoryview(raw)[36:]):
            key = occupied, forbidden
            if previous is not None and key <= previous:
                raise ValueError("checkpoint row keys are not strictly increasing")
            previous = key
        if args.compare_original:
            compare_original(args.compare_original, raw)
        proof = folder / "cutoff22.ap4"
        proof.write_bytes(raw)
        verify_output([exe, proof], EXPECTED)
        if args.lean_checker:
            lean = args.lean_checker.resolve()
            controls(lean, folder)
            verify_output([lean, proof], EXPECTED)
        if args.regenerate:
            second = folder / "regenerated.ap4"
            cmd = [build("checkpoint", folder), "22", "16", "39", "112", "13", "22", second]
            subprocess.run(cmd, check=True)
            generated = second.read_bytes()
            if generated != raw:
                raise ValueError("regenerated certificate differs")
            packed = lzma.compress(generated, format=lzma.FORMAT_XZ, check=lzma.CHECK_CRC64, preset=6)
            if packed != archive:
                raise ValueError("regenerated preset-6 XZ stream differs")
            print("Regenerated certificate and XZ stream match every published byte")


if __name__ == "__main__":
    main()
