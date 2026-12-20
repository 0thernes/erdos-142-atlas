"""Check the SP-46 and SP-35 study files, optionally replay Lean and inspect release ZIPs."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import zipfile

ROOT = Path(__file__).resolve().parents[1]
STUDIES = {
    "strict_quarter": (15, 24, {"Strict.strict_quarter", "all_finite_competitors"}),
    "paired_prefix": (5, 14, {"Burst.dyadic", "Burst.quarter", "Burst.conditional"}),
    "translated_gaps": (3, 9, {"Adjacent.Window.fixed_threshold", "Adjacent.Window.translated"}),
}
PINS = Path(__file__).with_name("prefix_releases.json")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check_study(folder, pins, replay):
    name = folder.name
    modules, reports, required = STUDIES[name]
    sources = {f.name: digest(f.read_bytes()) for f in folder.glob("*.lean")}
    records = (folder / "replay.txt").read_text(encoding="utf8").splitlines()
    hashes = re.findall(r"^(\w+\.lean) ([a-f0-9]{64})$", "\n".join(records), re.M)
    require(len(hashes) == modules == len(sources) and dict(hashes) == sources,
            f"{name}: source hash or module inventory changed")
    statements = [re.fullmatch(r"'([^']+)' depends on axioms: \[(.*?)\]", line)
                  for line in records[1:-1] if not re.fullmatch(r"\w+\.lean [a-f0-9]{64}", line)]
    require(len(statements) == reports and all(statements), f"{name}: unexpected dependency lines")
    names = {entry[1] for entry in statements}
    require(len(names) == reports and required <= names, f"{name}: missing or duplicate statement")
    for entry in statements:
        require(set(entry[2].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"},
                f"{name}: unexpected dependency for {entry[1]}")
    actual = {f.name: digest(f.read_bytes()) for f in folder.iterdir()
              if f.suffix in (".tex", ".pdf", ".py") or f.name == "replay.txt"}
    require(actual == pins, f"{name}: release transcript, replay program or paper changed")
    if replay:
        cmd = [sys.executable, "-I", "-B", "-X", "utf8", "replay.py"]
        result = subprocess.run(cmd, cwd=folder, check=True, stdout=subprocess.PIPE, encoding="utf8")
        fresh = result.stdout.splitlines()
        # Architecture and host OS differ, but require the same Lean version and revision.
        version = r"^Lean \(version 4\.35\.0, .*commit ([0-9a-f]{40}),"
        built = re.match(version, fresh[0])
        reference = re.match(version, records[0])
        require(built and reference and built[1] == reference[1], f"{name}: compiler mismatch")
        require(fresh[1:] == records[1:], f"{name}: replay does not match the complete recorded output")
    print(f"{name}: {modules} modules, {reports} dependency reports, paper and script hashes OK")


def check_archive(path, package, root):
    require(digest(path.read_bytes()) == package["sha256"], f"{path.name}: ZIP digest mismatch")
    with zipfile.ZipFile(path) as archive:
        files = archive.namelist()
        require(len(files) == len(set(files)), "duplicate archive entries")
        manifest = archive.read("SHA256SUMS.txt").decode("utf8").splitlines()
        entries = [row.split("  ", 1) for row in manifest]
        require(len(entries) == len(files) - 1 and
                {n for _, n in entries} == set(files) - {"SHA256SUMS.txt"},
                "incomplete or duplicate ZIP manifest")
        for value, n in entries:
            require(digest(archive.read(n)) == value, f"bad checksum for {n}")
        # No extraction or execution of archive members. README files can have later status updates.
        for study in package["studies"]:
            prefix = "" if study == "strict_quarter" else f"lab/{study}/"
            folder = root / "lab" / study
            for file in folder.iterdir():
                if file.suffix in (".lean", ".tex", ".pdf", ".py") or file.name == "replay.txt":
                    require(archive.read(prefix + file.name) == file.read_bytes(),
                            f"archive differs from checkout for {study}/{file.name}")
    print(f"{path.name}: archive hash and all {len(entries)} payload checksums OK")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="rebuild all three studies with Lean 4.35.0")
    parser.add_argument("--archives", type=Path, help="directory containing both published ZIP assets")
    args = parser.parse_args()
    pins = json.loads(PINS.read_text(encoding="utf8"))
    require(set(pins["files"]) == set(STUDIES), "incomplete study inventory")
    require(len(pins["archives"]) == 2 and
            sorted(name for pkg in pins["archives"].values() for name in pkg["studies"]) == sorted(STUDIES),
            "incomplete release inventory")
    for study in STUDIES:
        check_study(ROOT / "lab" / study, pins["files"][study], args.lean)
    if args.archives:
        for n, pkg in pins["archives"].items():
            check_archive(args.archives / n, pkg, ROOT)
    print("Fresh Lean output matched." if args.lean else "Static evidence only. Lean was not run.")
    if not args.archives:
        print("No ZIPs checked. Pass --archives DIR to check the release assets.")


if __name__ == "__main__":
    main()
