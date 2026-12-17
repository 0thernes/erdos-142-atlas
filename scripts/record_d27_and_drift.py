#!/usr/bin/env python3
"""Reconstruct diagnostic sidecars without changing findings or proof sources.

The old one-off patch inserted REG01 and rewrote GA21. Repeating it after
ASB10 would reintroduce a superseded interval as the current bound.
"""
from __future__ import annotations

import json
from pathlib import Path

OUT = Path(__file__).resolve().parents[1] / "lab" / "out"


def record(cutoff: int, stem: str, error: str, evidence: str) -> None:
    diagnostic = OUT / f"{stem}.err"
    text = diagnostic.read_text(encoding="utf-8")
    if error not in text.splitlines():
        raise ValueError(f"unrecognized diagnostic in {diagnostic.name}")
    path = OUT / f"{stem}.json"
    data = {
        "status": "failed", "k": 3, "cutoff": cutoff, "result": None,
        "error": error, "diagnostic": diagnostic.name, "independent_bound": evidence,
    }
    expected = (json.dumps(data, indent=2) + "\n").encode()
    if path.exists() and path.stat().st_size:
        if path.read_bytes() != expected:
            raise ValueError(f"refusing to overwrite nonempty {path.name}")
        return
    path.write_bytes(expected)


if __name__ == "__main__":
    for d in (19, 20):
        record(d, f"beta3_D{d}", "MemoryError", "B052")
    record(27, "beta3_D27_rust", "memory allocation of 4294967296 bytes failed", "ASB10")
