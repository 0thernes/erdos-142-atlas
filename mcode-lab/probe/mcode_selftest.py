# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Self-test: independent M1 route against the existing certificates.json."""

import json
import sys
import time
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import mcode_alpha as M

records = json.loads((Path(__file__).with_name("reference") / "certificates.json").read_text())
ok = 0
bad = []
for rec in records:
    k, cutoff = rec["k"], rec["cutoff"]
    steps = tuple(range(1, cutoff + 1))
    t0 = time.time()
    states, p1, p2, bits = M.build_graph(k, steps)
    ratio = M.max_cycle_mean(states, p1, p2, bits)
    claim = Fraction(rec["density"])
    good = ratio == claim
    cert = False
    wit_ok = False
    word = ""
    if good:
        h = M.potential(states, p1, p2, bits, ratio)
        cert = M.certificate_holds(states, p1, p2, bits, h, ratio)
        word = M.tight_cycle_word(states, p1, p2, bits, h, ratio)
        wit_ok = (
            M.word_avoids(word, k, steps)
            and M.long_segment_avoids(word, k, steps)
            and Fraction(word.count("1"), len(word)) == ratio
        )
    status = "OK" if (good and cert and wit_ok) else "MISMATCH"
    if status == "OK":
        ok += 1
    else:
        bad.append((k, cutoff, str(ratio), str(claim), cert, wit_ok))
    print(
        f"k={k} D={cutoff:2d} V={len(states):7d} alpha={str(ratio):>9s} "
        f"claim={rec['density']:>9s} cert={cert} witness={wit_ok} {status} "
        f"({time.time()-t0:.1f}s)"
    )
print()
print(f"independent route reproduced {ok}/{len(records)} certificates")
if bad:
    print("FAILURES:", bad)
    raise SystemExit(1)
