# SPDX-License-Identifier: Apache-2.0
import json
from pathlib import Path
import sys

if len(sys.argv) != 2:
    raise SystemExit("Usage: python compare_sat.py observed.jsonl")
ref = json.loads(Path(__file__).with_name('sat.json').read_text('utf-8'))
rows = [json.loads(line) for line in Path(sys.argv[1]).read_text('utf-8-sig').splitlines()]
if [x['p'] for x in ref] != [11, 13, 17, 19, 23] or len(rows) != len(ref):
    raise SystemExit('Expected five records, ordered by increasing prime')
for x, y in zip(ref, rows):
    if not y['unsat'] or not y['without_endpoint_sat'] or any(y[k] != v for k, v in x.items()):
        raise SystemExit(f"Result differs at prime {x['p']}")
print('PASS: five clause hashes, input dimensions, full UNSAT and endpoint SAT outcomes')
