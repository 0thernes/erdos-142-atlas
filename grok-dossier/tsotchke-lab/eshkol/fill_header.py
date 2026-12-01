#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Fill a Grok certificate header (rhs, slack, upper) from the Eshkol verifier's output line, so that
Neon's independent Python verifier must reproduce the Eshkol numbers exactly."""
import json, re, sys
cert, line = sys.argv[1], open(sys.argv[2]).read()
m = re.search(r'rhs (\d+) slack (\d+) .*upper (\d+)(?:/(\d+))? ', line)
c = json.load(open(cert)); rhs, slack, un, ud = int(m[1]), int(m[2]), int(m[3]), int(m[4] or 1)
c.update(rhs_numerator=rhs, slack_numerator=slack, upper_numerator=un, upper_denominator=ud,
         upper_float=un/ud, upper_per_site_float=un/ud/c['n'])
json.dump(c, open(cert, 'w'))
print(cert, rhs, slack, f"{un}/{ud}", un/ud, un/ud/c['n'])
