#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Pure re-serialisation of a Neon round-2 SA certificate (JSON) into s-expressions for Eshkol.
No arithmetic is done here: every integer is copied verbatim."""
import json, sys
c = json.load(open(sys.argv[1]))
out = open(sys.argv[2], 'w')
out.write('(%s %s %s %s %s %s)\n' % (c['n'], c['denominator'], c.get('rhs_numerator',0), c.get('slack_numerator',0), c.get('upper_numerator',0), c.get('upper_denominator',1)))
for t in c['terms']:
    g = t['tag']
    if g[0] == 'atom': out.write('(%d atom %d %d %d %d)\n' % (t['w'], *g[1], g[2]))
    elif g[0] == 'ap0': out.write('(%d ap0 %d %d %d)\n' % (t['w'], *g[1]))
    elif g[0] == 'ap2': out.write('(%d ap2 %d %d %d %d %d %d)\n' % (t['w'], *g[1], *g[2], g[3]))
    else: raise SystemExit('unknown tag ' + g[0])
