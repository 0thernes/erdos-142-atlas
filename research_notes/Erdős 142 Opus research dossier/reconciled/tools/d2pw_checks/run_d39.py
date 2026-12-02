# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, reader papers-white), 2026-12-01 PT.
# Runs the pinned prefix_k3 enumerator (d2pw_checks_v2.py, unchanged) at k=3, D=39, 13/3 and at
# the D=52 control (14/65 must NOT close: the 52 certificate is for 11/48).
import json, sys, time
sys.path.insert(0, '.')
import d2pw_checks_v2 as v2
out = {}
t=time.time()
out['D39_3_13_dom'] = v2.prefix_k3(39, 3, 13, 'dom', max_layer=8_000_000, max_len=3000, time_cap=420.0)
out['D39_4_17_dom'] = v2.prefix_k3(39, 4, 17, 'dom', max_layer=8_000_000, max_len=3000, time_cap=200.0)
out['D39_control_2_9_must_not_close'] = v2.prefix_k3(39, 2, 9, 'dom', max_layer=1_500_000, max_len=400, time_cap=60.0)
out['_seconds'] = round(time.time()-t,1)
json.dump(out, open('d2pw_d39_log.json','w'), indent=1, sort_keys=True)
for k,v in out.items(): print(k, json.dumps(v, sort_keys=True)[:400])
