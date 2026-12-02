# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, reader papers-white), 2026-12-01 PT.
# run_more.py - extra runs of the pinned enumerators (d2pw_checks_v2.py, unchanged) and of cyc_cap.py.
import json, sys, time
sys.path.insert(0, '.')
import d2pw_checks_v2 as v2
import cyc_cap
out = {"_banner": "AI-assisted working document, not peer-reviewed.",
       "_author": "Prepared for the user by claude-sonnet-5-5 (delta update, reader papers-white), 2026-12-01 PT."}
t0 = time.time()
out['enum_D19_8_27_level_mode'] = v2.prefix_k3(19, 8, 27, 'dom', max_layer=4_000_000, time_cap=250)
out['enum_D26_control_5_19_must_not_close'] = v2.prefix_k3(26, 5, 19, 'dom', max_layer=300_000, max_len=300, time_cap=40)
out['enum_D36_10_37'] = v2.prefix_k3(36, 10, 37, 'dom', max_layer=4_000_000, time_cap=250)
out['enum_D38_10_39'] = v2.prefix_k3(38, 10, 39, 'dom', max_layer=4_000_000, time_cap=250)
out['closure_D19_8_27'] = v2.prefix_closure(3, 19, 8, 27, max_states=6_000_000, time_cap=250)
out['closure_D26_8_27'] = v2.prefix_closure(3, 26, 8, 27, max_states=6_000_000, time_cap=250)
out['closure_D26_control_5_19'] = v2.prefix_closure(3, 26, 5, 19, max_states=500_000, time_cap=40)
out['closure_D52_11_48'] = v2.prefix_closure(3, 52, 11, 48, max_states=14_000_000, time_cap=280)
cc = {}
for n, r in [(7, 3), (13, 3), (19, 3), (27, 3), (28, 3), (29, 3), (37, 3), (39, 3), (52, 3), (25, 5), (27, 5)]:
    cc[f"cap_{r}_Z{n}"] = list(cyc_cap.cap(n, r, tcap=250))
out['cyclic_capacities_halbeisen_definition'] = cc
out['_seconds'] = round(time.time() - t0, 1)
json.dump(out, open('d2pw_more_log.json', 'w'), indent=1, sort_keys=True)
for k, v in out.items():
    print(k, json.dumps(v, sort_keys=True)[:230])
