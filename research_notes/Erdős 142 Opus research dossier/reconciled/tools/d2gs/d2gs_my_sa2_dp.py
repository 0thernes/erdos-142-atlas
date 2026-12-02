# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, reader grok-seat-tsotchke-google, file prefix D2GS), 2026-12-01 PT. Own check script; reads only data and reads no other team's code.
import sys, json
sys.argv=['x']
exec(open('my_sa2_lp.py').read().split("for N in map")[0])
vals={}
for N in range(1,16):
    vals[N]=run(N)[0]
vals[16]=8.0
print({k:round(v,4) for k,v in vals.items()})
json.dump(vals,open('lp_small.json','w'))
