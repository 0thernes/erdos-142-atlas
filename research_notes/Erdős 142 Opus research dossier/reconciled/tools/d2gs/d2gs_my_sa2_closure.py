# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, reader grok-seat-tsotchke-google, file prefix D2GS), 2026-12-01 PT. Own check script; reads only data and reads no other team's code.
import json
lp=json.load(open('lp_small.json')); U={int(k):v+1e-6 for k,v in lp.items()}
U[18]=8.7076404+1e-6; U[19]=9.131619+1e-6   # Grok table values for Neon's 18,19 (rounded up slack)
my=json.load(open('sa2_my_results.json'))
from fractions import Fraction
for o in my: U[int(o['n'])]=float(Fraction(o['upper']))
U[17]=float(Fraction(2071583,250000))
direct=dict(U)
S={}
for N in range(1,200):
    best=direct.get(N,1e9)
    for a in range(1,N//2+1):
        best=min(best,S[a]+S[N-a])
    S[N]=best
bad=[N for N in range(17,200) if not S[N]<N/2]
print('N>=17 failing U*(N)<N/2 (range to 199):',bad)
print('min slack N/2-U*(N) for 17..199:',min((N/2-S[N],N) for N in range(17,200)))
print('per-site best (cert, N<=26):',min((direct[n]/n,n) for n in range(17,27)))
print('closure per-site best N<=199', min((S[N]/N,N) for N in range(17,200)))
# which N need only certified values from 17..26 + blocks <=16
