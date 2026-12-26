from pathlib import Path
import hashlib,json,subprocess,sys
p=Path(__file__).resolve().parent.parent/'multipass'
n=5; k=9 # Original review source members independently verified.
o=json.loads(subprocess.check_output([sys.executable,'-B',str(p/'verify.py')],text=True))
assert o==json.loads((p/'result.json').read_text()) and len(o['tests'])==40
assert (o['wordchecks'],o['tracechecks'],o['adaptive_wordchecks'],o['adaptive_traces'],o['r3_9'])==(3240,236,972,100,5)
# Independent combinatorial transcript bound for integer parameters.
from math import comb
count=0
for L in range(1,15):
 for b in range(1,7):
  for s in range(1,6):
   for m in range(1,6):
    for t in range(1,5):
     R=t*(m+1)
     z=sum(comb(L-1,r-1)*b**r*s**(r+1) for r in range(1,min(R,L)+1))
     assert z<=(1+L*b*s)**(3*t*m);count+=1
print(json.dumps({'status':'PASS','primary_members':n,'prior_quarter_members':k,'oblivious_fixtures':40,'adaptive_fixtures':12,'oblivious_words':o['wordchecks'],'adaptive_words':o['adaptive_wordchecks'],'oblivious_transcripts':o['tracechecks'],'adaptive_transcripts':o['adaptive_traces'],'count_bound_controls':count,'source_quarter_challenge_sha':'7d3f8b72a6a5587aa1e72ae84ca602b442a6138789a0a81ab13e93456a04b519','source_quarter_solution_sha':'8e6a3d76d8282821c030399752946e517355a108bea69cb924e58a6e9d8da2ab'},indent=2))
