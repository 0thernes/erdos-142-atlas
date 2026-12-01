# SPDX-License-Identifier: Apache-2.0
"""G3b: extend the Maker-Breaker threshold search (same solver as g3) to k=5, maker first."""
import time,json,sys
from g3_maker_breaker import solve
k=5; res={}
for N in range(5,60):
    t=time.time(); w=solve(k,N,True); dt=time.time()-t
    print(k,N,"maker_first",w,round(dt,1),flush=True)
    if w: res["k5_maker_first_min_N"]=N; break
json.dump(res,open("g3b_k5.json","w")); print(res)
