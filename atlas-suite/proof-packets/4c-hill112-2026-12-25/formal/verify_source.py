from pathlib import Path
from hashlib import sha256
import json,re
p=Path(__file__).parent
rows=(p/'hill112.matrix').read_text(encoding='utf8').splitlines()
assert len(rows)==7 and all(len(row)==112 and set(row)<={'0','1','2'} for row in rows)
tags=[tuple(int(rows[i][j])*int(rows[6][j])%3 for i in range(6)) for j in range(112)]
assert len(set(tags))==112 and all(rows[6][j]!='0' for j in range(112))
ids=sorted(sum(v*3**i for i,v in enumerate(t)) for t in tags)
lean=(p/'Hill112.lean').read_text(encoding='utf-8-sig')
encoded=list(map(int,re.search(r'def capIds : List Int := \[([0-9,]+)\]',lean).group(1).split(',')))
assert encoded==ids
T=set(tags); count=0
for a in tags:
    for b in tags:
        if a==b: continue
        count+=1
        assert tuple((-x-y)%3 for x,y in zip(a,b)) not in T
out={'cap_size':len(T),'ordered_pairs':count,'lean_ids_match':True,'matrix_sha256':sha256((p/'hill112.matrix').read_bytes()).hexdigest(),'lean_source_sha256':sha256((p/'Hill112.lean').read_bytes()).hexdigest()}
(p/'source-binding.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
print(json.dumps(out))
