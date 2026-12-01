# SPDX-License-Identifier: Apache-2.0
import json,glob
R='/workspace/erdos142/atlas-r12/neon4-dossier/lab/results/'
n3={json.loads(l)['n']:json.loads(l)['s3'] for l in open(R+'saturation_s3_1_65.jsonl')}
n4={json.loads(l)['n']:json.loads(l)['s4'] for l in open(R+'saturation_s4_1_44.jsonl')}
for k,files,ref in ((3,['sat3.out','sat3b.out'],n3),(4,['sat4.out'],n4)):
    mine={}
    for f in files:
        for l in open(f):
            if l.startswith('{'): d=json.loads(l); mine[d['n']]=(d['s'],d['status'])
    mm=[(n,mine[n],ref.get(n)) for n in sorted(mine) if mine[n][0]!=ref.get(n) or mine[n][1]!=0]
    print('k',k,'checked',len(mine),'max n',max(mine),'mismatch/unproven',mm)
