"""Read-only catalogue capture and fail-closed material-drift report."""
from pathlib import Path
import json,hashlib,re,subprocess,base64,datetime,argparse
D=Path(__file__).resolve().parent
def api(path):return json.loads(subprocess.check_output(['gh','api',path],encoding='utf8'))
def raw(path,main):
    d=api('repos/teorth/optimizationproblems/contents/'+path+'?ref='+main)
    b=base64.b64decode(''.join(d['content'].split()),validate=True)
    if hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()!=d['sha']:raise ValueError('Git blob mismatch '+path)
    return b,d['sha']
def parse_rows(b):
    rows=[];direction=None
    for line in b.decode('utf8').splitlines():
        if line=='## Known upper bounds':direction='upper'
        elif line=='## Known lower bounds':direction='lower'
        elif line.startswith('## '):direction=None
        if re.match(r'^\|\s*\$',line):
            a=re.split(r'(?<!\\)\|',line,maxsplit=3)
            if direction not in ('upper','lower') or len(a)<4 or not a[1].strip() or not a[2].strip():raise ValueError('Unclassified or malformed bound row')
            rows.append({'value':a[1].strip(),'reference':a[2].strip(),'lineSha256':hashlib.sha256(line.encode()).hexdigest(),'direction':direction})
    if not rows or {r['direction'] for r in rows}!={'upper','lower'}:raise ValueError('Missing bound directions')
    return rows
def capture():
    m=api('repos/teorth/optimizationproblems/commits/main');main=m['sha']
    result={'schema':1,'catalogue':{'repository':'teorth/optimizationproblems','commit':main,'committedAt':m['commit']['committer']['date'],'checkedAt':datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds')},'tables':{},'pullRequests':{}}
    for key in ['4a','4b','4c','9a']:
        b,blob=raw('constants/'+key+'.md',main)
        result['tables'][key]={'blob':blob,'sha256':hashlib.sha256(b).hexdigest(),'url':f'https://github.com/teorth/optimizationproblems/blob/{main}/constants/{key}.md','rows':parse_rows(b)}
    for n in [1458,1466,1469,1461]:
        p=api('repos/teorth/optimizationproblems/pulls/'+str(n))
        result['pullRequests'][str(n)]={'number':n,'state':'merged' if p['merged'] else p['state'],'mergedAt':p['merged_at'],'head':p['head']['sha'],'mergeCommit':p['merge_commit_sha'] if p['merged'] else None,'mergeableState':p['mergeable_state'] if not p['merged'] else None,'url':p['html_url']}
    return result
def diff(old,cur):
    if set(old['tables'])!=set(cur['tables']) or set(old['pullRequests'])!=set(cur['pullRequests']):raise ValueError('Source scope changed')
    tables={}; prs={}; operational={}
    for k in old['tables']:
        a,b=old['tables'][k],cur['tables'][k]
        if (a['blob'],a['sha256'])==(b['blob'],b['sha256']):continue
        l={r['lineSha256']:r for r in a['rows']};r={x['lineSha256']:x for x in b['rows']}
        tables[k]={'oldBlob':a['blob'],'newBlob':b['blob'],'removed':[l[x] for x in sorted(l.keys()-r.keys())],'added':[r[x] for x in sorted(r.keys()-l.keys())]}
    for k in old['pullRequests']:
        a,b=old['pullRequests'][k],cur['pullRequests'][k]
        stable=['state','head','mergeCommit','mergedAt']
        if any(a.get(f)!=b.get(f) for f in stable):prs[k]={'old':a,'new':b}
        elif a.get('mergeableState')!=b.get('mergeableState') and b.get('mergeableState') not in (None,'unknown'):
            operational[k]={'old':a.get('mergeableState'),'new':b.get('mergeableState')}
    return {'pinned':old['catalogue']['commit'],'current':cur['catalogue']['commit'],'changed':([*tables] if tables else [])+(['pullRequests'] if prs else []),'material':bool(tables or prs),'tables':tables,'pullRequests':prs,'operationalChanges':operational,'headOnly':not(tables or prs or operational) and old['catalogue']['commit']!=cur['catalogue']['commit']}
def main():
    ap=argparse.ArgumentParser();g=ap.add_mutually_exclusive_group(required=True)
    g.add_argument('--check',action='store_true');g.add_argument('--candidate',type=Path)
    a=ap.parse_args();cur=capture(); old=json.loads((D/'catalogue-snapshot.json').read_text(encoding='utf8'))
    result=diff(old,cur)
    if a.candidate:
        target=a.candidate.resolve()
        if target== (D/'catalogue-snapshot.json').resolve():raise ValueError('Candidate cannot overwrite reviewed snapshot')
        # Exclusive creation prevents accidental replacement of reviewed evidence.
        with target.open('x',encoding='utf8',newline='\n') as f:json.dump(cur,f,indent=2,ensure_ascii=False);f.write('\n')
    print(json.dumps(result,indent=2,ensure_ascii=True))
    return 2 if result['material'] or result['operationalChanges'] else 0
if __name__=='__main__':raise SystemExit(main())
