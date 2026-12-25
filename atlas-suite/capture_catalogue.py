from pathlib import Path
import json,hashlib,re,subprocess,base64,datetime
D=Path(__file__).resolve().parent
def api(path):return json.loads(subprocess.check_output(['gh','api',path],encoding='utf8'))
def raw(path,main):
    d=api('repos/teorth/optimizationproblems/contents/'+path+'?ref='+main)
    b=base64.b64decode(d['content'],validate=False)
    assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==d['sha']
    return b,d['sha']
def capture():
    m=api('repos/teorth/optimizationproblems/commits/main');main=m['sha']
    result={'schema':1,'catalogue':{'repository':'teorth/optimizationproblems','commit':main,'committedAt':m['commit']['committer']['date'],'checkedAt':datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds')},'tables':{},'pullRequests':{}}
    for key in ['4a','4b','4c','9a']:
        b,blob=raw('constants/'+key+'.md',main)
        rows=[]
        for line in b.decode('utf8').splitlines():
            if re.match(r'^\|\s*\$',line):
                a=line.split('|')
                rows.append({'value':a[1].strip(),'reference':a[2].strip(),'lineSha256':hashlib.sha256(line.encode()).hexdigest()})
        assert rows
        result['tables'][key]={'blob':blob,'sha256':hashlib.sha256(b).hexdigest(),'url':f'https://github.com/teorth/optimizationproblems/blob/{main}/constants/{key}.md','rows':rows}
    for n in [1458,1466,1469,1461]:
        p=api('repos/teorth/optimizationproblems/pulls/'+str(n))
        result['pullRequests'][str(n)]={'number':n,'state':'merged' if p['merged'] else p['state'],'mergedAt':p['merged_at'],'head':p['head']['sha'],'mergeCommit':p['merge_commit_sha'] if p['merged'] else None,'mergeableState':p['mergeable_state'] if not p['merged'] else None,'url':p['html_url']}
    return result
if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser();ap.add_argument('--check',action='store_true');a=ap.parse_args()
    cur=capture()
    p=D/'catalogue-snapshot.json'
    if a.check:
        old=json.loads(p.read_text(encoding='utf8'))
        fields=['tables','pullRequests']
        changed=[k for k in fields if cur[k]!=old[k]]
        print(json.dumps({'pinned':old['catalogue']['commit'],'current':cur['catalogue']['commit'],'changed':changed},indent=2))
        raise SystemExit(2 if changed else 0)
    if p.exists():raise SystemExit('Snapshot already exists; preserve it and stage candidate before replacing.')
    p.write_text(json.dumps(cur,indent=2,ensure_ascii=False)+'\n',encoding='utf8',newline='\n')
    print(cur['catalogue']['commit'])
