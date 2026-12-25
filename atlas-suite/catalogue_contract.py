"""Fail-closed binding of a reviewed public claim to an immutable source snapshot."""
import hashlib,re,json
from pathlib import Path
def require(ok,message):
    if not ok:raise ValueError(message)
def check_hex(s,n,label):
    require(isinstance(s,str) and re.fullmatch('[0-9a-f]{'+str(n)+'}',s) is not None,label)
def check_row(snapshot,table,row,reference,value,starred,direction):
    rows=[r for r in snapshot['tables'][table]['rows'] if r['reference']==reference]
    require(len(rows)==1,'Missing or duplicate reference '+reference)
    # Compare the entire reviewed row, not a decimal substring or rounding.
    require(rows[0]==row,'Reviewed row differs: '+reference)
    require(re.search(r'(?<![0-9.])'+re.escape(value)+r'(?![0-9.])',row['value']) is not None,'Exact displayed value not found: '+reference)
    require(('*' in row['value'])==starred,'Marker changed: '+reference)
    check_hex(row['lineSha256'],64,'Invalid row hash')
    if 'direction' in row:require(row['direction']==direction,'Wrong direction: '+reference)
def load_review(directory):
    p=Path(directory)
    raw=(p/'catalogue-snapshot.json').read_bytes()
    snap=json.loads(raw); review=json.loads((p/'reviewed-evidence.json').read_bytes())
    require(snap['schema']==review['schema']==1,'Unsupported schema')
    require(hashlib.sha256(raw).hexdigest()==review['snapshotSha256'],'Source snapshot is not reviewed; stage a candidate first')
    require(snap['catalogue']['commit']==review['catalogueCommit'],'Catalogue revision not reviewed')
    check_hex(review['catalogueCommit'],40,'Invalid source commit')
    require(set(snap['tables'])=={'4a','4b','4c','9a'},'Unexpected table set')
    require({k:v['state'] for k,v in snap['pullRequests'].items()}==review['pullRequests'],'Pull request state differs')
    require(review['pullRequests']['1469']==review['pullRequests']['1466']=='merged','Merge not established at this snapshot')
    claims=review['claims'];require([(x['id'],x['direction']) for x in claims]==[('4a','lower'),('4b','lower'),('4c','upper')],'Wrong claim directions')
    for x in claims:
        k=x['id']; t=snap['tables'][k];check_hex(t['blob'],40,'Invalid table blob');check_hex(t['sha256'],64,'Invalid table hash')
        require(t['url']==x['table'],'Wrong table URL')
        require(x['marker']=='starred' and x['placement']=='merged numerical catalogue leader','Unexpected status promotion')
        require(bool(x['proofScope']) and x['source'].startswith('https://github.com/'),'Missing proof-scope evidence')
        check_row(snap,k,x['row'],x['catalogueLabel'],x['value'],True,x['direction'])
        y=x['unstarred'];check_row(snap,k,y['row'],y['label'],y['value'],False,x['direction'])
    x=review['comparators']['9a'];check_row(snap,'9a',x['row'],x['row']['reference'],x['value'],True,'lower')
    require(x['source']==snap['tables']['9a']['url'],'Wrong 9a source')
    expected={'machinery':'erdos-142-atlas','obstruction':'erdos-142-frontier-dossier','triple':'erdos-142-state-of-the-frontier','isr':'erdos142-battlespace-dashboard'}
    require({k:v['repo'] for k,v in review['roles'].items()}==expected,'Repository ownership map changed')
    require('Exact constants remain open' in review['status'],'Exact-constant status not stated')
    return snap,review
