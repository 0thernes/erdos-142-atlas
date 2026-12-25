from pathlib import Path
import json,hashlib,html,re
D=Path(__file__).resolve().parent
d=json.loads((D/'ledger.json').read_text(encoding='utf8')); snapshot=d['catalogue']['commit']
hub='https://0thernes.github.io/erdos-142-atlas/atlas-suite/'
source='https://github.com/0thernes/erdos-142-atlas/tree/main/atlas-suite'
for k,r in d['roles'].items():
    folder=D/'roles'/k;folder.mkdir(parents=True,exist_ok=True)
    p=(D/(k+'.html')).read_text(encoding='utf8')
    # Standalone repository projection uses canonical absolute navigation; the hub itself uses local links.
    p=re.sub(r'href="(index|machinery|obstruction|isr|triple)\.html"',lambda m:'href="'+hub+m[1]+'.html"',p)
    p=p.replace('href="ledger.json"','href="'+hub+'ledger.json"')
    (folder/'index.html').write_text(p,encoding='utf8',newline='\n')
    md=f'# {r["title"]}\n\n{r["mission"]}\n\nRead the [maintained public view]({hub}{k}.html), the [four-atlas hub]({hub}), and the [single source ledger and build tools]({source}). The role-specific HTML in this directory is generated from that shared public-source snapshot; no private research records or full local index are included.\n\nCatalogue pin: [`{snapshot}`](https://github.com/teorth/optimizationproblems/commit/{snapshot}), checked {d["catalogue"]["checkedAt"]}. All three numerical leads are merged starred catalogue entries, not three independently verified or exact constants.\n\n'
    for x in d['claims']:md+=f'- **{x["id"]}** ({x["direction"]}): {x["value"]}* {x["catalogueLabel"]}; [pinned table]({x["table"]}). {x["proofScope"]}\n'
    md+='\nUpdates should use the shared ledger rather than copy values into more repositories. Preserve historical releases and separate publication status, computational evidence, formal scope, and exact determination.\n'
    (folder/'README.md').write_text(md,encoding='utf8',newline='\n')
    (folder/'SHA256SUMS').write_text(''.join(hashlib.sha256((folder/n).read_bytes()).hexdigest()+'  '+n+'\n' for n in ['README.md','index.html']),encoding='utf8',newline='\n')
print('Four standalone public views generated')
