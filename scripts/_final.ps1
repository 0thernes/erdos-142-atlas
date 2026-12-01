Set-Location -LiteralPath 'Z:\[Vibe Coded (AI)]\OpenCode & Abliterated Heretic Uncensored\Erdos 142'
$ErrorActionPreference='Continue'
$env:GIT_EDITOR='true'
$env:GIT_SEQUENCE_EDITOR='true'
Write-Output '=== conflicts ==='
git diff --name-only --diff-filter=U
git checkout --ours -- LEAN_WILLS.md 2>&1 | Select-Object -Last 1
git add -- LEAN_WILLS.md 2>&1 | Select-Object -Last 1
git -c core.editor=true rebase --continue 2>&1 | Select-Object -Last 3
Write-Output '=== regenerate ==='
& 'C:\Users\Alexa\AppData\Local\Programs\Python\Python312\python.exe' scripts/lean_wills.py 2>&1 | Select-Object -Last 1
& 'C:\Users\Alexa\AppData\Local\Programs\Python\Python312\python.exe' site/build_site.py 2>&1 | Select-Object -Last 1
& 'C:\Users\Alexa\AppData\Local\Programs\Python\Python312\python.exe' scripts/make_manifest.py 2>&1 | Select-Object -Last 1
git add -- LEAN_WILLS.md site MANIFEST.sha256 RELEASE_MANIFEST.sha256 data scripts
git -c user.name='0thernes' -c user.email='0_0@0thernes.art' -c core.editor=true commit -m 'chore(lean): regenerate the disposition ledger, the site pages and the manifest from source after the merge' 2>&1 | Select-Object -Last 1
Write-Output '=== restore other seat work ==='
git stash pop 2>&1 | Select-Object -Last 3
Write-Output '=== push ==='
git fetch origin 2>&1 | Select-Object -Last 1
git -c core.editor=true -c core.autostash=true rebase origin/main 2>&1 | Select-Object -Last 2
git push origin main 2>&1 | Select-Object -Last 2
Write-Output ('ahead=' + (git rev-list --count origin/main..HEAD) + ' behind=' + (git rev-list --count HEAD..origin/main))
git log --oneline -3