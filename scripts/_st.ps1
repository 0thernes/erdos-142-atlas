Set-Location -LiteralPath 'Z:\[Vibe Coded (AI)]\OpenCode & Abliterated Heretic Uncensored\Erdos 142'
$ErrorActionPreference='Continue'
Write-Output '=== rebase in progress? ==='
git rebase --show-current-patch 2>&1 | Select-Object -First 1
Write-Output '=== HEAD + divergence ==='
git log --oneline -2
git rev-list --count origin/main..HEAD
git rev-list --count HEAD..origin/main
Write-Output '=== audit fail row ==='
(Select-String -LiteralPath 'docs\BUILD_STANDARD_COMPLIANCE.md' -Pattern '^\| fail ' | Select-Object -First 1).Line
Write-Output '=== stash list ==='
git stash list | Select-Object -First 2