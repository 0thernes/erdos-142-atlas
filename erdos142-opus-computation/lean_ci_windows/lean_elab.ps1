# Elaborate Lean files against the trusted Mathlib (Lean v4.33.1, Mathlib 0df444a, official cache),
# one file at a time under the machine-wide Mathlib lock.
# Usage: pwsh -NoProfile -File lean_elab.ps1 -Folder <your own folder> -Files A.lean,B.lean
#   - Put every file and its local imports in -Folder; list -Files in dependency order.
#   - Each file is compiled as: lean --root=<Folder> -o <Folder>\X.olean <Folder>\X.lean,
#     so "import X" resolves for later files. Output goes to <Folder>\X.log.
#   - Prints one RESULT line per file. Waiting for the lock can take a while: run this with a
#     long timeout or in the background.
param(
  [Parameter(Mandatory)] [string] $Folder,
  [Parameter(Mandatory)] [string[]] $Files,
  # Written by lean_ci_replay.ps1; names the lean.exe and the LEAN_PATH of the pinned Mathlib.
  [string] $EnvFile = (Join-Path $PSScriptRoot 'work\ENV.txt')
)
$ErrorActionPreference = 'Stop'
. (Join-Path $PSScriptRoot 'mathlib_lock.ps1')
$envTxt = Get-Content -LiteralPath $EnvFile -Encoding utf8
$leanExe = (($envTxt | Where-Object { $_ -like 'lean: *' }) | Select-Object -First 1).Substring(6).Trim()
$lp = (($envTxt | Where-Object { $_ -like 'LEAN_PATH(lake): *' }) | Select-Object -First 1).Substring(17).Trim()
$Folder = (Resolve-Path -LiteralPath $Folder).Path.TrimEnd('\')
$env:LEAN_PATH = "$lp;$Folder"
foreach ($f in $Files) {
  $b = [IO.Path]::GetFileNameWithoutExtension($f)
  $src = Join-Path $Folder "$b.lean"
  if (-not (Test-Path -LiteralPath $src)) { "RESULT $b missing-source $src"; continue }
  Enter-MathlibLock -Owner "lean_elab $Folder\$b"
  try {
    $free = Wait-FreeCommit -MinGB 7 -MaxMinutes 10
    $t0 = Get-Date
    & $leanExe "--root=$Folder" -o "$Folder\$b.olean" $src *> "$Folder\$b.log"
    $rc = $LASTEXITCODE
  } finally { Exit-MathlibLock }
  $secs = [Math]::Round(((Get-Date) - $t0).TotalSeconds, 1)
  $log = @(Get-Content -LiteralPath "$Folder\$b.log" -Encoding utf8 -ErrorAction SilentlyContinue)
  $ne = @($log | Where-Object { $_ -match ': error' }).Count
  $ns = @($log | Where-Object { $_ -match "declaration uses .sorry." }).Count
  $na = @($log | Where-Object { $_ -match 'sorryAx' }).Count
  $oom = @($log | Where-Object { $_ -match 'bad_alloc|out of memory' }).Count
  "RESULT $b rc=$rc errors=$ne sorry_warnings=$ns sorryAx_lines=$na oom=$oom seconds=$secs free_commit_gb_at_start=$free log=$Folder\$b.log"
}
