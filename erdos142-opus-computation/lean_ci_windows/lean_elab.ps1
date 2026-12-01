# Elaborate Lean files against the trusted Mathlib (Lean v4.33.1, Mathlib 0df444a, official cache),
# one Mathlib file at a time machine-wide, each compile inside a Windows Job Object with a commit cap
# (capped_common.ps1). See README.md for why: uncapped Lean compiles twice exhausted this machine's
# commit memory on 2026-12-01 and took the orchestrating Claude Code sessions down with them.
# Usage: pwsh -NoProfile -File lean_elab.ps1 -Folder <your own folder> -Files A.lean,B.lean
#   - Put every file and its local imports in -Folder; list -Files in dependency order.
#   - Each file is compiled as: lean --root=<Folder> -o <Folder>\X.olean <Folder>\X.lean, so "import X"
#     resolves for later files. Output goes to <Folder>\X.log.
#   - Prints one RESULT line per file. "skipped-low-memory" means no capped slot of at least MinGB
#     (default 6 GB) became free within WaitMinutes: record "not elaborated: insufficient free memory".
#     "hit_cap=True" with errors means the compile ran out of its cap: record it the same way; never
#     run lean.exe directly instead.
#   - Waiting for the lock and for memory can take a long time: run it in the background or with a
#     long timeout.
param(
  [Parameter(Mandatory)] [string] $Folder,
  [Parameter(Mandatory)] [string[]] $Files,
  [string] $EnvFile = (Join-Path $PSScriptRoot 'work\ENV.txt'),
  [double] $MaxGB = 10,
  [double] $MinGB = 6,
  [double] $HeadroomGB = 5,
  [int] $WaitMinutes = 45
)
$ErrorActionPreference = 'Stop'
. (Join-Path $PSScriptRoot 'mathlib_lock.ps1')
. (Join-Path $PSScriptRoot 'capped_common.ps1')
$envTxt = Get-Content -LiteralPath $EnvFile -Encoding utf8
$leanExe = (($envTxt | Where-Object { $_ -like 'lean: *' }) | Select-Object -First 1).Substring(6).Trim()
$lp = (($envTxt | Where-Object { $_ -like 'LEAN_PATH(lake): *' }) | Select-Object -First 1).Substring(17).Trim()
$Folder = (Resolve-Path -LiteralPath $Folder).Path.TrimEnd('\')
$env:LEAN_PATH = "$lp;$Folder"
# Under "pwsh -File", "-Files A.lean,B.lean" arrives as the single string "A.lean,B.lean": split it.
$Files = @($Files | ForEach-Object { $_ -split ',' } | ForEach-Object { $_.Trim() } | Where-Object { $_ })
if (-not $Files.Count) { throw 'No source files were supplied' }
$failed = $false
foreach ($f in $Files) {
  $b = [IO.Path]::GetFileNameWithoutExtension($f)
  if ($failed) { "RESULT $b skipped-after-failure"; continue }
  $src = Join-Path $Folder "$b.lean"
  if (-not (Test-Path -LiteralPath $src)) { "RESULT $b missing-source $src"; $failed = $true; continue }
  Enter-MathlibLock -WaitMinutes $WaitMinutes -Owner "lean_elab $b"
  $r = $null; $slot = $null
  try {
    $slot = Enter-CappedSlot -MaxGB $MaxGB -MinGB $MinGB -HeadroomGB $HeadroomGB -WaitMinutes $WaitMinutes -Owner "lean_elab $b"
    if ($slot) {
      $r = Invoke-CappedProcess -Exe $leanExe -Arguments @("--root=$Folder", '-o', "$Folder\$b.olean", $src) -WorkDir $Folder -LogFile "$Folder\$b.log" -CapGB $slot.CapGB
    }
  } finally { Exit-CappedSlot $slot; Exit-MathlibLock }
  if (-not $r) {
    "RESULT $b skipped-low-memory free_commit_gb=$(Get-FreeCommitGB) min_gb=$MinGB waited_minutes=$WaitMinutes (not elaborated: insufficient free memory)"
    $failed = $true
    continue
  }
  $log = Get-Content -LiteralPath "$Folder\$b.log" -Encoding utf8
  $ne = @($log | Where-Object { $_ -match ': error' }).Count
  $ns = @($log | Where-Object { $_ -match "declaration uses .sorry." }).Count
  $na = @($log | Where-Object { $_ -match 'sorryAx' }).Count
  $oom = @($log | Where-Object { $_ -match 'bad_alloc|out of memory' }).Count
  if ($r.ExitCode -ne 0 -or $ne) { $failed = $true }
  "RESULT $b rc=$($r.ExitCode) errors=$ne sorry_warnings=$ns sorryAx_lines=$na oom=$oom hit_cap=$($r.HitCap) peak_gb=$($r.PeakGB) cap_gb=$($r.CapGB) seconds=$($r.Seconds) free_commit_gb_at_start=$($slot.FreeGB) log=$Folder\$b.log"
}
if ($failed) { exit 1 }
