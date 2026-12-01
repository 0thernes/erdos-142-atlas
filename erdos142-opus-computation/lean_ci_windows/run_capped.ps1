# Run a native executable under a per-tree commit limit. Supply one argument per
# line in a UTF-8 ArgsFile. Preserve literal spaces and empty lines.
# Prints memory measurements and returns the native exit code, or 3 on a skipped launch.
param(
  [Parameter(Mandatory)] [string] $Exe,
  [string] $WorkDir = (Get-Location).Path,
  [Parameter(Mandatory)] [string] $LogFile,
  [string] $ArgsFile = '',
  [double] $MaxGB = 4,
  [double] $MinGB = 1,
  [double] $HeadroomGB = 5,
  [int] $WaitMinutes = 30
)
$ErrorActionPreference = 'Stop'
. (Join-Path $PSScriptRoot 'capped_common.ps1')
$Arguments = @()
if ($ArgsFile) { $Arguments = @(Get-Content -LiteralPath $ArgsFile -Encoding utf8) }
$slot = Enter-CappedSlot -MaxGB $MaxGB -MinGB $MinGB -HeadroomGB $HeadroomGB -WaitMinutes $WaitMinutes -Owner ("run_capped " + [IO.Path]::GetFileName($Exe))
if (-not $slot) { "RESULT skipped-low-memory free_gb=$(Get-FreeCommitGB) min_gb=$MinGB waited_minutes=$WaitMinutes (not run: insufficient free memory)"; exit 3 }
try {
  $r = Invoke-CappedProcess -Exe $Exe -Arguments $Arguments -WorkDir $WorkDir -LogFile $LogFile -CapGB $slot.CapGB
} finally { Exit-CappedSlot $slot }
$oom = @(Select-String -LiteralPath $LogFile -Pattern 'MemoryError|bad_alloc|out of memory|Cannot allocate memory|OutOfMemory').Count
"RESULT rc=$($r.ExitCode) peak_gb=$($r.PeakGB) cap_gb=$($r.CapGB) hit_cap=$($r.HitCap -or ($oom -gt 0)) oom_signs=$oom seconds=$($r.Seconds) free_gb_at_start=$($slot.FreeGB) log=$LogFile"
exit $r.ExitCode
