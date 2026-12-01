# Shared across checkouts for processes using this Windows account.
function Enter-MathlibLock {
  param([string] $Owner, [int] $WaitMinutes = 45)
  $sid = [Security.Principal.WindowsIdentity]::GetCurrent().User.Value
  $script:MathlibMutex = [Threading.Mutex]::new($false, "Global\Erdos142-Mathlib-$sid")
  try {
    try { $acquired = $script:MathlibMutex.WaitOne([TimeSpan]::FromMinutes($WaitMinutes)) }
    catch [Threading.AbandonedMutexException] { $acquired = $true }
    if (-not $acquired) { throw "Timed out waiting for the Mathlib lock ($Owner)" }
  } catch { $script:MathlibMutex.Dispose(); throw }
}
function Exit-MathlibLock {
  try { $script:MathlibMutex.ReleaseMutex() } finally { $script:MathlibMutex.Dispose() }
}
