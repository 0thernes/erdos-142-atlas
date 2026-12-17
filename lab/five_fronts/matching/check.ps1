$ErrorActionPreference = 'Stop'
Push-Location -LiteralPath $PSScriptRoot
try {
  $previousLeanPath = $env:LEAN_PATH
  if (!$env:MATHLIB_DIR) { throw 'Set MATHLIB_DIR to a built Mathlib checkout.' }
  $math = (Resolve-Path -LiteralPath $env:MATHLIB_DIR).Path
  if ((git -C $math rev-parse HEAD) -ne '56a005855ea17e0b0958f73ec801ae140b0a1679') { throw 'Wrong Mathlib revision' }
  $base = Join-Path $math '.lake/packages'
  if (!(Test-Path -LiteralPath $base)) { $base = Split-Path $math -Parent }
  $paths = @($math) + @((Get-ChildItem -LiteralPath $base -Directory).FullName)
  $env:LEAN_PATH = (($paths | ForEach-Object {Join-Path $_ '.lake/build/lib/lean'} | Where-Object {Test-Path -LiteralPath $_} | Select-Object -Unique) -join [IO.Path]::PathSeparator)
  lean +leanprover/lean4:v4.35.0 -j 1 -DwarningAsError=true Scalar.lean
  if ($LASTEXITCODE) { throw 'Lean verification failed' }
  lean +leanprover/lean4:v4.35.0 -j 1 -DwarningAsError=true Ceiling.lean
  if ($LASTEXITCODE) { throw 'Ceiling verification failed' }
  python -I -B verify.py
  if ($LASTEXITCODE) { throw 'Exact verification failed' }
} finally {
  $env:LEAN_PATH = $previousLeanPath
  Pop-Location
}
