$ErrorActionPreference = 'Stop'
& python -I -B (Join-Path $PSScriptRoot 'replay.py')
if ($LASTEXITCODE -ne 0) { throw 'Matching verification failed' }
