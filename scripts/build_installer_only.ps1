#!/usr/bin/env pwsh
$ErrorActionPreference = 'Stop'

$root = Split-Path -Parent (Split-Path -Parent $MyInvocation.MyCommand.Path)
Set-Location $root

$python = Join-Path $root '.venv\Scripts\python.exe'
if (-not (Test-Path $python)) {
    throw "Python not found at $python"
}

& $python '.\tools\write_build_info.py'

$iscc = 'C:\Program Files (x86)\Inno Setup 6\ISCC.exe'
if (-not (Test-Path $iscc)) {
    throw "ISCC not found at $iscc"
}

& $iscc '.\installer.iss' /O'dist'
if ($LASTEXITCODE -ne 0) {
    throw "Installer build failed with exit code $LASTEXITCODE"
}

$latest = Get-ChildItem '.\dist' -File |
    Where-Object { $_.Name -like 'LightingDesignSuite-Setup-*.exe' } |
    Sort-Object LastWriteTime -Descending |
    Select-Object -First 1

if (-not $latest) {
    throw 'No versioned installer file found in dist after build.'
}

Write-Host "Installer built:" -ForegroundColor Green
Write-Host "  $($latest.FullName)" -ForegroundColor Green
Write-Host "  LastWrite: $($latest.LastWriteTime.ToString('yyyy-MM-dd HH:mm:ss'))" -ForegroundColor Green
Write-Host "  SizeMB: $([math]::Round($latest.Length / 1MB, 2))" -ForegroundColor Green
