#!/usr/bin/env pwsh
# Build ONLY the Timeline Editor application and its standalone installer.

$ErrorActionPreference = "Stop"

Write-Host "========================================" -ForegroundColor Cyan
Write-Host "Building Timeline Editor (standalone)" -ForegroundColor Cyan
Write-Host "========================================" -ForegroundColor Cyan

$venvPython = Join-Path $PSScriptRoot ".venv\Scripts\python.exe"
if (-not (Test-Path $venvPython)) {
    throw "Virtual environment Python not found at $venvPython"
}

# Activate virtual environment
& "$PSScriptRoot\.venv\Scripts\Activate.ps1"

# Ensure PyInstaller is installed
Write-Host "`nChecking PyInstaller..." -ForegroundColor Yellow
& $venvPython -m pip show pyinstaller | Out-Null
if ($LASTEXITCODE -ne 0) {
    Write-Host "Installing PyInstaller..." -ForegroundColor Yellow
    & $venvPython -m pip install pyinstaller
}

# Generate build version info (writes build_info.json + stamps installer scripts)
Write-Host "`nGenerating build version info..." -ForegroundColor Yellow
& $venvPython "$PSScriptRoot\tools\write_build_info.py"

# Build TimelineEditor
Write-Host "`n========================================" -ForegroundColor Green
Write-Host "Building TimelineEditor..." -ForegroundColor Green
Write-Host "========================================" -ForegroundColor Green
& $venvPython -m PyInstaller --noconfirm --noconsole --onedir --name TimelineEditor `
    --icon assets\icon_timeline.ico `
    --add-data "timeline;timeline" `
    --add-data "shared;shared" `
    --add-data "dmx_filter_config.json;." `
    --add-data "assets;assets" `
    --hidden-import appertini `
    --hidden-import appertini.client `
    --hidden-import appertini.licensing `
    --hidden-import appertini.offline `
    --hidden-import pythonosc.osc_message_builder `
    --hidden-import pythonosc.osc_message `
    main.py

Write-Host "`n========================================" -ForegroundColor Cyan
Write-Host "Build Complete!" -ForegroundColor Cyan
Write-Host "========================================" -ForegroundColor Cyan
Write-Host "`nExecutable is in the 'dist' folder:" -ForegroundColor White
Write-Host "  - dist\TimelineEditor\TimelineEditor.exe" -ForegroundColor White

# Build Inno Setup installer (Timeline Editor only)
Write-Host "`n========================================" -ForegroundColor Cyan
Write-Host "Building Installer..." -ForegroundColor Cyan
Write-Host "========================================" -ForegroundColor Cyan
& "C:\Program Files (x86)\Inno Setup 6\ISCC.exe" "$PSScriptRoot\installer_timeline.iss" /O"dist"
if ($LASTEXITCODE -ne 0) {
    Write-Host "Installer build FAILED" -ForegroundColor Red
    exit 1
}
Write-Host "`nInstaller: dist\TimelineEditor-Setup-*.exe" -ForegroundColor Green
