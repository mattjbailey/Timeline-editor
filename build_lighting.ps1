#!/usr/bin/env pwsh
# Build ONLY the Lighting Designer application and its standalone installer.

$ErrorActionPreference = "Stop"

Write-Host "========================================" -ForegroundColor Cyan
Write-Host "Building Lighting Designer (standalone)" -ForegroundColor Cyan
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

# Build Lighting Designer
Write-Host "`n========================================" -ForegroundColor Green
Write-Host "Building Lighting Designer..." -ForegroundColor Green
Write-Host "========================================" -ForegroundColor Green
# Bundle standard NDI SDK DLL only
& $venvPython -m PyInstaller --noconfirm --noconsole --onedir --name LightingDesigner `
    --icon assets\icon_lighting.ico `
    --add-data "lighting_designer;lighting_designer" `
    --add-data "shared;shared" `
    --add-data "assets;assets" `
    --add-binary "lighting_designer\libs\Processing.NDI.Lib.x64.dll;." `
    --hidden-import appertini `
    --hidden-import appertini.client `
    --hidden-import appertini.licensing `
    --hidden-import appertini.offline `
    --hidden-import pythonosc.osc_message_builder `
    --hidden-import pythonosc.osc_message `
    --hidden-import PIL `
    --hidden-import PIL._tkinter_finder `
    --collect-all pyaudiowpatch `
    --collect-all sounddevice `
    --collect-all soundcard `
    --collect-all comtypes `
    --collect-all av `
    --collect-all yt_dlp_ejs `
    --hidden-import numpy `
    --hidden-import imageio_ffmpeg `
    lighting_designer\main.py

Write-Host "`n========================================" -ForegroundColor Cyan
Write-Host "Build Complete!" -ForegroundColor Cyan
Write-Host "========================================" -ForegroundColor Cyan
Write-Host "`nExecutable is in the 'dist' folder:" -ForegroundColor White
Write-Host "  - dist\LightingDesigner\LightingDesigner.exe" -ForegroundColor White

# Build Inno Setup installer (Lighting Designer only)
Write-Host "`n========================================" -ForegroundColor Cyan
Write-Host "Building Installer..." -ForegroundColor Cyan
Write-Host "========================================" -ForegroundColor Cyan
& "C:\Program Files (x86)\Inno Setup 6\ISCC.exe" "$PSScriptRoot\installer_lighting.iss" /O"dist"
if ($LASTEXITCODE -ne 0) {
    Write-Host "Installer build FAILED" -ForegroundColor Red
    exit 1
}
Write-Host "`nInstaller: dist\LightingDesigner-Setup-*.exe" -ForegroundColor Green
