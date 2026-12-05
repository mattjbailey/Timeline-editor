#!/usr/bin/env pwsh
# Build all three applications as Windows executables

$ErrorActionPreference = "Stop"

Write-Host "========================================" -ForegroundColor Cyan
Write-Host "Building All Applications" -ForegroundColor Cyan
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

# Generate build version info (writes build_info.json to all app dirs, updates installer.iss)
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

# Build Player
Write-Host "`n========================================" -ForegroundColor Green
Write-Host "Building Player..." -ForegroundColor Green
Write-Host "========================================" -ForegroundColor Green
& $venvPython -m PyInstaller --noconfirm --noconsole --onedir --name TimelinePlayer `
    --icon assets\icon_player.ico `
    --add-data "player;player" `
    --add-data "lighting_designer;lighting_designer" `
    --add-data "shared;shared" `
    --add-data "dmx_filter_config.json;." `
    --add-data "assets;assets" `
    --hidden-import appertini `
    --hidden-import appertini.client `
    --hidden-import appertini.licensing `
    --hidden-import appertini.offline `
    --hidden-import pythonosc.osc_message_builder `
    --hidden-import pythonosc.osc_message `
    --hidden-import PIL `
    --hidden-import PIL._tkinter_finder `
    player_main.py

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
    --hidden-import numpy `
    --hidden-import imageio_ffmpeg `
    lighting_designer\main.py

Write-Host "`n========================================" -ForegroundColor Cyan
Write-Host "Build Complete!" -ForegroundColor Cyan
Write-Host "========================================" -ForegroundColor Cyan
Write-Host "`nExecutables are in the 'dist' folder:" -ForegroundColor White
Write-Host "  - dist\TimelineEditor\TimelineEditor.exe" -ForegroundColor White
Write-Host "  - dist\TimelinePlayer\TimelinePlayer.exe" -ForegroundColor White
Write-Host "  - dist\LightingDesigner\LightingDesigner.exe" -ForegroundColor White

# Build Inno Setup installer
Write-Host "`n========================================" -ForegroundColor Cyan
Write-Host "Building Installer..." -ForegroundColor Cyan
Write-Host "========================================" -ForegroundColor Cyan
& "C:\Program Files (x86)\Inno Setup 6\ISCC.exe" "$PSScriptRoot\installer.iss" /O"dist"
if ($LASTEXITCODE -ne 0) {
    Write-Host "Installer build FAILED" -ForegroundColor Red
    exit 1
}
Write-Host "`nInstaller: dist\LightingDesignSuite-Setup.exe" -ForegroundColor Green
