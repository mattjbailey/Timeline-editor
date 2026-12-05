$ErrorActionPreference = "Continue"
$py = "C:\app-2-2-2026\.venv\Scripts\python.exe"

# Build TimelinePlayer
Write-Host "=== Building TimelinePlayer ===" -ForegroundColor Green
& $py -m PyInstaller --noconsole --onedir --name TimelinePlayer `
    --icon assets\icon.ico `
    --add-data "player;player" `
    --add-data "lighting_designer;lighting_designer" `
    --add-data "shared;shared" `
    --add-data "dmx_filter_config.json;." `
    --hidden-import pythonosc.osc_message_builder `
    --hidden-import pythonosc.osc_message `
    --hidden-import PIL `
    --hidden-import PIL._tkinter_finder `
    player_main.py 2>&1 | Out-Null

if (Test-Path dist\TimelinePlayer\TimelinePlayer.exe) {
    Write-Host "TimelinePlayer: OK" -ForegroundColor Green
} else {
    Write-Host "TimelinePlayer: FAILED" -ForegroundColor Red
}

# Build LightingDesigner
Write-Host "=== Building LightingDesigner ===" -ForegroundColor Green
& $py -m PyInstaller --noconsole --onedir --name LightingDesigner `
    --icon assets\icon.ico `
    --add-data "lighting_designer;lighting_designer" `
    --add-data "shared;shared" `
    --add-binary "lighting_designer\libs\Processing.NDI.Lib.x64.dll;." `
    --hidden-import pythonosc.osc_message_builder `
    --hidden-import pythonosc.osc_message `
    --hidden-import PIL `
    --hidden-import PIL._tkinter_finder `
    --hidden-import soundcard `
    --hidden-import comtypes `
    --collect-all av `
    lighting_designer\main.py 2>&1 | Out-Null

if (Test-Path dist\LightingDesigner\LightingDesigner.exe) {
    # Remove Advanced NDI DLL that PyInstaller auto-detects from the dev machine.
    # The Standard DLL is the only one we want bundled — it works everywhere.
    $advDll = "dist\LightingDesigner\_internal\Processing.NDI.Lib.Advanced.x64.dll"
    if (Test-Path $advDll) {
        Remove-Item $advDll -Force
        Write-Host "  Removed unwanted Advanced NDI DLL from build" -ForegroundColor Yellow
    }
    Write-Host "LightingDesigner: OK" -ForegroundColor Green
} else {
    Write-Host "LightingDesigner: FAILED" -ForegroundColor Red
}

# Summary
Write-Host "`n=== Summary ===" -ForegroundColor Cyan
@("TimelineEditor","TimelinePlayer","LightingDesigner") | ForEach-Object {
    $p = "dist\$_\$_.exe"
    if (Test-Path $p) { Write-Host "  $_`: OK" -ForegroundColor Green }
    else { Write-Host "  $_`: MISSING" -ForegroundColor Red }
}
