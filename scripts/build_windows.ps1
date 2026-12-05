#requires -Version 5.1
<#
Build TimelineEditor on Windows and create an installer.
- Uses local venv if present ( .\.venv\Scripts\python.exe ), otherwise system Python.
- Installs PyInstaller if missing.
- Builds using TimelineEditor.spec (onedir output at dist/TimelineEditor).
- If Inno Setup's ISCC.exe is found, compiles installer. Otherwise, warns.
#>

$ErrorActionPreference = 'Stop'

function Get-Python {
    $venvPy = Join-Path $PWD ".venv\Scripts\python.exe"
    if (Test-Path $venvPy) { return $venvPy }
    $sysPy = Get-Command python -ErrorAction SilentlyContinue
    if ($sysPy) { return $sysPy.Path }
    $pyLauncher = Get-Command py -ErrorAction SilentlyContinue
    if ($pyLauncher) { return $pyLauncher.Path }
    throw "Python not found. Install Python 3.10+ or create .venv first."
}

function Ensure-Package($pythonPath, $pkg) {
    Write-Host "Ensuring package: $pkg" -ForegroundColor Cyan
    & $pythonPath -m pip show $pkg 2>$null | Out-Null
    if ($LASTEXITCODE -ne 0) {
        & $pythonPath -m pip install --upgrade pip
        & $pythonPath -m pip install $pkg
    }
}

# Select Python
$python = Get-Python
Write-Host "Using Python: $python" -ForegroundColor Green

# Install requirements if file exists
if (Test-Path 'requirements.txt') {
    Write-Host "Installing requirements.txt" -ForegroundColor Cyan
    & $python -m pip install -r requirements.txt
}

# Ensure PyInstaller
Ensure-Package -pythonPath $python -pkg 'pyinstaller'

# Clean previous builds
if (Test-Path 'dist') { Remove-Item -Recurse -Force 'dist' }
if (Test-Path 'build') { Remove-Item -Recurse -Force 'build' }

# Build using spec
Write-Host "Building executable with PyInstaller (spec)" -ForegroundColor Cyan
& $python -m PyInstaller --noconfirm --clean 'TimelineEditor.spec'

# Locate ISCC (Inno Setup Compiler)
$isccCmd = Get-Command iscc.exe -ErrorAction SilentlyContinue
if (-not $isccCmd) {
    $commonPath = 'C:\\Program Files\\Inno Setup 6\\ISCC.exe'
    if (Test-Path $commonPath) { $isccCmd = $commonPath }
}

if ($isccCmd) {
    Write-Host "Compiling installer with Inno Setup" -ForegroundColor Cyan
    New-Item -ItemType Directory -Force -Path 'installer_out' | Out-Null
    & $isccCmd 'installer.iss' /DAppVersion=local /O"installer_out"
    Write-Host "Installer output: installer_out" -ForegroundColor Green
} else {
    Write-Warning "Inno Setup not found. Install it or compile installer.iss manually in the GUI."
    Write-Host "You can install via Chocolatey: choco install innosetup -y" -ForegroundColor Yellow
}

Write-Host "Build complete. EXE at dist/TimelineEditor/TimelineEditor.exe" -ForegroundColor Green
