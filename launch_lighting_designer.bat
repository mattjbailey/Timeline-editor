@echo off
cd /d "%~dp0"
start "" /b .venv\Scripts\pythonw.exe lighting_designer\main.py %*
