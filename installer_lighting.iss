[Setup]
AppName=Lighting Designer
AppVersion=2026.12.04.2305
; Distinct AppId so this installs/uninstalls independently from the full suite.
AppId={{4C1E9A72-3D8B-4F1A-9E6C-2A7B5D0F8C31}}
AppPublisher=Nanuvation
AppPublisherURL=https://nanuvation.appertini.com
AppSupportURL=https://nanuvation.appertini.com/lighting-design-suite
AppUpdatesURL=https://nanuvation.appertini.com/lighting-design-suite
DefaultDirName={autopf}\Lighting Designer
DefaultGroupName=Lighting Designer
OutputDir=dist
OutputBaseFilename=LightingDesigner-Setup-2026-12-04-2305
Compression=lzma2/fast
SolidCompression=no
ArchitecturesInstallIn64BitMode=x64compatible
DisableDirPage=no
DisableProgramGroupPage=no
PrivilegesRequired=admin
PrivilegesRequiredOverridesAllowed=dialog
CloseApplications=yes
CloseApplicationsFilter=LightingDesigner.exe
RestartApplications=no
SetupLogging=yes
SetupIconFile=assets\icon_lighting.ico
UninstallDisplayIcon={app}\LightingDesigner\LightingDesigner.exe
; Lighting Designer alone is smaller than the full suite (~1 GB)
ExtraDiskSpaceRequired=1073741824
InfoBeforeFile=install_notice.txt

[Languages]
Name: "english"; MessagesFile: "compiler:Default.isl"

[Files]
; LightingDesigner only
Source: "dist\LightingDesigner\*"; DestDir: "{app}\LightingDesigner"; Flags: recursesubdirs createallsubdirs

[Icons]
; Start Menu - Lighting Designer
Name: "{group}\Lighting Designer"; Filename: "{app}\LightingDesigner\LightingDesigner.exe"; IconFilename: "{app}\LightingDesigner\_internal\assets\icon_lighting.ico"
; Start Menu - Uninstall
Name: "{group}\Uninstall Lighting Designer"; Filename: "{uninstallexe}"
; Desktop icon (optional) - use {autodesktop} so it works for both admin and per-user installs
Name: "{autodesktop}\Lighting Designer"; Filename: "{app}\LightingDesigner\LightingDesigner.exe"; IconFilename: "{app}\LightingDesigner\_internal\assets\icon_lighting.ico"; Tasks: desktopicon

[Tasks]
Name: "desktopicon"; Description: "Create a desktop icon for Lighting Designer"; GroupDescription: "Additional icons:"; Flags: unchecked

[Run]
Filename: "{app}\LightingDesigner\LightingDesigner.exe"; Description: "Launch Lighting Designer"; Flags: nowait postinstall skipifsilent unchecked
