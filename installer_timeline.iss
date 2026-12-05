[Setup]
AppName=Timeline Editor
AppVersion=2026.12.04.2305
; Distinct AppId so this installs/uninstalls independently from the full suite.
AppId={{A1F3C2D4-5E6B-47A8-9C0D-1E2F3A4B5C6D}}
AppPublisher=Nanuvation
AppPublisherURL=https://nanuvation.appertini.com
AppSupportURL=https://nanuvation.appertini.com/lighting-design-suite
AppUpdatesURL=https://nanuvation.appertini.com/lighting-design-suite
DefaultDirName={autopf}\Timeline Editor
DefaultGroupName=Timeline Editor
OutputDir=dist
OutputBaseFilename=TimelineEditor-Setup-2026-12-04-2305
Compression=lzma2/fast
SolidCompression=no
ArchitecturesInstallIn64BitMode=x64compatible
DisableDirPage=no
DisableProgramGroupPage=no
PrivilegesRequired=admin
PrivilegesRequiredOverridesAllowed=dialog
CloseApplications=yes
CloseApplicationsFilter=TimelineEditor.exe
RestartApplications=no
SetupLogging=yes
SetupIconFile=assets\icon_timeline.ico
UninstallDisplayIcon={app}\TimelineEditor\TimelineEditor.exe
InfoBeforeFile=install_notice.txt

[Languages]
Name: "english"; MessagesFile: "compiler:Default.isl"

[Files]
; TimelineEditor only
Source: "dist\TimelineEditor\*"; DestDir: "{app}\TimelineEditor"; Flags: recursesubdirs createallsubdirs

[Icons]
; Start Menu - Timeline Editor
Name: "{group}\Timeline Editor"; Filename: "{app}\TimelineEditor\TimelineEditor.exe"; IconFilename: "{app}\TimelineEditor\_internal\assets\icon_timeline.ico"
; Start Menu - Uninstall
Name: "{group}\Uninstall Timeline Editor"; Filename: "{uninstallexe}"
; Desktop icon (optional) - use {autodesktop} so it works for both admin and per-user installs
Name: "{autodesktop}\Timeline Editor"; Filename: "{app}\TimelineEditor\TimelineEditor.exe"; IconFilename: "{app}\TimelineEditor\_internal\assets\icon_timeline.ico"; Tasks: desktopicon

[Tasks]
Name: "desktopicon"; Description: "Create a desktop icon for Timeline Editor"; GroupDescription: "Additional icons:"; Flags: unchecked

[Run]
Filename: "{app}\TimelineEditor\TimelineEditor.exe"; Description: "Launch Timeline Editor"; Flags: nowait postinstall skipifsilent unchecked
