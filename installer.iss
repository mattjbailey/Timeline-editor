[Setup]
AppName=Lighting Design Suite
AppVersion=2026.12.04.2305
AppId={{9B5CB3E8-7F4C-4A5E-9F3B-EE0D4D34B1D7}}
AppPublisher=Nanuvation
AppPublisherURL=https://nanuvation.appertini.com
AppSupportURL=https://nanuvation.appertini.com/lighting-design-suite
AppUpdatesURL=https://nanuvation.appertini.com/lighting-design-suite
DefaultDirName={autopf}\Lighting Design Suite
DefaultGroupName=Lighting Design Suite
OutputDir=dist
OutputBaseFilename=LightingDesignSuite-Setup-2026-12-04-2305
Compression=lzma2/fast
SolidCompression=no
ArchitecturesInstallIn64BitMode=x64compatible
DisableDirPage=no
DisableProgramGroupPage=no
PrivilegesRequired=admin
PrivilegesRequiredOverridesAllowed=dialog
CloseApplications=yes
CloseApplicationsFilter=LightingDesigner.exe,TimelineEditor.exe,TimelinePlayer.exe
RestartApplications=no
SetupLogging=yes
SetupIconFile=assets\icon_timeline.ico
UninstallDisplayIcon={app}\TimelineEditor\TimelineEditor.exe
; The installed suite is large (~2 GB); warn users about disk space
ExtraDiskSpaceRequired=2147483648
InfoBeforeFile=install_notice.txt

[Languages]
Name: "english"; MessagesFile: "compiler:Default.isl"

[Files]
; TimelineEditor
Source: "dist\TimelineEditor\*"; DestDir: "{app}\TimelineEditor"; Flags: recursesubdirs createallsubdirs
; TimelinePlayer
Source: "dist\TimelinePlayer\*"; DestDir: "{app}\TimelinePlayer"; Flags: recursesubdirs createallsubdirs
; LightingDesigner
Source: "dist\LightingDesigner\*"; DestDir: "{app}\LightingDesigner"; Flags: recursesubdirs createallsubdirs

[Icons]
; Start Menu - Timeline Editor
Name: "{group}\Timeline Editor"; Filename: "{app}\TimelineEditor\TimelineEditor.exe"; IconFilename: "{app}\TimelineEditor\_internal\assets\icon_timeline.ico"
; Start Menu - Timeline Player
Name: "{group}\Timeline Player"; Filename: "{app}\TimelinePlayer\TimelinePlayer.exe"; IconFilename: "{app}\TimelinePlayer\_internal\assets\icon_player.ico"
; Start Menu - Lighting Designer
Name: "{group}\Lighting Designer"; Filename: "{app}\LightingDesigner\LightingDesigner.exe"; IconFilename: "{app}\LightingDesigner\_internal\assets\icon_lighting.ico"
; Start Menu - Uninstall
Name: "{group}\Uninstall Lighting Design Suite"; Filename: "{uninstallexe}"
; Desktop icons (optional) - use {autodesktop} so it works for both admin and per-user installs
Name: "{autodesktop}\Timeline Editor"; Filename: "{app}\TimelineEditor\TimelineEditor.exe"; IconFilename: "{app}\TimelineEditor\_internal\assets\icon_timeline.ico"; Tasks: desktopicon
Name: "{autodesktop}\Timeline Player"; Filename: "{app}\TimelinePlayer\TimelinePlayer.exe"; IconFilename: "{app}\TimelinePlayer\_internal\assets\icon_player.ico"; Tasks: desktopicon
Name: "{autodesktop}\Lighting Designer"; Filename: "{app}\LightingDesigner\LightingDesigner.exe"; IconFilename: "{app}\LightingDesigner\_internal\assets\icon_lighting.ico"; Tasks: desktopicon

[Tasks]
Name: "desktopicon"; Description: "Create desktop icons for all applications"; GroupDescription: "Additional icons:"; Flags: unchecked

[Run]
Filename: "{app}\TimelineEditor\TimelineEditor.exe"; Description: "Launch Timeline Editor"; Flags: nowait postinstall skipifsilent unchecked
Filename: "{app}\TimelinePlayer\TimelinePlayer.exe"; Description: "Launch Timeline Player"; Flags: nowait postinstall skipifsilent unchecked
Filename: "{app}\LightingDesigner\LightingDesigner.exe"; Description: "Launch Lighting Designer"; Flags: nowait postinstall skipifsilent unchecked