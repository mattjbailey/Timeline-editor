[Setup]
AppName=Timeline Player
AppVersion=2026.12.04.2305
; Distinct AppId so this installs/uninstalls independently from the full suite.
AppId={{B2E4D3C5-6F7A-48B9-A1D2-2F3A4B5C6D7E}}
AppPublisher=Nanuvation
AppPublisherURL=https://nanuvation.appertini.com
AppSupportURL=https://nanuvation.appertini.com/lighting-design-suite
AppUpdatesURL=https://nanuvation.appertini.com/lighting-design-suite
DefaultDirName={autopf}\Timeline Player
DefaultGroupName=Timeline Player
OutputDir=dist
OutputBaseFilename=TimelinePlayer-Setup-2026-12-04-2305
Compression=lzma2/fast
SolidCompression=no
ArchitecturesInstallIn64BitMode=x64compatible
DisableDirPage=no
DisableProgramGroupPage=no
PrivilegesRequired=admin
PrivilegesRequiredOverridesAllowed=dialog
CloseApplications=yes
CloseApplicationsFilter=TimelinePlayer.exe
RestartApplications=no
SetupLogging=yes
SetupIconFile=assets\icon_player.ico
UninstallDisplayIcon={app}\TimelinePlayer\TimelinePlayer.exe
InfoBeforeFile=install_notice.txt

[Languages]
Name: "english"; MessagesFile: "compiler:Default.isl"

[Files]
; TimelinePlayer only
Source: "dist\TimelinePlayer\*"; DestDir: "{app}\TimelinePlayer"; Flags: recursesubdirs createallsubdirs

[Icons]
; Start Menu - Timeline Player
Name: "{group}\Timeline Player"; Filename: "{app}\TimelinePlayer\TimelinePlayer.exe"; IconFilename: "{app}\TimelinePlayer\_internal\assets\icon_player.ico"
; Start Menu - Uninstall
Name: "{group}\Uninstall Timeline Player"; Filename: "{uninstallexe}"
; Desktop icon (optional) - use {autodesktop} so it works for both admin and per-user installs
Name: "{autodesktop}\Timeline Player"; Filename: "{app}\TimelinePlayer\TimelinePlayer.exe"; IconFilename: "{app}\TimelinePlayer\_internal\assets\icon_player.ico"; Tasks: desktopicon

[Tasks]
Name: "desktopicon"; Description: "Create a desktop icon for Timeline Player"; GroupDescription: "Additional icons:"; Flags: unchecked

[Run]
Filename: "{app}\TimelinePlayer\TimelinePlayer.exe"; Description: "Launch Timeline Player"; Flags: nowait postinstall skipifsilent unchecked
