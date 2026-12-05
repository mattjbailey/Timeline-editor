"""
Shared theme definitions for Timeline Editor and Timeline Player.

Provides consistent light/dark theme colors and styling.
"""

from dataclasses import dataclass
from typing import Dict, Tuple


@dataclass
class Theme:
    """Color theme for Timeline applications."""
    
    # Core colors
    bg: str                    # Main background
    fg: str                    # Main foreground (text)
    panel_bg: str              # Panel/sidebar background
    panel_fg: str              # Panel foreground
    
    # Interactive elements
    button_bg: str             # Button background
    button_fg: str             # Button foreground
    button_active_bg: str      # Button when pressed
    button_hover_bg: str       # Button on hover
    
    # Input elements
    entry_bg: str              # Text entry background
    entry_fg: str              # Text entry foreground
    entry_border: str          # Entry border color
    
    # Selection and highlighting
    select_bg: str             # Selected item background
    select_fg: str             # Selected item foreground
    highlight: str             # Accent/highlight color
    
    # Status colors
    success: str               # Success/green
    warning: str               # Warning/yellow
    error: str                 # Error/red
    info: str                  # Info/blue
    
    # Timeline-specific
    timeline_bg: str           # Timeline canvas background
    timeline_grid: str         # Grid lines
    playhead: str              # Playhead color
    waveform: str              # Audio waveform color
    
    # Cue states (for Player)
    cue_standby: str           # Standby cue
    cue_armed: str             # Armed cue
    cue_running: str           # Running cue
    cue_complete: str          # Completed cue
    
    # Transport
    transport_bg: str          # Transport bar background
    transport_play: str        # Play button active
    transport_record: str      # Record button active
    transport_stop: str        # Stop button color


# Light theme
LIGHT_THEME = Theme(
    # Core
    bg="#ffffff",
    fg="#333333",
    panel_bg="#f5f5f5",
    panel_fg="#333333",
    
    # Buttons
    button_bg="#e0e0e0",
    button_fg="#333333",
    button_active_bg="#c0c0c0",
    button_hover_bg="#d0d0d0",
    
    # Inputs
    entry_bg="#ffffff",
    entry_fg="#333333",
    entry_border="#cccccc",
    
    # Selection
    select_bg="#0078d4",
    select_fg="#ffffff",
    highlight="#0078d4",
    
    # Status
    success="#28a745",
    warning="#ffc107",
    error="#dc3545",
    info="#17a2b8",
    
    # Timeline
    timeline_bg="#ffffff",
    timeline_grid="#e0e0e0",
    playhead="#ff4444",
    waveform="#4a90d9",
    
    # Cue states
    cue_standby="#e0e0e0",
    cue_armed="#ffc107",
    cue_running="#28a745",
    cue_complete="#6c757d",
    
    # Transport
    transport_bg="#f0f0f0",
    transport_play="#28a745",
    transport_record="#dc3545",
    transport_stop="#6c757d"
)


# Dark theme
DARK_THEME = Theme(
    # Core
    bg="#1e1e1e",
    fg="#d4d4d4",
    panel_bg="#252526",
    panel_fg="#d4d4d4",
    
    # Buttons
    button_bg="#3c3c3c",
    button_fg="#d4d4d4",
    button_active_bg="#505050",
    button_hover_bg="#454545",
    
    # Inputs
    entry_bg="#3c3c3c",
    entry_fg="#d4d4d4",
    entry_border="#555555",
    
    # Selection
    select_bg="#264f78",
    select_fg="#ffffff",
    highlight="#0078d4",
    
    # Status
    success="#4ec9b0",
    warning="#dcdcaa",
    error="#f14c4c",
    info="#569cd6",
    
    # Timeline
    timeline_bg="#1e1e1e",
    timeline_grid="#333333",
    playhead="#ff6666",
    waveform="#569cd6",
    
    # Cue states
    cue_standby="#3c3c3c",
    cue_armed="#dcdcaa",
    cue_running="#4ec9b0",
    cue_complete="#6a6a6a",
    
    # Transport
    transport_bg="#252526",
    transport_play="#4ec9b0",
    transport_record="#f14c4c",
    transport_stop="#6a6a6a"
)


def get_theme(name: str = "light") -> Theme:
    """
    Get a theme by name.
    
    Args:
        name: Theme name ("light" or "dark")
    
    Returns:
        Theme object
    """
    if name.lower() == "dark":
        return DARK_THEME
    return LIGHT_THEME


def get_ttk_style_map(theme: Theme) -> Dict[str, Dict]:
    """
    Get ttk style configuration for a theme.
    
    Returns a dict that can be used with ttk.Style().configure()
    """
    return {
        '.': {
            'configure': {
                'background': theme.bg,
                'foreground': theme.fg,
                'fieldbackground': theme.entry_bg
            }
        },
        'TFrame': {
            'configure': {
                'background': theme.bg
            }
        },
        'TLabel': {
            'configure': {
                'background': theme.bg,
                'foreground': theme.fg
            }
        },
        'TButton': {
            'configure': {
                'background': theme.button_bg,
                'foreground': theme.button_fg
            }
        },
        'TEntry': {
            'configure': {
                'fieldbackground': theme.entry_bg,
                'foreground': theme.entry_fg
            }
        },
        'TCheckbutton': {
            'configure': {
                'background': theme.bg,
                'foreground': theme.fg
            }
        },
        'TRadiobutton': {
            'configure': {
                'background': theme.bg,
                'foreground': theme.fg
            }
        },
        'TCombobox': {
            'configure': {
                'fieldbackground': theme.entry_bg,
                'foreground': theme.entry_fg,
                'background': theme.button_bg
            }
        },
        'Treeview': {
            'configure': {
                'background': theme.panel_bg,
                'foreground': theme.fg,
                'fieldbackground': theme.panel_bg
            },
            'map': {
                'background': [('selected', theme.select_bg)],
                'foreground': [('selected', theme.select_fg)]
            }
        },
        'Treeview.Heading': {
            'configure': {
                'background': theme.button_bg,
                'foreground': theme.fg
            }
        },
        'TNotebook': {
            'configure': {
                'background': theme.panel_bg
            }
        },
        'TNotebook.Tab': {
            'configure': {
                'background': theme.panel_bg,
                'foreground': theme.fg
            },
            'map': {
                'background': [('selected', theme.bg)]
            }
        }
    }


def apply_theme_to_tk(root, theme: Theme) -> None:
    """
    Apply theme colors to a Tk root window.
    
    Args:
        root: Tk root or Toplevel window
        theme: Theme to apply
    """
    root.configure(bg=theme.bg)
    
    # Configure ttk styles
    try:
        from tkinter import ttk
        style = ttk.Style()
        
        style_map = get_ttk_style_map(theme)
        for style_name, config in style_map.items():
            if 'configure' in config:
                style.configure(style_name, **config['configure'])
            if 'map' in config:
                style.map(style_name, **config['map'])
    except Exception as e:
        print(f"Warning: Could not apply ttk theme: {e}")


# Cue colors for visual distinction
CUE_COLORS = [
    "#3498db",  # Blue
    "#2ecc71",  # Green
    "#e74c3c",  # Red
    "#9b59b6",  # Purple
    "#f39c12",  # Orange
    "#1abc9c",  # Teal
    "#e91e63",  # Pink
    "#00bcd4",  # Cyan
    "#ff5722",  # Deep Orange
    "#795548",  # Brown
]


def get_cue_color(index: int) -> str:
    """Get a color for a cue based on its index."""
    return CUE_COLORS[index % len(CUE_COLORS)]
