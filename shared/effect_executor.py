"""
Shared effect execution module for Lighting Designer, Timeline Editor, and Player.

This module centralizes all fader-based effect control logic to ensure effects
play identically across all three applications. It handles:
- Fader level application to the effect engine
- Speed multiplier from fader position
- Auto-crossfade when starting new effects
- State tracking and thresholds
- Fader modes (fade, speed, fade_and_speed)
- Home position transitions
"""

import time
from dataclasses import dataclass, field
from typing import Optional, Callable, Any


@dataclass
class FaderState:
    """Track execution state of a single fader."""
    active: bool = False
    last_value: int = 0
    preset_id: str = ""
    last_update_time: float = field(default_factory=time.time)


class EffectExecutor:
    """Shared effect execution logic for all applications.
    
    This class ensures effects play identically whether they're triggered by:
    - Faders in Lighting Designer
    - Time-based markers in Timeline Editor
    - Queued timelines in Player
    
    By centralizing the execution control layer, any effect behavior changes
    automatically apply to all three apps.
    """
    
    def __init__(self, effect_engine: Any, fader_count: int = 16, 
                 logger: Optional[Callable] = None):
        """Initialize the effect executor.
        
        Args:
            effect_engine: The EffectEngine instance to control
            fader_count: Number of faders to track state for
            logger: Optional logging function (for debug output)
        """
        self.effect_engine = effect_engine
        self.fader_states = {f"fader_{i}": FaderState() for i in range(1, fader_count + 1)}
        self.cooldown = {}  # {fader_id: cooldown_time}
        self.logger = logger or self._default_logger
        
        # Configuration (from Lighting Designer)
        self.THRESHOLD = 2  # Fader must move above 2% to trigger
        self.COOLDOWN_TIME = 0.3  # 300ms cooldown after auto-crossfade
        self.MIN_SPEED = 25  # Minimum speed (25 BPM)
        self.MAX_SPEED = 400  # Maximum speed (4.0x at 400 BPM)
    
    @staticmethod
    def _default_logger(msg: str):
        """Default logger - just prints to console."""
        print(f"[EffectExecutor] {msg}")
    
    def trigger_effect(self, fader_id: str, effect_params: Any, fader_value: int,
                      fader_mode: str = 'fade', auto_crossfade: bool = True) -> bool:
        """Trigger or update an effect from a fader position.
        
        This is the main entry point for Timeline, Player, and any other apps
        that need to execute effects with fader-level control.
        
        Args:
            fader_id: Unique identifier for this fader/effect slot
            effect_params: EffectParameters object with effect configuration
            fader_value: Fader position 0-100
            fader_mode: 'fade' | 'speed' | 'fade_and_speed'
            auto_crossfade: Whether to stop other effects when starting this one
            
        Returns:
            True if effect is active, False if stopped
        """
        if fader_id not in self.fader_states:
            self.fader_states[fader_id] = FaderState()
        
        state = self.fader_states[fader_id]
        is_in_cooldown = self._check_cooldown(fader_id)
        
        # Detect significant movement for snap-to-effect behavior
        significant_movement = abs(fader_value - state.last_value) >= 5
        
        # Determine if we should start a new effect
        should_start = (
            fader_value > self.THRESHOLD and not state.active
        ) or (
            fader_value > self.THRESHOLD and state.active and 
            significant_movement and not is_in_cooldown
        )
        
        if should_start:
            self.logger(f"Starting effect on {fader_id} at {fader_value}%, mode={fader_mode}")
            
            # Auto-crossfade: stop other effects if configured
            if auto_crossfade and not is_in_cooldown:
                self._stop_other_effects(exclude_fader_id=fader_id)
            
            # DEBUG: Log effect parameters BEFORE any modifications
            self.logger(f"[DEBUG] Original effect_type: {effect_params.effect_type}")
            self.logger(f"[DEBUG] strobe_subtab_enabled: {getattr(effect_params, 'strobe_subtab_enabled', 'NOT SET')}")
            self.logger(f"[DEBUG] intensity: {effect_params.intensity}, min: {effect_params.intensity_min}, max: {effect_params.intensity_max}")
            self.logger(f"[DEBUG] speed_bpm: {effect_params.speed_bpm}")
            self.logger(f"[DEBUG] color: {effect_params.color}")
            self.logger(f"[DEBUG] target_groups: {effect_params.target_groups}")
            self.logger(f"[DEBUG] target_fixtures: {effect_params.target_fixtures}")
            
            # CRITICAL: Check if strobe subtab is enabled (like Lighting Designer does)
            # If strobe_subtab_enabled=True, we must change effect_type to 'strobe'
            # This is the ONLY way strobe fixtures work correctly!
            if hasattr(effect_params, 'strobe_subtab_enabled') and effect_params.strobe_subtab_enabled:
                self.logger(f"[DEBUG] *** STROBE SUBTAB ENABLED - CONVERTING TO STROBE EFFECT ***")
                original_type = effect_params.effect_type
                effect_params.effect_type = 'strobe'
                self.logger(f"[DEBUG] Changed effect_type: {original_type} -> {effect_params.effect_type}")
                
                # Ensure intensity range is set for proper strobe flashing
                if effect_params.intensity_min == effect_params.intensity_max:
                    effect_params.intensity_min = 0  # Full off
                    effect_params.intensity_max = 100  # Full on
                    self.logger(f"[DEBUG] Set strobe intensity range: {effect_params.intensity_min}-{effect_params.intensity_max}")
            
            # Apply fader level based on mode
            if fader_mode == 'speed':
                # Speed mode: always full brightness, fader only controls speed
                self.effect_engine._fader_level = 1.0
            else:
                # Fade mode (or fade_and_speed): fader controls brightness
                fader_level = fader_value / 100.0
                self.effect_engine._fader_level = fader_level
            
            self.logger(f"[DEBUG] Fader level set to: {self.effect_engine._fader_level:.2f}")
            
            # Apply speed multiplier if mode includes speed
            if fader_mode in ('speed', 'fade_and_speed'):
                speed = self._calculate_speed_from_fader(fader_value)
                effect_params.speed_bpm = speed
                self.logger(f"Speed set to {speed} BPM ({speed/100:.2f}x)")
            
            # DEBUG: Log final effect parameters before starting
            self.logger(f"[DEBUG] === FINAL EFFECT PARAMETERS ===")
            self.logger(f"[DEBUG] effect_type: {effect_params.effect_type}")
            self.logger(f"[DEBUG] intensity: {effect_params.intensity}, min: {effect_params.intensity_min}, max: {effect_params.intensity_max}")
            self.logger(f"[DEBUG] speed_bpm: {effect_params.speed_bpm}")
            self.logger(f"[DEBUG] fader_level: {self.effect_engine._fader_level:.2f}")
            
            # Start the effect
            self.logger(f"[DEBUG] Calling effect_engine.start_effect()...")
            self.effect_engine.start_effect(effect_params)
            self.logger(f"[DEBUG] Effect started successfully")
            
            # Re-apply fader level after start (thread safety)
            if fader_mode == 'speed':
                self.effect_engine._fader_level = 1.0
            else:
                self.effect_engine._fader_level = fader_value / 100.0
            
            state.active = True
            state.preset_id = getattr(effect_params, 'description', fader_id)
            state.last_update_time = time.time()
            
            return True
        
        elif fader_value <= self.THRESHOLD and state.active:
            # Fader dropped below threshold - stop effect
            self.logger(f"Stopping effect on {fader_id}")
            self.effect_engine.stop_effect(blackout=True, send_home=False)
            self.effect_engine._fader_level = 1.0
            state.active = False
            state.last_value = fader_value
            
            return False
        
        elif fader_value > self.THRESHOLD and state.active:
            # Effect already active - update parameters if they changed
            fader_level = fader_value / 100.0
            
            # Update fader level if mode supports it
            if fader_mode in ('fade', 'fade_and_speed'):
                self.effect_engine._fader_level = fader_level
            
            # Update speed if mode supports it
            if fader_mode in ('speed', 'fade_and_speed'):
                speed = self._calculate_speed_from_fader(fader_value)
                if hasattr(effect_params, 'speed_bpm'):
                    effect_params.speed_bpm = speed
            
            state.last_update_time = time.time()
            return True
        
        state.last_value = fader_value
        return state.active
    
    def stop_all_effects(self, blackout: bool = True, send_home: bool = True):
        """Stop all currently active effects."""
        for state in self.fader_states.values():
            if state.active:
                self.effect_engine.stop_effect(blackout=blackout, send_home=send_home)
                state.active = False
        self.logger("All effects stopped")
    
    def _stop_other_effects(self, exclude_fader_id: str = ""):
        """Stop all active effects except the specified fader (auto-crossfade)."""
        for fader_id, state in self.fader_states.items():
            if fader_id != exclude_fader_id and state.active:
                self.logger(f"Auto-crossfade: stopping {fader_id}")
                self.effect_engine.stop_effect(blackout=False, send_home=False)
                state.active = False
                # Set cooldown to prevent immediate re-triggering
                self.cooldown[fader_id] = time.time()
    
    def _calculate_speed_from_fader(self, fader_value: int) -> int:
        """Calculate effect speed BPM from fader position (0-100).
        
        Maps fader range to BPM range:
        - Fader at 0%: MIN_SPEED (25 BPM = 0.25x)
        - Fader at 100%: MAX_SPEED (400 BPM = 4.0x)
        - Fader at 50%: ~212 BPM = 2.12x
        
        Args:
            fader_value: Fader position 0-100
            
        Returns:
            Speed in BPM (25-400)
        """
        normalized = fader_value / 100.0
        speed = int(self.MIN_SPEED + normalized * (self.MAX_SPEED - self.MIN_SPEED))
        return max(self.MIN_SPEED, min(self.MAX_SPEED, speed))
    
    def _check_cooldown(self, fader_id: str) -> bool:
        """Check if a fader is in cooldown after auto-crossfade.
        
        Returns True if cooldown is active, False otherwise.
        Also removes expired cooldowns.
        """
        if fader_id not in self.cooldown:
            return False
        
        elapsed = time.time() - self.cooldown[fader_id]
        if elapsed > self.COOLDOWN_TIME:
            del self.cooldown[fader_id]
            return False
        
        return True
    
    def set_fader_mode(self, fader_id: str, mode: str):
        """Set the fader mode for a specific fader.
        
        Args:
            fader_id: Fader identifier
            mode: 'fade' | 'speed' | 'fade_and_speed'
        """
        if mode not in ('fade', 'speed', 'fade_and_speed'):
            raise ValueError(f"Invalid fader mode: {mode}")
        # This would typically be stored with fader state in real implementation
        self.logger(f"Fader {fader_id} mode set to {mode}")
    
    def get_active_faders(self) -> list[str]:
        """Get list of currently active fader IDs."""
        return [fid for fid, state in self.fader_states.items() if state.active]
    
    def get_fader_state(self, fader_id: str) -> Optional[FaderState]:
        """Get the state of a specific fader."""
        return self.fader_states.get(fader_id)
