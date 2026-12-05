# TimelineEditor QA Checklist

Run through this checklist after making significant changes to ensure nothing broke.

## Quick Smoke Test (2 min)
- [ ] App launches without errors
- [ ] Can load an existing .timeline file
- [ ] Can load an audio file (WAV/MP3)
- [ ] Press Play - audio plays, playhead moves
- [ ] Press Stop - playback stops
- [ ] Click timeline to seek - playhead jumps immediately

## Playback & Transport (3 min)
- [ ] **Play button**: Playhead starts moving immediately (no delay)
- [ ] **Pause button**: Playback pauses, playhead stops
- [ ] **Stop button**: Playback stops, playhead returns to 0
- [ ] **Loop mode**: Toggle on, playback loops at end
- [ ] **Speed control**: Change to 0.5x, 2x - verify audio pitch/speed changes
- [ ] **Seek by click**: Click anywhere on timeline, playhead jumps there
- [ ] **Waveform visible**: Audio waveform renders during playback

## Arrow Key Scrubbing (2 min)
- [ ] **Scrub mode OFF**: Arrow keys do nothing special
- [ ] **Scrub mode ON + tap arrow**: Playhead jumps by scrub increment
- [ ] **Scrub mode ON + hold arrow**: Playback starts at 1x speed
- [ ] **Release arrow key**: Playback stops (when scrub mode is on)
- [ ] **Left arrow**: Moves/plays backward (or toward start)
- [ ] **Right arrow**: Moves/plays forward

## Timeline Rendering (2 min)
- [ ] **Waveform**: Audio waveform displays correctly
- [ ] **Session lanes**: Art-Net sessions show as colored bands
- [ ] **Playhead**: Red vertical line visible and moves during playback
- [ ] **Time ruler**: Shows time markers at top
- [ ] **Zoom in/out**: Mouse wheel or zoom controls work
- [ ] **Pan/scroll**: Horizontal scrollbar or drag works

## Markers (3 min)
- [ ] **SMPTE markers**: Display in lane, can drag to reposition
- [ ] **MIDI markers**: Display correctly, can edit
- [ ] **OSC markers**: Display correctly, can edit  
- [ ] **TTS markers**: Display correctly, can edit
- [ ] **Marker selection**: Click to select, shows highlight
- [ ] **Marker delete**: Delete key removes selected marker

## Art-Net (3 min)
- [ ] **Record**: Start recording, capture Art-Net packets
- [ ] **Stop recording**: Packets saved to session
- [ ] **Playback**: Recorded Art-Net plays back to network
- [ ] **Session priority**: Multiple sessions respect priority order
- [ ] **Universe filter**: Filter by universe works

## File Operations (2 min)
- [ ] **New timeline**: Creates empty timeline
- [ ] **Save timeline**: Saves .timeline and .meta files
- [ ] **Load timeline**: Restores all data including markers
- [ ] **Recent files**: Recent files menu populates
- [ ] **Audio binding**: Audio file path saved in .meta

## Settings Persistence (1 min)
- [ ] **Close and reopen**: Settings like target IP, scrub mode remembered
- [ ] **Window position**: Window remembers size/position

---

## How to Use

1. **Before committing**: Run Quick Smoke Test
2. **After major changes**: Run relevant section(s)
3. **Before release**: Run full checklist

## Reporting Issues

If a check fails, note:
- Which check failed
- Expected behavior
- Actual behavior
- Steps to reproduce
