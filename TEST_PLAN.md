# TimelineEditor Comprehensive Test Plan

## Prerequisites
- Built TimelineEditor installed or available in `dist/TimelineEditor/`
- A `.timeline` file with Art-Net data (multiple universes preferred)
- A video file (MP4/MKV) loaded or loadable into the timeline
- A secondary monitor for fullscreen video testing
- NDI Studio Monitor or another NDI receiver running on the network
- Art-Net monitor software (e.g., DMXControl, sACNView, or similar)
- Optional: MIDI device for MIDI marker testing

---

## 1. Basic Playback (No Video)

### 1.1 Play / Stop
1. Load a `.timeline` file with Art-Net data (no video)
2. Click **Play** → Verify playhead moves, Art-Net packets are sent
3. Click **Stop** → Verify playhead resets to 0, Art-Net output stops
4. **Expected**: Clean play/stop cycle, no leftover packets

### 1.2 Playhead Seek + Play
1. Click on the timeline at a non-zero position (e.g., middle)
2. Click **Play** → Verify playback starts from the seeked position
3. Click **Stop**
4. **Expected**: Art-Net playback starts from the correct position

### 1.3 Repeated Play/Stop (Stability)
1. Rapidly click Play then Stop 10 times in quick succession
2. **Expected**: No crash, no stuck state, playhead always resets to 0 on stop

---

## 2. Video Playback

### 2.1 Load Video
1. Load a video file via **File > Load Video** or through a `.meta` sidecar
2. Verify the preview window appears (if **Show Preview** is enabled)
3. Verify the video shows the first frame
4. **Expected**: Video loaded, preview shows first frame

### 2.2 Play Video
1. Click **Play** → Verify video starts in preview window
2. Verify audio plays from the video
3. Click **Stop** → Verify:
   - Video STOPS completely (preview shows black or first frame)
   - Audio STOPS completely
   - Playhead resets to 0
4. **Expected**: Video and audio stop cleanly on Stop

### 2.3 Video Fullscreen
1. Enable **Fullscreen on Play** and select a target monitor
2. Click **Play** → Verify:
   - Fullscreen video appears on the target monitor
   - Preview also updates (if Show Preview enabled)
   - Audio plays
3. Click **Stop** → Verify:
   - Fullscreen output stops (shows black)
   - Preview stops
   - Audio stops
4. **Expected**: Clean fullscreen stop

### 2.4 Seek + Play (Video)
1. Seek to a non-zero position
2. Click **Play** → Verify:
   - Video starts from the seeked position (not from beginning)
   - Audio starts from the seeked position (not from beginning)
   - Fullscreen starts from seeked position
3. Click **Stop**
4. **Expected**: Video/audio sync at seeked position

### 2.5 Play-Stop-Play (Video Regression)
1. Load a video
2. Click **Play** → wait 2 seconds → Click **Stop**
3. Click **Play** again → Verify video/audio start from beginning
4. Click **Stop** again
5. Repeat steps 2-4 three more times
6. **Expected**: Every cycle works correctly - video plays and stops cleanly every time

### 2.6 Seek-Play-Stop-Seek-Play (Video)
1. Seek to 50%
2. Play → verify video starts at 50%
3. Stop → verify everything stops
4. Seek to 25%
5. Play → verify video starts at 25%
6. Stop
7. **Expected**: Each play starts from the last seeked position

---

## 3. NDI Output

### 3.1 NDI Enable
1. Open **Settings** panel
2. Enable **NDI Output** checkbox
3. Set source name (e.g., "TimelineEditor")
4. Set resolution (e.g., 1280x720)
5. Open **NDI Studio Monitor** on the network
6. **Expected**: NDI source "TimelineEditor" appears in NDI Studio Monitor

### 3.2 NDI + Video Play
1. Ensure NDI is enabled and Studio Monitor is open
2. Load a video
3. Click **Play** → Verify:
   - NDI output shows the video in Studio Monitor
   - Preview window also shows video
   - Audio plays
4. Click **Stop** → Verify:
   - NDI output stops (goes black or disconnects)
5. **Expected**: NDI receives video frames during playback

### 3.3 NDI After Stop/Play
1. With NDI enabled and a video loaded:
2. Play → Stop → Play → Stop → Play
3. Check NDI Studio Monitor at each Play cycle
4. **Expected**: NDI video appears consistently in every play cycle

### 3.4 NDI Persistence
1. Enable NDI in settings
2. Close and reopen TimelineEditor
3. Load a video, click Play
4. **Expected**: NDI is auto-enabled on startup (setting persisted)

### 3.5 NDI Without Video
1. Enable NDI but don't load a video
2. **Expected**: NDI stays inactive (no error), log shows "No video player – skipping start"

---

## 4. Art-Net / DMX

### 4.1 Blackout on Stop
1. Load a timeline with Art-Net data
2. Connect Art-Net monitor
3. Play → observe DMX values being sent
4. Stop → Verify:
   - All channels go to 0 (blackout) on all universes
   - Then home positions are sent (if configured)
5. **Expected**: Clean blackout on stop

### 4.2 Art-Net Sync with Video
1. Load timeline with Art-Net + video
2. Play and verify DMX packets are timed correctly with video
3. **Expected**: DMX output matches timeline timing

---

## 5. Audio Playback (Without Video)

### 5.1 Audio Seek + Play
1. Load a timeline with an audio file (no video)
2. Seek to a non-zero position
3. Play → Verify audio starts from seeked position
4. Stop → Verify audio stops
5. **Expected**: Audio syncs with playhead position

---

## 6. Markers

### 6.1 MIDI Markers
1. Load timeline with MIDI markers
2. Connect MIDI output device
3. Play → Verify MIDI notes are sent at correct times
4. Stop → Verify no lingering MIDI output
5. **Expected**: MIDI fires at correct positions

### 6.2 OSC Markers
1. Load timeline with OSC markers
2. Start an OSC receiver
3. Play → Verify OSC messages sent at correct times
4. **Expected**: OSC messages arrive at correct times

---

## 7. Edge Cases

### 7.1 Empty Timeline Play
1. Create new empty timeline (no data, no audio, no video)
2. Try to Play → Should show warning dialog
3. **Expected**: User-friendly warning, no crash

### 7.2 Very Short Timeline
1. Load a timeline that's only 0.5 seconds long
2. Play → Should play and auto-stop quickly
3. **Expected**: Clean auto-stop at end

### 7.3 Loop Mode
1. Enable loop mode with a loop region
2. Play → Verify:
   - Playback loops at the loop end
   - Video/audio seek back to loop start
   - DMX restarts from loop start
3. Stop → Everything stops cleanly
4. **Expected**: Seamless looping

---

## 8. Build Verification

### 8.1 Built Exe Launches
1. Run `dist/TimelineEditor/TimelineEditor.exe`
2. **Expected**: App launches without console window

### 8.2 NDI DLL Present
1. Verify `dist/TimelineEditor/_internal/lighting_designer/libs/Processing.NDI.Lib.x64.dll` exists
2. **Expected**: DLL present in build

### 8.3 Shared Module Present
1. Verify `dist/TimelineEditor/_internal/shared/ndi_output.py` exists
2. Verify `dist/TimelineEditor/_internal/shared/video_player.py` exists
3. **Expected**: All shared modules present

---

## Test Matrix Summary

| Test | Area | Priority | Pass/Fail |
|------|------|----------|-----------|
| 1.1 | Basic Play/Stop | HIGH | |
| 1.2 | Seek + Play | HIGH | |
| 1.3 | Rapid Play/Stop | HIGH | |
| 2.1 | Load Video | HIGH | |
| 2.2 | Play Video | **CRITICAL** | |
| 2.3 | Video Fullscreen | HIGH | |
| 2.4 | Seek + Play Video | **CRITICAL** | |
| 2.5 | Play-Stop-Play Video | **CRITICAL** | |
| 2.6 | Seek-Play-Stop Cycle | **CRITICAL** | |
| 3.1 | NDI Enable | **CRITICAL** | |
| 3.2 | NDI + Video Play | **CRITICAL** | |
| 3.3 | NDI After Stop/Play | **CRITICAL** | |
| 3.4 | NDI Persistence | MEDIUM | |
| 3.5 | NDI Without Video | LOW | |
| 4.1 | Blackout on Stop | HIGH | |
| 4.2 | Art-Net Sync | MEDIUM | |
| 5.1 | Audio Seek + Play | HIGH | |
| 6.1 | MIDI Markers | MEDIUM | |
| 6.2 | OSC Markers | MEDIUM | |
| 7.1 | Empty Timeline | LOW | |
| 7.2 | Short Timeline | LOW | |
| 7.3 | Loop Mode | MEDIUM | |
| 8.1 | Built Exe Launches | HIGH | |
| 8.2 | NDI DLL Present | HIGH | |
| 8.3 | Shared Module Present | HIGH | |
