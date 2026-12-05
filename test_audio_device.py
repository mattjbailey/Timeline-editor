#!/usr/bin/env python
"""
Direct audio device test - capture raw audio and show levels.
"""
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import numpy as np
import sounddevice as sd
import time

def list_devices():
    """List all available audio devices."""
    print("Available devices:")
    devices = sd.query_devices()
    for i, dev in enumerate(devices):
        print(f"  [{i}] {dev['name']}")
        if dev.get('max_input_channels', 0) > 0:
            print(f"       Input channels: {dev['max_input_channels']}")

def test_device(device_index=None, duration=10, sample_rate=48000):
    """
    Record audio from device and show live levels.
    """
    print(f"\n[TEST] Recording from device {device_index} for {duration} seconds...")
    print(f"[TEST] Sample rate: {sample_rate} Hz")
    
    try:
        # Create stream
        stream = sd.InputStream(
            device=device_index,
            samplerate=sample_rate,
            channels=2,
            blocksize=1024,
            dtype='float32'
        )
        
        print(f"[TEST] Stream opened successfully")
        print(f"[TEST] Stream samplerate: {stream.samplerate}")
        
        # Record and monitor levels
        stream.start()
        print(f"[TEST] Stream started")
        
        start_time = time.time()
        frames_captured = 0
        max_rms = -120.0
        max_peak = -120.0
        
        while time.time() - start_time < duration:
            # Read available audio
            audio_chunk, _ = stream.read(1024)
            
            if audio_chunk.size == 0:
                time.sleep(0.01)
                continue
            
            frames_captured += 1
            
            # Compute levels for each channel
            for ch in range(audio_chunk.shape[1] if audio_chunk.ndim > 1 else 1):
                if audio_chunk.ndim > 1:
                    sig = audio_chunk[:, ch]
                else:
                    sig = audio_chunk
                
                rms = float(np.sqrt(np.mean(sig**2)))
                peak = float(np.max(np.abs(sig)))
                
                db_rms = -120.0 if rms <= 1e-9 else 20.0 * float(np.log10(rms))
                db_peak = -120.0 if peak <= 1e-9 else 20.0 * float(np.log10(peak))
                
                max_rms = max(max_rms, db_rms)
                max_peak = max(max_peak, db_peak)
                
                ch_name = f"Ch{ch}"
                print(f"[{ch_name}] RMS: {db_rms:7.1f} dB, Peak: {db_peak:7.1f} dB", end='\r')
        
        stream.stop()
        stream.close()
        
        print(f"\n[TEST] Captured {frames_captured} frames")
        print(f"[TEST] Max RMS: {max_rms:.1f} dB")
        print(f"[TEST] Max Peak: {max_peak:.1f} dB")
        
        if max_rms < -80:
            print("[TEST] ⚠ WARNING: Audio levels are very low or no signal detected")
        elif max_rms < -40:
            print("[TEST] ⚠ WARNING: Audio levels are quiet, check source")
        else:
            print("[TEST] ✓ Audio levels are good")
        
        return max_rms, max_peak
    
    except Exception as e:
        print(f"[TEST] ERROR: {e}")
        import traceback
        traceback.print_exc()
        return None, None

if __name__ == '__main__':
    try:
        list_devices()
        
        # Try to find PreSonus device
        print("\n" + "="*60)
        print("Testing PreSonus device (if available)...")
        print("="*60)
        
        devices = sd.query_devices()
        presound_idx = None
        for i, dev in enumerate(devices):
            if 'presound' in dev['name'].lower() or 'audiobox' in dev['name'].lower():
                presound_idx = i
                print(f"Found PreSonus device at index {i}: {dev['name']}")
                break
        
        if presound_idx is not None:
            test_device(device_index=presound_idx, duration=10, sample_rate=48000)
        else:
            print("PreSonus device not found, testing default device...")
            test_device(device_index=None, duration=10, sample_rate=48000)
    
    except Exception as e:
        print(f"FATAL: {e}")
        import traceback
        traceback.print_exc()
        sys.exit(1)
