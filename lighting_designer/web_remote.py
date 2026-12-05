"""Simple HTTP web remote for LightingDesigner.

Serves a mobile-optimised single-page app on a configurable port (default 8765).
Uses only Python built-in modules so no extra PyInstaller dependencies are needed.

PIN authentication reuses the same lock_pin_hash/lock_pin_salt stored in
app_settings by the Lock Screen feature.  Leave the PIN blank on the login
page if no lock-screen PIN has been configured (open mode).

All GUI/playback calls are dispatched to the Qt main thread via a command
queue that is drained every 100 ms by a QTimer — never calling Qt from the
background HTTP-server thread.
"""
from __future__ import annotations

import json
import queue
import secrets
import socket
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from typing import TYPE_CHECKING

from PyQt6.QtCore import QObject, QTimer, pyqtSignal

if TYPE_CHECKING:
    pass  # LightingDesignerWindow referenced via strings to avoid circular import

# ---------------------------------------------------------------------------
#  Module-level shared state (written on Qt main thread, read on HTTP thread)
# ---------------------------------------------------------------------------

_command_queue: queue.SimpleQueue = queue.SimpleQueue()
_active_tokens: set[str] = set()

# Snapshot of GUI state — updated on the Qt main thread every 100 ms.
# HTTP handlers read this dict; they never touch Qt objects directly.
_shared_state: dict = {
    "volume": 100,
    "active_cue_id": "",
    "active_song_index": -1,
    "active_song_id": "",
    "is_playing": False,
    "now_playing": "—",
    "songs": [],   # list of {id, name, color, type}
    "cues": [],    # list of {id, name, items:[{id,name}]}
    "preset_pages": [],  # list of {id, name, presets:[{id,name,color,category}]}
    "shortcut_pages": [], # list of {id, name, shortcuts:[{id,name,color,osc_enabled,midi_enabled}]}
}

# ---------------------------------------------------------------------------
#  Embedded single-page HTML/JS app (mobile-optimised)
# ---------------------------------------------------------------------------

_HTML = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,user-scalable=no">
<title>LD Remote</title>
<style>
:root{--bg:#111;--card:#1e1e2e;--accent:#a78bfa;--btn:#2e2e4e;--active:#7c3aed;--text:#e2e8f0;--sub:#94a3b8;--r:12px;--off:#7f1d1d;--off-hover:#991b1b}
*{box-sizing:border-box;margin:0;padding:0}
body{background:var(--bg);color:var(--text);font-family:system-ui,sans-serif;height:100dvh;display:flex;flex-direction:column;overflow:hidden}
/* Login */
#login{display:flex;flex-direction:column;align-items:center;justify-content:center;height:100dvh;gap:16px;padding:24px}
#login h1{font-size:1.6rem;color:var(--accent)}
#login p{color:var(--sub);font-size:.85rem;text-align:center;max-width:260px}
#pin-input{background:var(--card);border:2px solid var(--btn);color:var(--text);font-size:2rem;padding:10px 20px;border-radius:var(--r);width:180px;text-align:center;letter-spacing:8px}
#login-btn{background:var(--accent);color:#fff;border:none;border-radius:var(--r);padding:12px 36px;font-size:1rem;cursor:pointer;font-weight:600}
#err{color:#f87171;font-size:.9rem;min-height:1.2em}
/* Main app */
#app{display:none;flex-direction:column;height:100dvh}
#tabs{display:flex;border-bottom:1px solid #2a2a3e;flex-shrink:0}
.tab{flex:1;padding:14px 8px;text-align:center;background:transparent;border:none;color:var(--sub);font-size:.95rem;cursor:pointer;transition:color .15s}
.tab.active{color:var(--accent);border-bottom:2px solid var(--accent)}
/* Now-playing card */
#now-playing{padding:10px 16px;background:var(--card);border-bottom:1px solid #2a2a3e;flex-shrink:0;display:flex;align-items:center;gap:10px;min-height:54px}
#np-dot{width:10px;height:10px;border-radius:50%;background:#4b5563;flex-shrink:0;transition:background .3s}
#np-dot.playing{background:#22c55e;animation:pulse 1.2s ease-in-out infinite}
#np-dot.paused{background:#f59e0b}
@keyframes pulse{0%,100%{opacity:1}50%{opacity:.35}}
#np-text{flex:1;min-width:0}
#np-status{font-size:.7rem;color:var(--sub);text-transform:uppercase;letter-spacing:.06em;margin-bottom:2px}
#np-title{font-size:.95rem;font-weight:600;color:var(--text);white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
/* Cue selector bar */
#cue-selector-bar{display:none;align-items:center;gap:8px;padding:8px 12px;background:var(--card);border-bottom:1px solid #2a2a3e;flex-shrink:0}
#cue-selector-bar label{color:var(--sub);font-size:.85rem;white-space:nowrap}
#cue-select{flex:1;background:#2e2e4e;color:var(--text);border:1px solid #4a4a6e;border-radius:6px;padding:6px 10px;font-size:.9rem}
#search-bar{display:flex;align-items:center;gap:8px;padding:8px 12px;background:var(--card);border-bottom:1px solid #2a2a3e;flex-shrink:0}
#search-bar label{color:var(--sub);font-size:.85rem;white-space:nowrap}
#tab-search{flex:1;background:#2e2e4e;color:var(--text);border:1px solid #4a4a6e;border-radius:6px;padding:8px 10px;font-size:.9rem}
#panels{flex:1;overflow-y:auto;padding:12px}
/* Buttons */
.grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(140px,1fr));gap:10px}
.item-btn{background:var(--btn);border:2px solid transparent;border-radius:var(--r);padding:16px 12px;min-height:80px;color:var(--text);font-size:.9rem;cursor:pointer;text-align:left;word-break:break-word;transition:background .1s,border-color .1s;display:flex;flex-direction:column;justify-content:space-between;width:100%}
.item-btn.playing{border-color:var(--accent);background:rgba(124,58,237,.25)}
.item-btn:active{background:#3e3e6e}
.item-btn.off-btn{background:var(--off);border-color:#b91c1c;color:#fca5a5;font-weight:700;font-size:1rem;justify-content:center;align-items:center;min-height:80px}
.item-btn.off-btn:active{background:var(--off-hover)}
.badge{background:#7c3aed;color:#fff;font-size:.7rem;padding:2px 6px;border-radius:4px;margin-top:6px;display:inline-block}
.empty{color:var(--sub);text-align:center;padding:40px 20px;font-size:.95rem}
/* Transport */
#transport{display:flex;gap:8px;padding:10px 12px;background:var(--card);border-top:1px solid #2a2a3e;flex-shrink:0}
.tr-btn{flex:1;background:var(--btn);border:none;border-radius:8px;color:var(--text);font-size:1.2rem;padding:10px;cursor:pointer}
.tr-btn.stop-btn{background:#7f1d1d;color:#fca5a5}
.tr-btn:active{background:#3e3e6e}
/* Volume */
#vol-bar{display:flex;align-items:center;gap:12px;padding:10px 16px;background:var(--card);border-top:1px solid #2a2a3e;flex-shrink:0}
#vol-bar label{color:var(--sub);font-size:.85rem;white-space:nowrap}
#vol-slider{flex:1;accent-color:var(--accent);height:28px;cursor:pointer}
#vol-val{color:var(--text);font-size:.9rem;min-width:40px;text-align:right}
</style>
</head>
<body>

<!-- Login screen -->
<div id="login">
  <h1>LD Remote</h1>
  <p>Enter your lock-screen PIN.<br>Leave blank if no PIN is configured.</p>
  <input id="pin-input" type="password" inputmode="numeric" maxlength="16" placeholder="PIN">
  <button id="login-btn" onclick="doLogin()">Connect</button>
  <div id="err"></div>
</div>

<!-- Main app -->
<div id="app">
  <div id="tabs">
    <button class="tab active" onclick="showTab('songs')">🎵 Songs</button>
    <button class="tab" onclick="showTab('cues')">📋 Cues</button>
    <button class="tab" onclick="showTab('presets')">✨ Presets</button>
    <button class="tab" onclick="showTab('shortcuts')">📡 Shortcuts</button>
  </div>
  <div id="now-playing">
    <div id="np-dot"></div>
    <div id="np-text">
      <div id="np-status">Stopped</div>
      <div id="np-title">Nothing playing</div>
    </div>
  </div>
  <div id="search-bar">
    <label for="tab-search">Filter:</label>
    <input id="tab-search" type="search" placeholder="Search songs..." oninput="onSearchInput(this.value)">
  </div>
  <!-- Cue selector — only visible on Cues tab with multiple cues -->
  <div id="cue-selector-bar">
    <label>Cue:</label>
    <select id="cue-select" onchange="onCueSelect()"></select>
  </div>
  <!-- Preset page selector -->
  <div id="preset-page-bar" style="display:none;align-items:center;gap:8px;padding:8px 12px;background:var(--card);border-bottom:1px solid #2a2a3e;flex-shrink:0">
    <label style="color:var(--sub);font-size:.85rem;white-space:nowrap">Page:</label>
    <select id="preset-page-select" onchange="onPresetPageSelect()"
            style="flex:1;background:#2e2e4e;color:var(--text);border:1px solid #4a4a6e;border-radius:6px;padding:6px 10px;font-size:.9rem"></select>
  </div>
  <!-- Shortcut page selector -->
  <div id="shortcut-page-bar" style="display:none;align-items:center;gap:8px;padding:8px 12px;background:var(--card);border-bottom:1px solid #2a2a3e;flex-shrink:0">
    <label style="color:var(--sub);font-size:.85rem;white-space:nowrap">Page:</label>
    <select id="shortcut-page-select" onchange="onShortcutPageSelect()"
            style="flex:1;background:#2e2e4e;color:var(--text);border:1px solid #4a4a6e;border-radius:6px;padding:6px 10px;font-size:.9rem"></select>
  </div>
  <div id="panels"></div>
  <div id="transport">
    <button class="tr-btn" title="Previous" onclick="tr('prev')">⏮</button>
    <button class="tr-btn stop-btn" title="Stop / Off" onclick="tr('stop')">⏹ Stop</button>
    <button class="tr-btn" title="Next" onclick="tr('next')">⏭</button>
  </div>
  <div id="vol-bar">
    <label>🔊 Vol</label>
    <input id="vol-slider" type="range" min="0" max="100" value="100"
           oninput="onVolInput(this.value)">
    <span id="vol-val">100%</span>
  </div>
</div>

<script>
'use strict';
let TOKEN = '';
let currentTab = 'songs';
let selectedCueId = '';        // which cue is shown in the Cues tab
let selectedPresetPageId = '';  // which preset page is shown
let selectedShortcutPageId = ''; // which shortcut page is shown
let searchQueryByTab = {songs:'', cues:'', presets:'', shortcuts:''};
let state = {volume:100, active_cue_id:'', active_song_index:-1, active_song_id:'', is_playing:false, now_playing:'—', songs:[], cues:[], preset_pages:[], shortcut_pages:[]};
let volDebounce = null;
let pollTimeout = null;

// ── Auth ─────────────────────────────────────────────────────────────────────
async function doLogin() {
  const pin = document.getElementById('pin-input').value;
  const r = await fetch('/api/auth', {
    method:'POST',
    headers:{'Content-Type':'application/json'},
    body: JSON.stringify({pin})
  });
  const d = await r.json().catch(() => ({ok:false, error:'Server error'}));
  if (d.ok) {
    TOKEN = d.token;
    document.getElementById('login').style.display = 'none';
    document.getElementById('app').style.display = 'flex';
    startPolling();
  } else {
    document.getElementById('err').textContent = d.error || 'Incorrect PIN';
  }
}
document.getElementById('pin-input').addEventListener('keydown', e => {
  if (e.key === 'Enter') doLogin();
});
updateSearchBar();

// ── Tab switching ─────────────────────────────────────────────────────────────
function showTab(tab) {
  currentTab = tab;
  document.querySelectorAll('.tab').forEach((t, i) => {
    t.classList.toggle('active', i === ['songs','cues','presets','shortcuts'].indexOf(tab));
  });
  updateSearchBar();
  updateCueSelectorBar();
  updatePresetPageBar();
  updateShortcutPageBar();
  renderPanel();
}

function updateSearchBar() {
  const input = document.getElementById('tab-search');
  if (!input) return;
  const placeholders = {
    songs: 'Search songs...',
    cues: 'Search songs in cue...',
    presets: 'Search presets or category...',
    shortcuts: 'Search shortcuts...'
  };
  input.placeholder = placeholders[currentTab] || 'Search...';
  input.value = searchQueryByTab[currentTab] || '';
}

function onSearchInput(value) {
  searchQueryByTab[currentTab] = value || '';
  renderPanel();
}

function currentSearchQuery() {
  return (searchQueryByTab[currentTab] || '').trim().toLowerCase();
}

// ── Cue selector ──────────────────────────────────────────────────────────────
function updateCueSelectorBar() {
  const bar = document.getElementById('cue-selector-bar');
  const sel = document.getElementById('cue-select');
  if (!bar || !sel) return;
  const cues = state.cues || [];
  if (currentTab !== 'cues' || cues.length <= 1) {
    bar.style.display = 'none';
    return;
  }
  bar.style.display = 'flex';
  // Rebuild options only when cue list changes
  const oldIds = Array.from(sel.options).map(o => o.value).join(',');
  const newIds = cues.map(c => c.id).join(',');
  if (oldIds !== newIds) {
    sel.innerHTML = '';
    cues.forEach(c => {
      const o = document.createElement('option');
      o.value = c.id;
      o.textContent = c.name;
      sel.appendChild(o);
    });
  }
  // Keep selection in sync
  if (!selectedCueId || !cues.find(c => c.id === selectedCueId)) {
    selectedCueId = cues[0].id;
  }
  sel.value = selectedCueId;
}

function onCueSelect() {
  const sel = document.getElementById('cue-select');
  if (!sel) return;
  selectedCueId = sel.value;
  renderPanel();
}

// ── Preset page selector ──────────────────────────────────────────────────────
function updatePresetPageBar() {
  const bar = document.getElementById('preset-page-bar');
  const sel = document.getElementById('preset-page-select');
  if (!bar || !sel) return;
  const pages = state.preset_pages || [];
  if (currentTab !== 'presets' || pages.length <= 1) {
    bar.style.display = 'none';
    return;
  }
  bar.style.display = 'flex';
  const oldIds = Array.from(sel.options).map(o => o.value).join(',');
  const newIds = pages.map(p => p.id).join(',');
  if (oldIds !== newIds) {
    sel.innerHTML = '';
    pages.forEach(p => {
      const o = document.createElement('option');
      o.value = p.id; o.textContent = p.name;
      sel.appendChild(o);
    });
  }
  if (!selectedPresetPageId || !pages.find(p => p.id === selectedPresetPageId))
    selectedPresetPageId = pages[0].id;
  sel.value = selectedPresetPageId;
}

function onPresetPageSelect() {
  const sel = document.getElementById('preset-page-select');
  if (!sel) return;
  selectedPresetPageId = sel.value;
  renderPanel();
}

// ── Shortcut page selector ──────────────────────────────────────────────
function updateShortcutPageBar() {
  const bar = document.getElementById('shortcut-page-bar');
  const sel = document.getElementById('shortcut-page-select');
  if (!bar || !sel) return;
  const pages = state.shortcut_pages || [];
  if (currentTab !== 'shortcuts' || pages.length <= 1) {
    bar.style.display = 'none';
    return;
  }
  bar.style.display = 'flex';
  const oldIds = Array.from(sel.options).map(o => o.value).join(',');
  const newIds = pages.map(p => p.id).join(',');
  if (oldIds !== newIds) {
    sel.innerHTML = '';
    pages.forEach(p => {
      const o = document.createElement('option');
      o.value = p.id; o.textContent = p.name;
      sel.appendChild(o);
    });
  }
  if (!selectedShortcutPageId || !pages.find(p => p.id === selectedShortcutPageId))
    selectedShortcutPageId = pages[0].id;
  sel.value = selectedShortcutPageId;
}

function onShortcutPageSelect() {
  const sel = document.getElementById('shortcut-page-select');
  if (!sel) return;
  selectedShortcutPageId = sel.value;
  renderPanel();
}

// ── API helper ────────────────────────────────────────────────────────────────
async function api(path, method='GET', body=null) {
  const opts = {method, headers:{'X-Token': TOKEN}};
  if (body !== null) {
    opts.body = JSON.stringify(body);
    opts.headers['Content-Type'] = 'application/json';
  }
  try {
    const r = await fetch(path, opts);
    if (r.status === 401) {
      // Token expired (e.g. server restarted) — show login screen again
      TOKEN = '';
      document.getElementById('app').style.display = 'none';
      document.getElementById('login').style.display = 'flex';
      document.getElementById('err').textContent = 'Session expired — please log in again.';
      clearTimeout(pollTimeout);
      return {ok: false, error: 'unauthorized'};
    }
    return await r.json();
  } catch(e) { return {ok:false, error:String(e)}; }
}

// ── Render ────────────────────────────────────────────────────────────────────
function renderPanel() {
  const p = document.getElementById('panels');
  if (currentTab === 'songs') renderSongs(p);
  else if (currentTab === 'cues') renderCues(p);
  else if (currentTab === 'presets') renderPresets(p);
  else renderShortcuts(p);
}

function offBtn() {
  return `<button class="item-btn off-btn" onclick="doOff()">⚫ OFF</button>`;
}

function renderSongs(p) {
  const songs = state.songs || [];
  if (!songs.length) { p.innerHTML = '<div class="empty">No items in project</div>'; return; }
  const q = currentSearchQuery();
  const filtered = q ? songs.filter(s => (s.name || '').toLowerCase().includes(q)) : songs;
  if (!filtered.length) { p.innerHTML = '<div class="empty">No songs match your search</div>'; return; }
  let h = '<div class="grid">' + offBtn();
  for (const s of filtered) {
    const playing = state.active_song_id === s.id && state.is_playing;
    h += `<button class="item-btn${playing?' playing':''}"
             style="border-top:3px solid ${esc(s.color||'#7c3aed')}"
             onclick="playSong('${esc(s.id)}')">
            <span>${esc(s.name)}</span>
            ${playing ? '<span class="badge">▶ Playing</span>' : ''}
          </button>`;
  }
  h += '</div>';
  p.innerHTML = h;
}

function renderCues(p) {
  const cues = state.cues || [];
  if (!cues.length) { p.innerHTML = '<div class="empty">No cues in project</div>'; return; }

  // Single-cue: show it. Multi-cue: show the selected one.
  const cueToShow = cues.length === 1
    ? cues[0]
    : (cues.find(c => c.id === selectedCueId) || cues[0]);

  if (!selectedCueId) selectedCueId = cueToShow.id;

  const isActive = state.active_cue_id === cueToShow.id;
  const q = currentSearchQuery();
  const items = cueToShow.items || [];
  const filteredItems = q ? items.filter(item => (item.name || '').toLowerCase().includes(q)) : items;
  if (!filteredItems.length) { p.innerHTML = '<div class="empty">No cue items match your search</div>'; return; }
  let h = '<div class="grid">' + offBtn();
  filteredItems.forEach((item) => {
    const idx = items.findIndex(i => i.id === item.id);
    if (idx < 0) return;
    const playing = isActive && state.active_song_index === idx && state.is_playing;
    h += `<button class="item-btn${playing?' playing':''}"
             onclick="playCueAt('${esc(cueToShow.id)}',${idx})">
            <span>${esc(item.name)}</span>
            ${playing ? '<span class="badge">▶ Now</span>' : ''}
          </button>`;
  });
  h += '</div>';
  p.innerHTML = h;
}

function renderPresets(p) {
  const pages = state.preset_pages || [];
  if (!pages.length) { p.innerHTML = '<div class="empty">No presets in project</div>'; return; }
  const page = pages.length === 1
    ? pages[0]
    : (pages.find(pg => pg.id === selectedPresetPageId) || pages[0]);
  if (!selectedPresetPageId) selectedPresetPageId = page.id;
  const presets = page.presets || [];
  if (!presets.length) { p.innerHTML = '<div class="empty">No presets on this page</div>'; return; }
  const q = currentSearchQuery();
  const filtered = q
    ? presets.filter(pr => ((pr.name || '').toLowerCase().includes(q) || (pr.category || '').toLowerCase().includes(q)))
    : presets;
  if (!filtered.length) { p.innerHTML = '<div class="empty">No presets match your search</div>'; return; }
  let h = '<div class="grid">' + offBtn();
  for (const pr of filtered) {
    const col = esc(pr.color || '#a78bfa');
    h += `<button class="item-btn"
             style="border-top:3px solid ${col}"
             onclick="firePreset('${esc(pr.id)}')">
            <span>${esc(pr.name)}</span>
            <span style="font-size:.7rem;color:${col};margin-top:4px">${esc(pr.category||'')}</span>
          </button>`;
  }
  h += '</div>';
  p.innerHTML = h;
}

function renderShortcuts(p) {
  const pages = state.shortcut_pages || [];
  if (!pages.length) { p.innerHTML = '<div class="empty">No OSC/MIDI shortcuts in project</div>'; return; }
  const page = pages.length === 1
    ? pages[0]
    : (pages.find(pg => pg.id === selectedShortcutPageId) || pages[0]);
  if (!selectedShortcutPageId) selectedShortcutPageId = page.id;
  const shortcuts = page.shortcuts || [];
  if (!shortcuts.length) { p.innerHTML = '<div class="empty">No shortcuts on this page</div>'; return; }
  const q = currentSearchQuery();
  const filtered = q ? shortcuts.filter(sc => (sc.name || '').toLowerCase().includes(q)) : shortcuts;
  if (!filtered.length) { p.innerHTML = '<div class="empty">No shortcuts match your search</div>'; return; }
  let h = '<div class="grid">';
  for (const sc of filtered) {
    const col = esc(sc.color || '#c97a50');
    const badges = [];
    if (sc.osc_enabled) badges.push('<span class="badge" style="background:#0e7490">OSC</span>');
    if (sc.midi_enabled) badges.push('<span class="badge" style="background:#7c3aed">MIDI</span>');
    h += `<button class="item-btn"
             style="border-top:3px solid ${col}"
             onclick="fireShortcut('${esc(sc.id)}')">
            <span>${esc(sc.name)}</span>
            <span>${badges.join(' ')}</span>
          </button>`;
  }
  h += '</div>';
  p.innerHTML = h;
}

function esc(s) {
  return String(s||'')
    .replace(/&/g,'&amp;').replace(/</g,'&lt;')
    .replace(/>/g,'&gt;').replace(/"/g,'&quot;');
}

// ── Actions ───────────────────────────────────────────────────────────────────
async function playSong(id) {
  await api('/api/song/play', 'POST', {id});
}
async function playCueAt(cue_id, index) {
  await api('/api/cue/play', 'POST', {cue_id, index});
}
async function fireShortcut(id) {
  await api('/api/shortcut/fire', 'POST', {id});
}
async function firePreset(id) {
  await api('/api/preset/fire', 'POST', {id});
}
async function doOff() {
  await api('/api/stop', 'POST');
}
async function tr(action) {
  if (action === 'stop') await api('/api/stop', 'POST');
  else if (action === 'next') await api('/api/cue/next', 'POST');
  else if (action === 'prev') await api('/api/cue/prev', 'POST');
}

function onVolInput(v) {
  document.getElementById('vol-val').textContent = v + '%';
  clearTimeout(volDebounce);
  volDebounce = setTimeout(() => api('/api/volume', 'POST', {value: parseInt(v, 10)}), 200);
}

// ── State polling ─────────────────────────────────────────────────────────────
function startPolling() { schedulePoll(0); }

function schedulePoll(delay) {
  clearTimeout(pollTimeout);
  pollTimeout = setTimeout(doPoll, delay);
}

async function doPoll() {
  const d = await api('/api/state');
  if (d && !d.error) {
    const changed = (
      d.is_playing !== state.is_playing ||
      d.active_cue_id !== state.active_cue_id ||
      d.active_song_index !== state.active_song_index ||
      d.active_song_id !== state.active_song_id ||
      d.volume !== state.volume ||
      JSON.stringify(d.songs) !== JSON.stringify(state.songs) ||
      JSON.stringify(d.cues) !== JSON.stringify(state.cues) ||
      JSON.stringify(d.preset_pages) !== JSON.stringify(state.preset_pages) ||
      JSON.stringify(d.shortcut_pages) !== JSON.stringify(state.shortcut_pages)
    );
    const wasEmpty = !state.songs.length && !state.cues.length &&
                     !state.preset_pages.length && !state.shortcut_pages.length;
    state = d;
    // Update now-playing card
    const dot = document.getElementById('np-dot');
    const npStatus = document.getElementById('np-status');
    const npTitle = document.getElementById('np-title');
    if (d.is_playing) {
      dot.className = 'playing';
      npStatus.textContent = 'Now Playing';
      // Strip leading "▶  " prefix if present
      npTitle.textContent = (d.now_playing || '').replace(/^▶\s+/, '') || '…';
    } else {
      dot.className = '';
      npStatus.textContent = 'Stopped';
      npTitle.textContent = 'Nothing playing';
    }
    const slider = document.getElementById('vol-slider');
    if (!slider.matches(':active')) {
      slider.value = d.volume;
      document.getElementById('vol-val').textContent = d.volume + '%';
    }
    if (changed || wasEmpty) {
      updateCueSelectorBar();
      updatePresetPageBar();
      updateShortcutPageBar();
      renderPanel();
    }
  }
  schedulePoll(1500);
}
</script>
</body>
</html>
"""

# ---------------------------------------------------------------------------
#  HTTP request handler
# ---------------------------------------------------------------------------

class _RemoteHandler(BaseHTTPRequestHandler):
    """Handles all HTTP requests for the web remote."""

    # Injected by WebRemoteServer before serving starts
    gui_ref = None

    def log_message(self, format, *args):  # noqa: A002 — suppress access log
        pass

    # ------------------------------------------------------------------
    #  Helpers
    # ------------------------------------------------------------------

    def _send_json(self, data: dict, code: int = 200) -> None:
        body = json.dumps(data).encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Access-Control-Allow-Origin", "*")
        self.end_headers()
        self.wfile.write(body)

    def _send_html(self, html: str) -> None:
        body = html.encode("utf-8")
        self.send_response(200)
        self.send_header("Content-Type", "text/html; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def _auth_ok(self) -> bool:
        token = (self.headers.get("X-Token")
                 or self.headers.get("Authorization", "").removeprefix("Bearer ").strip())
        return bool(token) and token in _active_tokens

    def _read_json(self) -> dict:
        try:
            length = int(self.headers.get("Content-Length", 0))
            if length > 0:
                return json.loads(self.rfile.read(length))
        except Exception:
            pass
        return {}

    # ------------------------------------------------------------------
    #  CORS pre-flight
    # ------------------------------------------------------------------

    def do_OPTIONS(self):  # noqa: N802
        self.send_response(200)
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Methods", "GET, POST, OPTIONS")
        self.send_header("Access-Control-Allow-Headers", "X-Token, Content-Type, Authorization")
        self.end_headers()

    # ------------------------------------------------------------------
    #  GET
    # ------------------------------------------------------------------

    def do_GET(self):  # noqa: N802
        if self.path in ("/", "/index.html"):
            self._send_html(_HTML)
        elif self.path == "/api/state":
            self._get_state()
        elif self.path == "/api/debug":
            # Returns full state snapshot — no auth required for local diagnostics
            import copy
            self._send_json(copy.deepcopy(_shared_state))
        else:
            self._send_json({"error": "not found"}, 404)

    # ------------------------------------------------------------------
    #  POST
    # ------------------------------------------------------------------

    def do_POST(self):  # noqa: N802
        route_map = {
            "/api/auth":      self._post_auth,
            "/api/song/play": self._post_song_play,
            "/api/cue/play":  self._post_cue_play,
            "/api/stop":         self._post_stop,      # universal stop
            "/api/cue/stop":     self._post_stop,      # alias kept for compatibility
            "/api/cue/next":     self._post_cue_next,
            "/api/cue/prev":     self._post_cue_prev,
            "/api/shortcut/fire": self._post_shortcut_fire,
            "/api/preset/fire":  self._post_preset_fire,
            "/api/volume":       self._post_volume,
        }
        handler = route_map.get(self.path)
        if handler:
            handler()
        else:
            self._send_json({"error": "not found"}, 404)

    # ------------------------------------------------------------------
    #  Route implementations
    # ------------------------------------------------------------------

    def _post_auth(self):
        data = self._read_json()
        pin = str(data.get("pin", ""))
        settings = getattr(self.gui_ref, "app_settings", {}) or {}
        stored_hash = settings.get("lock_pin_hash", "")
        salt = settings.get("lock_pin_salt", "")

        if not stored_hash or not salt:
            # No PIN configured — open access
            token = secrets.token_urlsafe(32)
            _active_tokens.add(token)
            self._send_json({"ok": True, "token": token})
            return

        try:
            try:
                from .lock_screen import verify_pin
            except ImportError:
                from lock_screen import verify_pin  # type: ignore
            if verify_pin(pin, stored_hash, salt):
                token = secrets.token_urlsafe(32)
                _active_tokens.add(token)
                self._send_json({"ok": True, "token": token})
            else:
                self._send_json({"ok": False, "error": "Incorrect PIN"}, 401)
        except Exception as exc:
            self._send_json({"ok": False, "error": str(exc)}, 500)

    def _get_state(self):
        if not self._auth_ok():
            self._send_json({"error": "unauthorized"}, 401)
            return
        self._send_json(dict(_shared_state))

    def _post_song_play(self):
        if not self._auth_ok():
            self._send_json({"error": "unauthorized"}, 401)
            return
        item_id = str(self._read_json().get("id", "")).strip()
        if not item_id:
            self._send_json({"ok": False, "error": "id required"}, 400)
            return
        gui = self.gui_ref

        def _play():
            try:
                try:
                    from .visualizer_tab import _get_items_dict, _play_item
                except ImportError:
                    from visualizer_tab import _get_items_dict, _play_item  # type: ignore
                item = _get_items_dict(gui).get(item_id)
                if item:
                    _play_item(gui, item)
            except Exception as exc:
                print(f"[WebRemote] song/play error: {exc}")

        _command_queue.put(_play)
        self._send_json({"ok": True})

    def _post_cue_play(self):
        if not self._auth_ok():
            self._send_json({"error": "unauthorized"}, 401)
            return
        data = self._read_json()
        cue_id = str(data.get("cue_id", "")).strip()
        index = max(0, int(data.get("index", 0)))
        gui = self.gui_ref

        def _play():
            try:
                try:
                    from .cue_manager import ensure_cue_player
                except ImportError:
                    from cue_manager import ensure_cue_player  # type: ignore
                cues = getattr(getattr(gui, "project", None), "_song_cues", []) or []
                cue = next((c for c in cues if c.id == cue_id), None)
                if cue is None and cues:
                    cue = cues[0]
                if cue:
                    gui._active_cue_id = cue.id
                    ensure_cue_player(gui).play(cue, index)
            except Exception as exc:
                print(f"[WebRemote] cue/play error: {exc}")

        _command_queue.put(_play)
        self._send_json({"ok": True})

    def _post_stop(self):
        """Universal stop — works whether playing via CuePlayer or direct song play."""
        if not self._auth_ok():
            self._send_json({"error": "unauthorized"}, 401)
            return
        gui = self.gui_ref

        def _stop():
            # Stop CuePlayer if active
            cp = getattr(gui, "_cue_player", None)
            if cp and cp.is_playing:
                cp.stop()
                return
            # Fallback: stop the visualizer engine directly (Songs tab direct play)
            try:
                try:
                    from .visualizer_tab import _stop_visualizer
                except ImportError:
                    from visualizer_tab import _stop_visualizer  # type: ignore
                _stop_visualizer(gui)
            except Exception as exc:
                print(f"[WebRemote] stop error: {exc}")

        _command_queue.put(_stop)
        self._send_json({"ok": True})

    def _post_cue_next(self):
        if not self._auth_ok():
            self._send_json({"error": "unauthorized"}, 401)
            return
        gui = self.gui_ref

        def _next():
            cp = getattr(gui, "_cue_player", None)
            if cp:
                cp.skip_next()

        _command_queue.put(_next)
        self._send_json({"ok": True})

    def _post_cue_prev(self):
        if not self._auth_ok():
            self._send_json({"error": "unauthorized"}, 401)
            return
        gui = self.gui_ref

        def _prev():
            cp = getattr(gui, "_cue_player", None)
            if cp:
                cp.skip_prev()

        _command_queue.put(_prev)
        self._send_json({"ok": True})

    def _post_shortcut_fire(self):
        if not self._auth_ok():
            self._send_json({"error": "unauthorized"}, 401)
            return
        shortcut_id = str(self._read_json().get("id", "")).strip()
        if not shortcut_id:
            self._send_json({"ok": False, "error": "id required"}, 400)
            return
        gui = self.gui_ref

        def _fire():
            try:
                pages = getattr(getattr(gui, "project", None), "shortcut_pages", []) or []
                shortcut = None
                for pg in pages:
                    for sc in (pg.shortcuts or []):
                        if sc.id == shortcut_id:
                            shortcut = sc
                            break
                    if shortcut:
                        break
                if shortcut and hasattr(gui, "_trigger_shortcut"):
                    gui._trigger_shortcut(shortcut)
            except Exception as exc:
                print(f"[WebRemote] shortcut/fire error: {exc}")

        _command_queue.put(_fire)
        self._send_json({"ok": True})

    def _post_preset_fire(self):
        if not self._auth_ok():
            self._send_json({"error": "unauthorized"}, 401)
            return
        preset_id = str(self._read_json().get("id", "")).strip()
        if not preset_id:
            self._send_json({"ok": False, "error": "id required"}, 400)
            return
        gui = self.gui_ref

        def _fire():
            try:
                presets = getattr(getattr(gui, "project", None), "presets", []) or []
                preset = next((p for p in presets if p.id == preset_id), None)
                if preset and hasattr(gui, "_execute_preset"):
                    gui._execute_preset(preset)
            except Exception as exc:
                print(f"[WebRemote] preset/fire error: {exc}")

        _command_queue.put(_fire)
        self._send_json({"ok": True})

    def _post_volume(self):
        if not self._auth_ok():
            self._send_json({"error": "unauthorized"}, 401)
            return
        value = max(0, min(100, int(self._read_json().get("value", 100))))
        gui = self.gui_ref

        def _set():
            try:
                slider = getattr(gui, "video_volume_slider", None)
                if slider:
                    slider.setValue(value)
            except Exception as exc:
                print(f"[WebRemote] volume error: {exc}")

        _command_queue.put(_set)
        self._send_json({"ok": True})


# ---------------------------------------------------------------------------
#  WebRemoteServer — manages server lifecycle + Qt-thread command dispatch
# ---------------------------------------------------------------------------

class WebRemoteServer(QObject):
    """Runs the HTTP server in a daemon thread and dispatches commands to Qt."""

    status_changed = pyqtSignal(str)  # emitted with human-readable status text

    DEFAULT_PORT = 8765

    def __init__(self, gui, parent=None):
        super().__init__(parent)
        self._gui = gui
        self._server: ThreadingHTTPServer | None = None
        self._thread: threading.Thread | None = None
        self._port: int = self.DEFAULT_PORT
        self._poll_timer: QTimer | None = None
        self._running: bool = False

    # ------------------------------------------------------------------
    #  Public API
    # ------------------------------------------------------------------

    @property
    def is_running(self) -> bool:
        return self._running

    @property
    def port(self) -> int:
        return self._port

    def start(self, port: int = DEFAULT_PORT) -> bool:
        """Start the HTTP server on *port*.  Returns True on success."""
        if self._running:
            return True
        self._port = port
        try:
            _RemoteHandler.gui_ref = self._gui
            self._server = ThreadingHTTPServer(("0.0.0.0", port), _RemoteHandler)
            self._thread = threading.Thread(
                target=self._server.serve_forever,
                name="web-remote-server",
                daemon=True,
            )
            self._thread.start()
        except OSError as exc:
            self.status_changed.emit(f"Web Remote: failed to start — {exc}")
            return False

        # QTimer drains the command queue and refreshes shared state on the
        # Qt main thread so HTTP handlers never touch Qt objects directly.
        self._poll_timer = QTimer(self)
        self._poll_timer.setInterval(100)
        self._poll_timer.timeout.connect(self._tick)
        self._poll_timer.start()

        self._running = True
        ip = _local_ip()
        self.status_changed.emit(
            f"Web Remote ON  →  http://{ip}:{port}  (open in mobile browser)"
        )
        return True

    def stop(self):
        """Stop the HTTP server and clean up."""
        if not self._running:
            return
        if self._poll_timer:
            self._poll_timer.stop()
            self._poll_timer.deleteLater()
            self._poll_timer = None
        if self._server:
            # shutdown() blocks until serve_forever() returns; run in thread
            srv = self._server
            self._server = None
            threading.Thread(target=srv.shutdown, daemon=True).start()
        self._thread = None
        _active_tokens.clear()
        self._running = False
        self.status_changed.emit("Web Remote OFF")

    # ------------------------------------------------------------------
    #  Internal — runs on Qt main thread every 100 ms
    # ------------------------------------------------------------------

    def _tick(self):
        """Drain command queue then refresh shared state snapshot."""
        # 1. Execute queued GUI actions
        while not _command_queue.empty():
            try:
                fn = _command_queue.get_nowait()
                fn()
            except Exception as exc:
                print(f"[WebRemote] command error: {exc}")

        # 2. Refresh state snapshot (safe — running on Qt main thread)
        gui = self._gui
        try:
            cp = getattr(gui, "_cue_player", None)
            engine = getattr(gui, "_viz_engine", None)

            is_playing = False
            active_cue_id = ""
            active_song_index = -1
            active_song_id = ""
            now_playing = "—"

            # ── CuePlayer is authoritative when it's running ──
            if cp and cp.is_playing:
                is_playing = True
                if cp.cue:
                    active_cue_id = cp.cue.id
                    active_song_index = cp.index
                    item_ids = cp.cue.item_ids
                    if 0 <= active_song_index < len(item_ids):
                        active_song_id = item_ids[active_song_index]
                        try:
                            try:
                                from .visualizer_tab import _get_items_dict
                            except ImportError:
                                from visualizer_tab import _get_items_dict  # type: ignore
                            item = _get_items_dict(gui).get(active_song_id)
                            if item:
                                now_playing = item.name
                        except Exception:
                            pass

            # ── Fallback: direct engine play (Songs tab / standalone) ──
            elif engine and getattr(engine, "is_playing", False):
                is_playing = True
                active_item = getattr(engine, "_active_item", None)
                if active_item:
                    active_song_id = getattr(active_item, "id", "")
                    now_playing = getattr(active_item, "name", "Unknown")

            volume = 100
            slider = getattr(gui, "video_volume_slider", None)
            if slider:
                volume = slider.value()

            # Rebuild song/cue/preset lists (cheap dict traversal)
            songs = _build_songs(gui)
            cues = _build_cues(gui)
            preset_pages = _build_preset_pages(gui)
            shortcut_pages = _build_shortcut_pages(gui)

            _shared_state.update({
                "volume": volume,
                "active_cue_id": active_cue_id,
                "active_song_index": active_song_index,
                "active_song_id": active_song_id,
                "is_playing": is_playing,
                "now_playing": now_playing,
                "songs": songs,
                "cues": cues,
                "preset_pages": preset_pages,
                "shortcut_pages": shortcut_pages,
            })
        except Exception as exc:
            print(f"[WebRemote] state refresh error: {exc}")


# ---------------------------------------------------------------------------
#  Helpers
# ---------------------------------------------------------------------------

def _build_songs(gui) -> list[dict]:
    try:
        try:
            from .visualizer_tab import _get_items_dict
        except ImportError:
            from visualizer_tab import _get_items_dict  # type: ignore
        items_dict = _get_items_dict(gui)
        return [
            {"id": it.id, "name": it.name, "color": it.color, "type": it.source_type}
            for it in items_dict.values()
        ]
    except Exception:
        return []


def _build_cues(gui) -> list[dict]:
    try:
        try:
            from .visualizer_tab import _get_items_dict
        except ImportError:
            from visualizer_tab import _get_items_dict  # type: ignore
        items_dict = _get_items_dict(gui)
        raw_cues = getattr(getattr(gui, "project", None), "_song_cues", []) or []
        result = []
        for cue in raw_cues:
            items = []
            for iid in cue.item_ids:
                item = items_dict.get(iid)
                items.append({"id": iid, "name": item.name if item else iid})
            result.append({"id": cue.id, "name": cue.name, "items": items})
        return result
    except Exception:
        return []


def _build_preset_pages(gui) -> list[dict]:
    """Return execute pages with their presets for the web remote."""
    try:
        project = getattr(gui, "project", None)
        if not project:
            return []
        all_presets = {p.id: p for p in (getattr(project, "presets", []) or [])}
        pages = getattr(project, "execute_pages", []) or []
        result = []
        for pg in pages:
            items = []
            for pid in (pg.preset_ids or []):
                p = all_presets.get(pid)
                if p:
                    items.append({
                        "id": p.id,
                        "name": p.name,
                        "color": getattr(p, "color", "#a78bfa") or "#a78bfa",
                        "category": getattr(p, "category", "") or "",
                    })
            if items:  # Only include pages that have presets
                result.append({"id": pg.id, "name": pg.name, "presets": items})
        # Fallback: if no execute pages, show all presets on one flat page
        if not result and all_presets:
            result.append({
                "id": "__all__",
                "name": "All Presets",
                "presets": [
                    {
                        "id": p.id,
                        "name": p.name,
                        "color": getattr(p, "color", "#a78bfa") or "#a78bfa",
                        "category": getattr(p, "category", "") or "",
                    }
                    for p in all_presets.values()
                ],
            })
        return result
    except Exception:
        return []


def _build_shortcut_pages(gui) -> list[dict]:
    """Return shortcut pages for the web remote."""
    try:
        pages = getattr(getattr(gui, "project", None), "shortcut_pages", []) or []
        result = []
        for pg in pages:
            items = []
            for sc in (pg.shortcuts or []):
                items.append({
                    "id": sc.id,
                    "name": sc.name,
                    "color": getattr(sc, "color", "#c97a50") or "#c97a50",
                    "osc_enabled": bool(getattr(sc, "osc_enabled", False)),
                    "midi_enabled": bool(getattr(sc, "midi_enabled", False)),
                })
            if items:
                result.append({"id": pg.id, "name": pg.name, "shortcuts": items})
        return result
    except Exception:
        return []


def _local_ip() -> str:
    """Return the best local LAN IP for display."""
    try:
        with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as s:
            s.connect(("8.8.8.8", 80))
            return s.getsockname()[0]
    except Exception:
        return "127.0.0.1"
