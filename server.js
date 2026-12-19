'use strict';
/**
 * MINE-FIRE live match server. No dependencies: it speaks WebSocket itself.
 * Matches are free-for-all, up to 50 players per match, many matches in parallel.
 * The SERVER owns health, kills and the winner. Hits are checked (distance, damage size, fire rate), but the map
 * is not simulated here, so this is "validated" not fully authoritative.
 */
const http = require('http');
const crypto = require('crypto');

const PORT = process.env.PORT || 8080;
const MAX_PLAYERS = 50;
const MAX_HP = 200;
const HALF = 80;          // Clash Squad arena
const HALF_BR = 500;      // Battle Royale land: 1000 m x 1000 m
const SNAP_MS = 125;           // 8 snapshots per second
const NEAR = 90;               // metres: players farther than this are sent at a lower rate
const MAX_ROOMS = 400;

const rooms = new Map();       // code -> room
let nextId = 1;

// ---------------------------------------------------------------- minimal WebSocket

function accept(key) {
  return crypto.createHash('sha1').update(key + '258EAFA5-E914-47DA-95CA-C5AB0DC85B11').digest('base64');
}

function frame(opcode, payload) {
  const len = payload.length;
  let head;
  if (len < 126) head = Buffer.from([0x80 | opcode, len]);
  else if (len < 65536) { head = Buffer.alloc(4); head[0] = 0x80 | opcode; head[1] = 126; head.writeUInt16BE(len, 2); }
  else { head = Buffer.alloc(10); head[0] = 0x80 | opcode; head[1] = 127; head.writeBigUInt64BE(BigInt(len), 2); }
  return Buffer.concat([head, payload]);
}

class Conn {
  constructor(socket) {
    this.socket = socket;
    this.buf = Buffer.alloc(0);
    this.frag = [];
    this.alive = true;
    this.pongAt = Date.now();
    this.onText = null;
    this.onClose = null;
    socket.on('data', d => this.data(d));
    socket.on('close', () => this.close());
    socket.on('error', () => this.close());
  }
  data(d) {
    this.buf = Buffer.concat([this.buf, d]);
    if (this.buf.length > 1 << 20) return this.close();
    for (;;) {
      const b = this.buf;
      if (b.length < 2) return;
      const fin = (b[0] & 0x80) !== 0;
      const op = b[0] & 0x0f;
      const masked = (b[1] & 0x80) !== 0;
      let len = b[1] & 0x7f;
      let off = 2;
      if (len === 126) { if (b.length < 4) return; len = b.readUInt16BE(2); off = 4; }
      else if (len === 127) { if (b.length < 10) return; len = Number(b.readBigUInt64BE(2)); off = 10; }
      if (len > 1 << 18) return this.close();
      const need = off + (masked ? 4 : 0) + len;
      if (b.length < need) return;
      let payload = b.subarray(off + (masked ? 4 : 0), need);
      if (masked) {
        const mask = b.subarray(off, off + 4);
        const out = Buffer.alloc(len);
        for (let i = 0; i < len; i++) out[i] = payload[i] ^ mask[i & 3];
        payload = out;
      }
      this.buf = b.subarray(need);
      if (op === 8) { this.close(); return; }
      if (op === 9) { this.write(frame(10, payload)); continue; }
      if (op === 10) { this.pongAt = Date.now(); continue; }
      if (op === 1 || op === 0) {
        this.frag.push(payload);
        if (fin) {
          const text = Buffer.concat(this.frag).toString('utf8');
          this.frag = [];
          if (this.onText) { try { this.onText(text); } catch (e) { /* ignore a bad message */ } }
        }
      }
    }
  }
  write(buf) { if (this.alive) { try { this.socket.write(buf); } catch (e) { this.close(); } } }
  send(obj) { this.write(frame(1, Buffer.from(JSON.stringify(obj)))); }
  ping() { this.write(frame(9, Buffer.alloc(0))); }
  close() {
    if (!this.alive) return;
    this.alive = false;
    try { this.socket.destroy(); } catch (e) { /* closed */ }
    if (this.onClose) this.onClose();
  }
}

// ---------------------------------------------------------------- game rooms

function randomCode() {
  const c = 'ABCDEFGHJKLMNPQRSTUVWXYZ';
  let s = '';
  for (let i = 0; i < 6; i++) s += c[Math.floor(Math.random() * c.length)];
  return s;
}

function makeRoom(code, quick, mode) {
  const r = { code, quick, mode, max: mode === 'cs' ? 8 : MAX_PLAYERS, phase: 'lobby', players: new Map(), startAt: 0, firstJoinAt: Date.now(), playingSince: 0, overAt: 0 };
  rooms.set(code, r);
  return r;
}

function broadcast(room, obj) {
  const s = frame(1, Buffer.from(JSON.stringify(obj)));
  for (const p of room.players.values()) p.conn.write(s);
}

function playerList(room) {
  return [...room.players.values()].map(p => ({ id: p.id, name: p.name, skin: p.skin, look: p.look, team: p.team }));
}

function alive(room) {
  let n = 0;
  for (const p of room.players.values()) if (p.hp > 0) n++;
  return n;
}

/** Free-for-all: one player left. Clash Squad: only one team still has someone alive. */
function finished(room) {
  if (room.mode === 'cs') {
    const t = new Set();
    for (const p of room.players.values()) if (p.hp > 0) t.add(p.team);
    return t.size <= 1;
  }
  return alive(room) <= 1;
}

function spawnFor(idx, total) {
  const a = (idx / Math.max(1, total)) * Math.PI * 2;
  const x = Math.cos(a) * 55, z = Math.sin(a) * 55;
  return { x, z, yaw: Math.atan2(-x, z) };
}

function startMatch(room) {
  room.phase = 'playing';
  room.playingSince = Date.now();
  room.zoneX = (Math.random() * 2 - 1) * 140;   // storm circle centre (Battle Royale)
  room.zoneZ = (Math.random() * 2 - 1) * 140;
  let i = 0;
  const total = room.players.size;
  const teamIdx = [0, 0], teamN = [0, 0];
  if (room.mode === 'cs') for (const p of room.players.values()) teamN[p.team]++;
  for (const p of room.players.values()) {
    let s;
    if (room.mode === 'cs') {   // each team spawns together on its own side of the map
      const k = teamIdx[p.team]++;
      const a = (p.team === 0 ? 0 : Math.PI) + (k - (teamN[p.team] - 1) / 2) * 0.22;
      const x = Math.cos(a) * 55, z = Math.sin(a) * 55;
      s = { x, z, yaw: Math.atan2(-x, z) };
    } else s = spawnFor(i++, total);
    p.x = s.x; p.z = s.z; p.yaw = s.yaw; p.hp = MAX_HP; p.meds = 3; p.kills = 0; p.alt = 0;
    p.lastPos = Date.now(); p.budget = 600; p.budgetAt = Date.now();
    p.conn.send({ t: 'start', x: s.x, z: s.z, yaw: s.yaw, n: total, team: p.team, mode: room.mode, zx: room.zoneX || 0, zz: room.zoneZ || 0 });
  }
  broadcast(room, { t: 'players', list: playerList(room) });
}

function endMatch(room) {
  if (room.phase === 'over') return;
  room.phase = 'over';
  room.overAt = Date.now();
  let winner = 0, team = -1;
  for (const p of room.players.values()) if (p.hp > 0) { winner = p.id; team = p.team; }
  broadcast(room, { t: 'over', winner, team: room.mode === 'cs' ? team : -1 });
}

function removePlayer(room, p) {
  room.players.delete(p.id);
  if (room.players.size === 0) { rooms.delete(room.code); return; }
  if (room.phase === 'playing') {
    broadcast(room, { t: 'left', id: p.id });
    if (finished(room) && Date.now() - room.playingSince > 4000) endMatch(room);
  } else if (room.phase === 'lobby') {
    broadcast(room, { t: 'players', list: playerList(room) });
  }
}

function handleHit(room, p, m) {
  if (room.phase !== 'playing' || p.hp <= 0) return;
  const v = room.players.get(m.to | 0);
  if (!v || v === p || v.hp <= 0) return;
  if (room.mode === 'cs' && v.team === p.team) return;   // no friendly fire
  if ((p.alt || 0) > 4 || (v.alt || 0) > 4) return;       // nobody can shoot or be shot in the air
  let dmg = +m.dmg;
  if (!(dmg > 0)) return;
  if (dmg > 400) dmg = 400;                         // several shots are added up client-side
  const now = Date.now();
  p.budget = Math.min(600, p.budget + (now - p.budgetAt) * 0.45);   // about 450 damage per second allowed
  p.budgetAt = now;
  const dist = Math.hypot(p.x - v.x, p.z - v.z);
  if (dist > 110) return;                           // too far away for any weapon
  if (dmg > p.budget) dmg = p.budget;
  if (dmg <= 0) return;
  p.budget -= dmg;
  v.hp -= dmg;
  v.conn.send({ t: 'dmg', from: p.id, amount: dmg });
  if (v.hp <= 0) {
    v.hp = 0;
    p.kills++;
    broadcast(room, { t: 'kill', killer: p.id, victim: v.id, kn: p.name, vn: v.name });
    if (finished(room) && now - room.playingSince > 4000) endMatch(room);
  }
}

function onMessage(conn, state, text) {
  let m;
  try { m = JSON.parse(text); } catch (e) { return; }
  if (m.t === 'join' && !state.player) {
    const name = String(m.name || 'Player').replace(/[^\w \-]/g, '').slice(0, 16) || 'Player';
    let room = null;
    const mode = m.mode === 'cs' ? 'cs' : 'br';
    if (m.quick || !m.room) {
      for (const r of rooms.values()) if (r.quick && r.mode === mode && r.phase === 'lobby' && r.players.size < r.max) { room = r; break; }
      if (!room) {
        if (rooms.size >= MAX_ROOMS) return conn.send({ t: 'error', msg: 'Server is full. Try again later.' });
        room = makeRoom('Q' + randomCode().slice(0, 5), true, mode);
      }
    } else {
      const code = String(m.room).toUpperCase().replace(/[^A-Z0-9]/g, '').slice(0, 8);
      room = rooms.get(code);
      if (!room) {
        if (rooms.size >= MAX_ROOMS) return conn.send({ t: 'error', msg: 'Server is full. Try again later.' });
        room = makeRoom(code, false, mode);
      }
    }
    if (room.phase !== 'lobby') return conn.send({ t: 'error', msg: 'That match already started. Wait for the next one.' });
    if (room.players.size >= room.max) return conn.send({ t: 'error', msg: 'Match is full (' + room.max + ' players).' });
    const p = { id: nextId++, conn, name, skin: (m.skin | 0) & 3, look: Math.max(0, m.look | 0) % 10000, x: 0, z: 0, yaw: 0, hp: MAX_HP, kills: 0, meds: 3, lastPos: 0, budget: 600, budgetAt: Date.now() };
    if (room.mode === 'cs') {   // balance the two teams
      let a = 0, b = 0;
      for (const q of room.players.values()) { if (q.team === 0) a++; else b++; }
      p.team = a <= b ? 0 : 1;
    } else p.team = -1;
    room.players.set(p.id, p);
    state.player = p; state.room = room;
    conn.send({ t: 'welcome', id: p.id, room: room.code, team: p.team, mode: room.mode, max: room.max });
    const n = room.players.size;
    if (n >= 2) {
      const wait = room.quick ? 20000 : 8000;
      if (room.quick) { if (!room.startAt) room.startAt = Date.now() + wait; }
      else room.startAt = Math.min(Date.now() + wait, room.firstJoinAt + 40000);
    }
    if (n >= room.max) room.startAt = Date.now() + 500;
    broadcast(room, { t: 'players', list: playerList(room) });
    return;
  }
  const p = state.player, room = state.room;
  if (!p || !room) return;
  if (m.t === 'pos' && room.phase === 'playing' && p.hp > 0) {
    const now = Date.now();
    const dt = Math.max(0.05, (now - p.lastPos) / 1000);
    let x = +m.x, z = +m.z;
    if (!isFinite(x) || !isFinite(z)) return;
    const H = room.mode === 'br' ? HALF_BR : HALF;
    x = Math.max(-H - 2, Math.min(H + 2, x));
    z = Math.max(-H - 2, Math.min(H + 2, z));
    const alt = Math.max(0, Math.min(400, +m.a || 0));
    const air = alt > 4 || (p.alt || 0) > 4;   // plane, free fall and parachute are much faster than running
    const d = Math.hypot(x - p.x, z - p.z), maxD = 14 * dt + 2;   // nobody runs faster than about 14 m/s
    if (!air && d > maxD) { x = p.x + (x - p.x) / d * maxD; z = p.z + (z - p.z) / d * maxD; }
    p.x = x; p.z = z; p.alt = alt; p.yaw = +m.yaw || 0; p.lastPos = now;
  } else if (m.t === 'hit') {
    handleHit(room, p, m);
  } else if (m.t === 'heal' && room.phase === 'playing' && p.hp > 0 && p.meds > 0) {
    p.meds--;
    p.hp = Math.min(MAX_HP, p.hp + 80);
  } else if (m.t === 'emote' && room.phase === 'playing' && p.hp > 0) {
    const e = m.e | 0;   // emotes are only a look (15 of them: wave, dance, victory ... lie down)
    if (e >= 0 && e <= 14 && Date.now() - (p.lastEmote || 0) > 1500) {
      p.lastEmote = Date.now();
      broadcast(room, { t: 'emote', id: p.id, e });
    }
  } else if (m.t === 'leave') {
    conn.close();
  }
}

/** Battle Royale storm: same circle formula as the game client. Standing outside it costs health every second. */
function stormTick(room, now) {
  if (room.mode !== 'br') return;
  const t = (now - room.playingSince) / 1000;
  const k = Math.min(1, Math.max(0, (t - 45) / 210));   // same numbers as STORM_DELAY / STORM_TIME in GameWorld.kt
  const R0 = HALF_BR * 1.5;
  const r = R0 + (30 - R0) * k;
  const dmg = 4 + 8 * k;
  for (const v of room.players.values()) {
    if (v.hp <= 0 || (v.alt || 0) > 4) continue;
    if (Math.hypot(v.x - room.zoneX, v.z - room.zoneZ) <= r) continue;
    v.hp -= dmg;
    if (v.hp <= 0) { v.hp = 0; broadcast(room, { t: 'kill', killer: 0, victim: v.id, kn: 'The storm', vn: v.name }); }
  }
}

// ---------------------------------------------------------------- loops

setInterval(() => {
  const now = Date.now();
  for (const room of rooms.values()) {
    if (room.phase === 'lobby') {
      const n = room.players.size;
      if (n >= 2 && room.startAt && now >= room.startAt) { startMatch(room); continue; }
      const left = n >= 2 && room.startAt ? Math.max(0, Math.ceil((room.startAt - now) / 1000)) : -1;
      broadcast(room, { t: 'lobby', n, left, max: room.max });
    } else if (room.phase === 'playing') {
      stormTick(room, now);
      if (finished(room) && now - room.playingSince > 4000) endMatch(room);   // also ends a match whose last kill came in the first seconds
    } else if (room.phase === 'over' && now - room.overAt > 8000) {
      for (const p of room.players.values()) p.conn.close();
      rooms.delete(room.code);
    }
  }
}, 1000);

setInterval(() => {
  for (const room of rooms.values()) {
    if (room.phase !== 'playing') continue;
    const list = [...room.players.values()];
    for (const me of list) {
      const out = [];
      for (const o of list) {
        if (o === me) continue;
        if (list.length > 12 && Math.hypot(o.x - me.x, o.z - me.z) > NEAR && (room.tick | 0) % 4 !== 0) continue;   // far players: 2 updates a second
        out.push([o.id, Math.round(o.x * 10), Math.round(o.z * 10), Math.round(o.yaw * 100), Math.round(o.hp), Math.round(o.alt || 0)]);
      }
      me.conn.send({ t: 'snap', hp: Math.round(me.hp), k: me.kills, a: alive(room), p: out });
    }
    room.tick = (room.tick | 0) + 1;
  }
}, SNAP_MS);

setInterval(() => {   // drop connections that stopped answering
  const now = Date.now();
  for (const room of rooms.values()) for (const p of room.players.values()) {
    if (now - p.conn.pongAt > 60000) p.conn.close(); else p.conn.ping();
  }
}, 25000);

// ---------------------------------------------------------------- http + upgrade

const server = http.createServer((req, res) => {
  let players = 0;
  for (const r of rooms.values()) players += r.players.size;
  res.writeHead(200, { 'Content-Type': 'text/plain' });
  res.end('MINE-FIRE server OK\nrooms: ' + rooms.size + '\nplayers: ' + players + '\n');
});

server.on('upgrade', (req, socket) => {
  const key = req.headers['sec-websocket-key'];
  if (!key || (req.headers.upgrade || '').toLowerCase() !== 'websocket') { socket.destroy(); return; }
  socket.write('HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: ' + accept(key) + '\r\n\r\n');
  socket.setNoDelay(true);
  const conn = new Conn(socket);
  const state = { player: null, room: null };
  conn.onText = t => onMessage(conn, state, t);
  conn.onClose = () => { if (state.player && state.room) removePlayer(state.room, state.player); };
});

server.listen(PORT, () => console.log('MINE-FIRE server listening on ' + PORT));
