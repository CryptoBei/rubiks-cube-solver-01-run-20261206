// Rubik's Cube solver: Kociemba-style two-phase search with coordinate pruning tables.
// Phase 1 drives twist/flip/slice to the G1 subgroup; phase 2 solves inside G1.
// After a first solution, the search keeps tightening the total bound under a
// deterministic node budget (work-based, never clock-based) to shorten solutions.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
const POW3 = [1, 3, 9, 27, 81, 243, 729, 2187];
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const BINOM = [];
for (let n = 0; n <= 12; n++) {
  BINOM.push([]);
  for (let k = 0; k <= 12; k++) BINOM[n].push(k === 0 || k === n ? 1 : k > n ? 0 : BINOM[n - 1][k - 1] + BINOM[n - 1][k]);
}
const PASS1_BUDGET = 1000000;
const PASS2_BUDGET = 2600000;
const FIRST_GOALS = 400;
const FIRST_TRIES = 12;
const PHASE1_MAX = 18;

// Basic face turns (U R F D L B) as cubie permutations with orientation deltas.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

function identityCubie() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}
function cornerMul(c, m) {
  const cp = new Array(8), co = new Array(8);
  for (let to = 0; to < 8; to++) { const from = m.cp[to]; cp[to] = c.cp[from]; co[to] = (c.co[from] + m.co[to]) % 3; }
  c.cp = cp; c.co = co;
}
function edgeMul(c, m) {
  const ep = new Array(12), eo = new Array(12);
  for (let to = 0; to < 12; to++) { const from = m.ep[to]; ep[to] = c.ep[from]; eo[to] = (c.eo[from] + m.eo[to]) % 2; }
  c.ep = ep; c.eo = eo;
}
function applyMove(c, m) { cornerMul(c, MOVES[m]); edgeMul(c, MOVES[m]); }

// The 18 moves: index = face * 3 + power (0 quarter, 1 half, 2 counter-quarter).
const MOVES = [];
for (let f = 0; f < 6; f++) {
  let cur = identityCubie();
  for (let p = 0; p < 3; p++) {
    cornerMul(cur, BASIC[f]); edgeMul(cur, BASIC[f]);
    MOVES.push({ cp: cur.cp.slice(), co: cur.co.slice(), ep: cur.ep.slice(), eo: cur.eo.slice() });
  }
}
const P2 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16]; // U U2 U' D D2 D' R2 L2 F2 B2
const P2FACE = P2.map((m) => (m / 3) | 0);

// ---- coordinates ----
function getTwist(c) { let t = 0; for (let i = 0; i < 7; i++) t += c.co[i] * POW3[i]; return t; }
function getFlip(c) { let t = 0; for (let i = 0; i < 11; i++) t += c.eo[i] << i; return t; }
function getSlice(c) {
  const p = [];
  for (let i = 0; i < 12; i++) if (c.ep[i] >= 8) p.push(i);
  return BINOM[p[0]][1] + BINOM[p[1]][2] + BINOM[p[2]][3] + BINOM[p[3]][4];
}
const SLICE_GOAL = 494;
function permRank(a) {
  let r = 0;
  for (let i = 0; i < a.length; i++) { let s = 0; for (let j = i + 1; j < a.length; j++) if (a[j] < a[i]) s++; r += s * FACT[a.length - 1 - i]; }
  return r;
}
function permUnrank(r, n) {
  const pool = [];
  for (let i = 0; i < n; i++) pool.push(i);
  const out = [];
  for (let i = n - 1; i >= 0; i--) { const k = (r / FACT[i]) | 0; r -= k * FACT[i]; out.push(pool.splice(k, 1)[0]); }
  return out;
}
function getCornerPerm(c) { return permRank(c.cp); }
function getUDEdgePerm(c) { return permRank(c.ep.slice(0, 8)); }
function getSlicePerm(c) { return permRank(c.ep.slice(8).map((e) => e - 8)); }

function twistCubie(t) {
  const c = identityCubie(); let sum = 0;
  for (let i = 0; i < 7; i++) { c.co[i] = t % 3; sum += c.co[i]; t = (t / 3) | 0; }
  c.co[7] = (3 - (sum % 3)) % 3; return c;
}
function flipCubie(f) {
  const c = identityCubie(); let sum = 0;
  for (let i = 0; i < 11; i++) { c.eo[i] = (f >> i) & 1; sum += c.eo[i]; }
  c.eo[11] = sum % 2; return c;
}
function sliceCubie(s) {
  const p = [0, 0, 0, 0];
  for (let k = 4; k >= 1; k--) { let v = k - 1; while (BINOM[v + 1][k] <= s) v++; p[k - 1] = v; s -= BINOM[v][k]; }
  const c = identityCubie();
  const rest = [];
  for (let i = 0; i < 12; i++) if (!p.includes(i)) rest.push(i);
  p.forEach((pos, i) => { c.ep[pos] = 8 + i; });
  rest.forEach((pos, i) => { c.ep[pos] = i; });
  return c;
}
function cornerPermCubie(v) { const c = identityCubie(); c.cp = permUnrank(v, 8); return c; }
function udEdgeCubie(v) { const c = identityCubie(); const u = permUnrank(v, 8); for (let i = 0; i < 8; i++) c.ep[i] = u[i]; return c; }
function slicePermCubie(v) { const c = identityCubie(); const u = permUnrank(v, 4); for (let i = 0; i < 4; i++) c.ep[8 + i] = 8 + u[i]; return c; }

// ---- move tables ----
function buildMoveTable(size, moves, makeRep, mul, get) {
  const tab = new Int32Array(size * moves.length);
  for (let v = 0; v < size; v++) {
    for (let mi = 0; mi < moves.length; mi++) {
      const c = makeRep(v); mul(c, MOVES[moves[mi]]); tab[v * moves.length + mi] = get(c);
    }
  }
  return tab;
}
const ALL18 = Array.from({ length: 18 }, (_, i) => i);
const twistMove = buildMoveTable(2187, ALL18, twistCubie, cornerMul, getTwist);
const flipMove = buildMoveTable(2048, ALL18, flipCubie, edgeMul, getFlip);
const sliceMove = buildMoveTable(495, ALL18, sliceCubie, edgeMul, getSlice);
const cornerMove = buildMoveTable(40320, P2, cornerPermCubie, cornerMul, getCornerPerm);
const udEdgeMove = buildMoveTable(40320, P2, udEdgeCubie, edgeMul, getUDEdgePerm);
const slicePermMove = buildMoveTable(24, P2, slicePermCubie, edgeMul, getSlicePerm);

// ---- pruning tables (BFS) ----
function bfs(sizeA, sizeB, tabA, tabB, nMoves, startA, startB) {
  const dist = new Int8Array(sizeA * sizeB).fill(-1);
  const q = new Int32Array(sizeA * sizeB);
  let head = 0, tail = 0;
  const start = startA * sizeB + startB;
  dist[start] = 0; q[tail++] = start;
  while (head < tail) {
    const cur = q[head++];
    const a = (cur / sizeB) | 0, b = cur % sizeB, d = dist[cur] + 1;
    for (let mi = 0; mi < nMoves; mi++) {
      const n = tabA[a * nMoves + mi] * sizeB + tabB[b * nMoves + mi];
      if (dist[n] < 0) { dist[n] = d; q[tail++] = n; }
    }
  }
  return dist;
}
const pruneTS = bfs(2187, 495, twistMove, sliceMove, 18, 0, SLICE_GOAL);
const pruneFS = bfs(2048, 495, flipMove, sliceMove, 18, 0, SLICE_GOAL);
const pruneCS = bfs(40320, 24, cornerMove, slicePermMove, 10, 0, 0);
const pruneES = bfs(40320, 24, udEdgeMove, slicePermMove, 10, 0, 0);

// ---- search ----
let nodes = 0;
let nodeBudget = Infinity;

function phase2LB(cp, ep, sp) {
  const a = pruneCS[cp * 24 + sp], b = pruneES[ep * 24 + sp];
  return a > b ? a : b;
}
function phase2Search(cp, ep, sp, depth, limit, prevFace, prevAxis, path, out) {
  if (cp === 0 && ep === 0 && sp === 0) { out.push(...path); return true; }
  if (depth === limit) return false;
  if (phase2LB(cp, ep, sp) > limit - depth) return false;
  if (++nodes > nodeBudget) return false;
  const cand = [];
  for (let mi = 0; mi < 10; mi++) {
    const face = P2FACE[mi], axis = face % 3;
    if (face === prevFace) continue;
    if (axis === prevAxis && face < prevFace) continue;
    const ncp = cornerMove[cp * 10 + mi], nep = udEdgeMove[ep * 10 + mi], nsp = slicePermMove[sp * 10 + mi];
    cand.push([phase2LB(ncp, nep, nsp), mi, ncp, nep, nsp, face, axis]);
  }
  cand.sort((a, b) => (a[0] - b[0]) || (a[1] - b[1]));
  for (const [, mi, ncp, nep, nsp, face, axis] of cand) {
    path.push(P2[mi]);
    if (phase2Search(ncp, nep, nsp, depth + 1, limit, face, axis, path, out)) return true;
    path.pop();
    if (nodes > nodeBudget) return false;
  }
  return false;
}
function solvePhase2(cubie, maxLen) {
  const cp = getCornerPerm(cubie), ep = getUDEdgePerm(cubie), sp = getSlicePerm(cubie);
  const lb = phase2LB(cp, ep, sp);
  if (lb > maxLen) return null;
  for (let limit = lb; limit <= maxLen; limit++) {
    const out = [];
    if (phase2Search(cp, ep, sp, 0, limit, -1, -1, [], out)) return out;
    if (nodes > nodeBudget) return null;
  }
  return null;
}
function phase1Search(t, f, s, depth, limit, prevFace, prevAxis, path, onGoal) {
  if (t === 0 && f === 0 && s === SLICE_GOAL) return onGoal(path);
  if (depth === limit) return false;
  const pa = pruneTS[t * 495 + s], pb = pruneFS[f * 495 + s];
  if ((pa > pb ? pa : pb) > limit - depth) return false;
  if (++nodes > nodeBudget) return false;
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0, axis = face % 3;
    if (face === prevFace) continue;
    if (axis === prevAxis && face < prevFace) continue;
    path.push(m);
    if (phase1Search(twistMove[t * 18 + m], flipMove[f * 18 + m], sliceMove[s * 18 + m], depth + 1, limit, face, axis, path, onGoal)) return true;
    path.pop();
    if (nodes > nodeBudget) return false;
  }
  return false;
}
function simplify(moves) {
  const stack = [];
  for (const m of moves) {
    let face = (m / 3) | 0, pow = (m % 3) + 1;
    while (stack.length && stack[stack.length - 1][0] === face) {
      pow = (pow + stack.pop()[1]) % 4;
      if (pow === 0) break;
    }
    if (pow !== 0) stack.push([face, pow]);
  }
  return stack.map(([face, pow]) => face * 3 + (pow - 1));
}
function cubieAfter(cubie, path) {
  const c = { cp: cubie.cp.slice(), co: cubie.co.slice(), ep: cubie.ep.slice(), eo: cubie.eo.slice() };
  for (const m of path) applyMove(c, m);
  return c;
}
function solveCube(cubie, improveBudget, initialBest) {
  const t0 = getTwist(cubie), f0 = getFlip(cubie), s0 = getSlice(cubie);
  const lb1 = Math.max(pruneTS[t0 * 495 + s0], pruneFS[f0 * 495 + s0]);
  let best = initialBest || null;
  if (!best) {
    // First solution: among minimal-depth phase-1 goals, take the one whose
    // phase-2 lower bound is smallest, then solve phase 2 optimally.
    nodes = 0; nodeBudget = Infinity;
    const goals = [];
    phase1Search(t0, f0, s0, 0, lb1, -1, -1, [], (path) => {
      goals.push(path.slice());
      return goals.length >= FIRST_GOALS;
    });
    goals.sort((a, b) => {
      const ca = cubieAfter(cubie, a), cb = cubieAfter(cubie, b);
      const la = a.length + phase2LB(getCornerPerm(ca), getUDEdgePerm(ca), getSlicePerm(ca));
      const lb = b.length + phase2LB(getCornerPerm(cb), getUDEdgePerm(cb), getSlicePerm(cb));
      return la - lb;
    });
    for (const g of goals.slice(0, FIRST_TRIES)) {
      const p2 = solvePhase2(cubieAfter(cubie, g), 18);
      if (p2) { const cand = simplify([...g, ...p2]); if (!best || cand.length < best.length) best = cand; }
    }
    for (let d1 = lb1; d1 <= PHASE1_MAX && !best; d1++) {
      phase1Search(t0, f0, s0, 0, d1, -1, -1, [], (path) => {
        const p2 = solvePhase2(cubieAfter(cubie, path), 18);
        if (p2) { best = simplify([...path, ...p2]); return true; }
        return false;
      });
    }
  }
  if (!best) return [];
  // Improve: enumerate phase-1 depths in increasing order, tightening the bound.
  nodes = 0; nodeBudget = improveBudget;
  const p2Cache = new Map();
  let bound = best.length - 1;
  while (bound >= lb1 && nodes <= nodeBudget) {
    let improved = false;
    for (let d1 = lb1; d1 <= Math.min(PHASE1_MAX, bound) && nodes <= nodeBudget; d1++) {
      phase1Search(t0, f0, s0, 0, d1, -1, -1, [], (path) => {
        if (path.length !== d1) return false;
        const c = cubieAfter(cubie, path);
        const cp = getCornerPerm(c), ep = getUDEdgePerm(c), sp = getSlicePerm(c);
        const rem = bound - path.length;
        if (phase2LB(cp, ep, sp) > rem) return false;
        const key = (cp * 40320 + ep) * 24 + sp;
        let p2 = null;
        const hit = p2Cache.get(key);
        if (hit && hit.moves && hit.moves.length <= rem) p2 = hit.moves;
        else if (hit && !hit.moves && hit.upTo >= rem) p2 = null;
        else {
          p2 = solvePhase2(c, rem);
          p2Cache.set(key, p2 ? { moves: p2, upTo: rem } : { moves: null, upTo: rem });
        }
        if (p2) {
          const cand = simplify([...path, ...p2]);
          if (cand.length < best.length) { best = cand; bound = cand.length - 1; improved = true; }
        }
        return false;
      });
    }
    if (!improved) break;
  }
  return best;
}

// ---- facelet parsing ----
const OFF = { U: 0, R: 9, F: 18, D: 27, L: 36, B: 45 };
const fl = (face, n) => OFF[face] + n - 1;
const CORNER_FACELET = [
  [fl('U', 9), fl('R', 1), fl('F', 3)], [fl('U', 7), fl('F', 1), fl('L', 3)],
  [fl('U', 1), fl('L', 1), fl('B', 3)], [fl('U', 3), fl('B', 1), fl('R', 3)],
  [fl('D', 3), fl('F', 9), fl('R', 7)], [fl('D', 1), fl('L', 9), fl('F', 7)],
  [fl('D', 7), fl('B', 9), fl('L', 7)], [fl('D', 9), fl('R', 9), fl('B', 7)],
];
const EDGE_FACELET = [
  [fl('U', 6), fl('R', 2)], [fl('U', 8), fl('F', 2)], [fl('U', 4), fl('L', 2)], [fl('U', 2), fl('B', 2)],
  [fl('D', 6), fl('R', 8)], [fl('D', 2), fl('F', 8)], [fl('D', 4), fl('L', 8)], [fl('D', 8), fl('B', 8)],
  [fl('F', 6), fl('R', 4)], [fl('F', 4), fl('L', 6)], [fl('B', 6), fl('L', 4)], [fl('B', 4), fl('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
function parseCube(s) {
  if (!/^[URFDLB]{54}$/.test(s)) return null;
  const c = identityCubie();
  const seenC = new Set(), seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const key = s[CORNER_FACELET[i][ori]] + s[CORNER_FACELET[i][(ori + 1) % 3]] + s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.indexOf(key);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j); c.cp[i] = j; c.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.indexOf(a + b), o = 0;
    if (j < 0) { j = EDGE_COLOR.indexOf(b + a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j); c.ep[i] = j; c.eo[i] = o;
  }
  return c;
}
function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const entries = [];
for (const id of readdirSync(I).sort()) {
  const text = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  entries.push({ id, cube: parseCube(text), moves: [] });
}
// Pass 1: every cube gets a solid solution. Pass 2: extra work goes to the longest.
for (const e of entries) if (e.cube) e.moves = solveCube(e.cube, PASS1_BUDGET, null);
const order = entries.map((e, i) => i).sort((a, b) => entries[b].moves.length - entries[a].moves.length);
for (const i of order) {
  const e = entries[i];
  if (e.cube && e.moves.length) e.moves = solveCube(e.cube, PASS2_BUDGET, e.moves);
}
for (const e of entries) {
  let moves = e.moves;
  if (e.cube) {
    const check = { cp: e.cube.cp.slice(), co: e.cube.co.slice(), ep: e.cube.ep.slice(), eo: e.cube.eo.slice() };
    for (const m of moves) applyMove(check, m);
    if (!isSolved(check)) moves = [];
  }
  mkdirSync(join(O, e.id), { recursive: true });
  writeFileSync(join(O, e.id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}
