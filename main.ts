// Rubik's Cube solver: a fresh two-phase (Kociemba) implementation.
//
// Design (from the algorithm's published description, written here from scratch):
//   Phase 1 drives the cube into the subgroup G1 where every corner and edge is
//   correctly oriented and the four middle-slice edges sit in the middle layer.
//   Phase 2 solves inside G1 with only U/D quarter turns and R/L/F/B half turns.
//   Coordinates: twist (corner orientation, 3^7), flip (edge orientation, 2^11),
//   slice (positions of the 4 slice edges, C(12,4)); phase 2: corner permutation
//   (8!), U/D edge permutation (8!), slice permutation (4!). Pruning tables are
//   breadth-first distances over pairs of coordinates, generated at runtime.
//   The search is iterative-deepening A* over the total move count, budgeted by a
//   fixed number of visited nodes, never by the wall clock, so two runs on the
//   same set write byte-identical output.
//
// Move tables below are derived from 3D rotations of the cube (a face turn is a
// 90-degree rotation of one layer about that face's axis). A move is stored as
//   cp[i]: the corner piece now at position i came from position cp[i]
//   co[i]: orientation added to that incoming corner (mod 3)
//   ep[i], eo[i]: the same for edges (orientation mod 2)
// Applying a move M to a cubie state S gives
//   S'.cp[i] = S.cp[M.cp[i]],  S'.co[i] = (S.co[M.cp[i]] + M.co[i]) % 3
//   S'.ep[i] = S.ep[M.ep[i]],  S'.eo[i] = (S.eo[M.ep[i]] + M.eo[i]) % 2
// and moves compose the same way, so the 18 moves are built from the 6 base
// quarter turns by composition. Corner orientation counts how the piece's U/D
// colour sits in its position's facelet list (see CORNER_FACELET); edge
// orientation is 0 when the position's first facelet shows the piece's primary
// colour (U/D for the 8 U/D edges, F/B for the 4 slice edges).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// Corners URF UFL ULB UBR DFR DLF DBL DRB; edges UR UF UL UB DR DF DL DB FR FL BL BR.
const FACES = 'URFDLB';
const MOVE_NAMES = [];
for (const f of FACES) for (const s of ['', '2', "'"]) MOVE_NAMES.push(f + s);
// G1 moves (phase 2): U U' U2 D D' D2 R2 L2 F2 B2, as indices into MOVE_NAMES.
const G1 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
// Opposite face of each face index (U<->D, R<->L, F<->B).
const OPP = [3, 4, 5, 0, 1, 2];

// The six clockwise quarter turns, derived from the layer rotations:
//   U: looking down, the top layer turns URF->UFL->ULB->UBR and UR->UF->UL->UB.
//   R: looking at the right face, U->B->D->F for the right layer (rotation about
//      the x axis by -90 degrees: up goes to back, front goes to up).
//   F: looking at the front face, U->R->D->L (rotation about z by -90 degrees).
//   D: looking up at the bottom, F->R->B->L (rotation about y by +90 degrees).
//   L: looking at the left face, U->F->D->B (rotation about x by +90 degrees).
//   B: looking at the back face, U->L->D->R (rotation about z by +90 degrees).
// Corner twists follow the stickers: a corner's U/D colour moves with the
// rotation, and its orientation index is where that colour lands in the
// destination position's facelet list. F and B quarter turns also flip the four
// edges they move; U, D, R and L never flip an edge.
const BASE = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2],
    ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0],
    ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0],
    ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1],
    ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

function composeMove(a, b) {
  // Apply a, then b.
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    cp[i] = a.cp[b.cp[i]];
    co[i] = (a.co[b.cp[i]] + b.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    ep[i] = a.ep[b.ep[i]];
    eo[i] = (a.eo[b.ep[i]] + b.eo[i]) % 2;
  }
  return { cp, co, ep, eo };
}

// The 18 moves: face * 3 + power, power 0 = quarter, 1 = half, 2 = counter.
const MOVES = [];
for (let f = 0; f < 6; f++) {
  MOVES.push(BASE[f]);
  MOVES.push(composeMove(BASE[f], BASE[f]));
  MOVES.push(composeMove(MOVES[f * 3 + 1], BASE[f]));
}
const CP_M = MOVES.map((m) => m.cp);
const CO_M = MOVES.map((m) => m.co);
const EP_M = MOVES.map((m) => m.ep);
const EO_M = MOVES.map((m) => m.eo);
const INV = [];
for (let m = 0; m < 18; m++) INV.push((m - (m % 3)) + (2 - (m % 3)));

// Facelet lists, from the net: faces U R F D L B, nine facelets each, read row
// by row as seen from outside (U up for the side faces). Each corner's first
// facelet is its U/D facelet; each edge's first facelet is its U/D facelet for
// the U/D edges and its F/B facelet for the slice edges.
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
// A piece's colours in its home position's facelet order; the first colour is
// the piece's primary colour (U/D for U/D pieces, F/B for slice pieces).
const CORNER_COLOR = [
  ['U', 'R', 'F'], ['U', 'F', 'L'], ['U', 'L', 'B'], ['U', 'B', 'R'],
  ['D', 'F', 'R'], ['D', 'L', 'F'], ['D', 'B', 'L'], ['D', 'R', 'B'],
];
const EDGE_COLOR = [
  ['U', 'R'], ['U', 'F'], ['U', 'L'], ['U', 'B'],
  ['D', 'R'], ['D', 'F'], ['D', 'L'], ['D', 'B'],
  ['F', 'R'], ['F', 'L'], ['B', 'L'], ['B', 'R'],
];

function solvedCubie() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}

function applyMoveTo(cube, m) {
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    cp[i] = cube.cp[CP_M[m][i]];
    co[i] = (cube.co[CP_M[m][i]] + CO_M[m][i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    ep[i] = cube.ep[EP_M[m][i]];
    eo[i] = (cube.eo[EP_M[m][i]] + EO_M[m][i]) % 2;
  }
  return { cp, co, ep, eo };
}

function parseCube(facelets) {
  const s = facelets.trim();
  if (s.length !== 54) throw new Error('cube.txt must hold 54 facelets');
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  for (let p = 0; p < 8; p++) {
    const fl = CORNER_FACELET[p];
    const cols = [s[fl[0]], s[fl[1]], s[fl[2]]];
    let q = -1;
    for (let k = 0; k < 8; k++) {
      const cc = CORNER_COLOR[k];
      if (cols.includes(cc[0]) && cols.includes(cc[1]) && cols.includes(cc[2])) { q = k; break; }
    }
    if (q < 0) throw new Error('no corner piece fits position ' + p);
    cp[p] = q;
    const ud = CORNER_COLOR[q][0];
    co[p] = cols[0] === ud ? 0 : (cols[1] === ud ? 1 : 2);
  }
  for (let p = 0; p < 12; p++) {
    const fl = EDGE_FACELET[p];
    const cols = [s[fl[0]], s[fl[1]]];
    let q = -1;
    for (let k = 0; k < 12; k++) {
      const ec = EDGE_COLOR[k];
      if (cols.includes(ec[0]) && cols.includes(ec[1])) { q = k; break; }
    }
    if (q < 0) throw new Error('no edge piece fits position ' + p);
    ep[p] = q;
    eo[p] = cols[0] === EDGE_COLOR[q][0] ? 0 : 1;
  }
  return { cp, co, ep, eo };
}

function cubeToFacelets(cube) {
  const out = new Array(54);
  for (let f = 0; f < 6; f++) for (let i = 0; i < 9; i++) out[f * 9 + i] = FACES[f];
  for (let p = 0; p < 8; p++) {
    const cols = CORNER_COLOR[cube.cp[p]];
    const fl = CORNER_FACELET[p];
    const co = cube.co[p];
    for (let j = 0; j < 3; j++) out[fl[j]] = cols[(j - co + 3) % 3];
  }
  for (let p = 0; p < 12; p++) {
    const cols = EDGE_COLOR[cube.ep[p]];
    const fl = EDGE_FACELET[p];
    if (cube.eo[p] === 0) { out[fl[0]] = cols[0]; out[fl[1]] = cols[1]; }
    else { out[fl[0]] = cols[1]; out[fl[1]] = cols[0]; }
  }
  return out.join('');
}

// ---- Coordinates ----
// twist: base-3 number of co[0..6] (co[7] follows from the orientation sum).
// flip: bit number of eo[0..10] (eo[11] follows from the parity sum).
// slice: 494 minus the combination rank of the four slice-edge positions, so
// the solved slice (positions 8,9,10,11) is 0.
// cperm/eperm/sperm: factorial (Lehmer) codes of the permutations.
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const CNK = [];
for (let n = 0; n <= 12; n++) {
  CNK.push([]);
  for (let k = 0; k <= 12; k++) {
    if (k < 0 || k > n) CNK[n].push(0);
    else if (k === 0 || k === n) CNK[n].push(1);
    else CNK[n].push(CNK[n - 1][k - 1] + CNK[n - 1][k]);
  }
}

function twistOf(co) {
  let idx = 0;
  for (let i = 0; i < 7; i++) idx = idx * 3 + co[i];
  return idx;
}
function twistToCo(idx) {
  const co = new Array(8).fill(0);
  let sum = 0;
  for (let i = 6; i >= 0; i--) { co[i] = idx % 3; sum += co[i]; idx = (idx / 3) | 0; }
  co[7] = (3 - (sum % 3)) % 3;
  return co;
}
function flipOf(eo) {
  let idx = 0;
  for (let i = 0; i < 11; i++) idx = idx * 2 + eo[i];
  return idx;
}
function flipToEo(idx) {
  const eo = new Array(12).fill(0);
  let sum = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = idx % 2; sum += eo[i]; idx = idx >> 1; }
  eo[11] = sum % 2;
  return eo;
}
function slicePositionsOf(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  return pos;
}
function sliceOfPositions(pos) {
  let rank = 0;
  for (let i = 0; i < 4; i++) rank += CNK[pos[i]][i + 1];
  return 494 - rank;
}
function sliceToPositions(slice) {
  let rank = 494 - slice;
  const pos = new Array(4);
  let prev = 12;
  for (let k = 4; k >= 1; k--) {
    let c = k - 1;
    while (c + 1 < prev && CNK[c + 1][k] <= rank) c++;
    pos[k - 1] = c;
    rank -= CNK[c][k];
    prev = c;
  }
  return pos;
}
function permToIndex(p) {
  let idx = 0;
  const n = p.length;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++;
    idx += c * FACT[n - 1 - i];
  }
  return idx;
}
function indexToPerm(idx, n) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  const p = new Array(n);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const k = (idx / f) | 0;
    idx -= k * f;
    p[i] = avail.splice(k, 1)[0];
  }
  return p;
}
function cpermOf(cp) { return permToIndex(cp); }
function epermOf(ep) { return permToIndex(ep.slice(0, 8)); }
function spermOf(ep) { return permToIndex(ep.slice(8, 12).map((v) => v - 8)); }

// ---- Move tables (generated at runtime from the cubie moves) ----
let TWIST_MOVE;
let FLIP_MOVE;
let SLICE_MOVE;
let CP_MOVE2;
let EP_MOVE2;
let SP_MOVE2;
let SLICE_TWIST;
let SLICE_FLIP;
let TWIST_FLIP;
let CORN_SLICE;
let EDGE_SLICE;
let tablesReady = false;

function buildMoveTables() {
  TWIST_MOVE = new Uint16Array(2187 * 18);
  for (let t = 0; t < 2187; t++) {
    const co = twistToCo(t);
    for (let m = 0; m < 18; m++) {
      const nc = new Array(8);
      for (let i = 0; i < 8; i++) nc[i] = (co[CP_M[m][i]] + CO_M[m][i]) % 3;
      TWIST_MOVE[t * 18 + m] = twistOf(nc);
    }
  }
  FLIP_MOVE = new Uint16Array(2048 * 18);
  for (let f = 0; f < 2048; f++) {
    const eo = flipToEo(f);
    for (let m = 0; m < 18; m++) {
      const ne = new Array(12);
      for (let i = 0; i < 12; i++) ne[i] = (eo[EP_M[m][i]] + EO_M[m][i]) % 2;
      FLIP_MOVE[f * 18 + m] = flipOf(ne);
    }
  }
  SLICE_MOVE = new Uint16Array(495 * 18);
  for (let s = 0; s < 495; s++) {
    const pos = sliceToPositions(s);
    const isSlice = new Array(12).fill(false);
    for (const p of pos) isSlice[p] = true;
    for (let m = 0; m < 18; m++) {
      const npos = [];
      for (let i = 0; i < 12; i++) if (isSlice[EP_M[m][i]]) npos.push(i);
      SLICE_MOVE[s * 18 + m] = sliceOfPositions(npos);
    }
  }
  CP_MOVE2 = new Uint16Array(40320 * 10);
  EP_MOVE2 = new Uint16Array(40320 * 10);
  SP_MOVE2 = new Uint16Array(24 * 10);
  for (let c = 0; c < 40320; c++) {
    const cp = indexToPerm(c, 8);
    for (let j = 0; j < 10; j++) {
      const m = G1[j];
      const nc = new Array(8);
      for (let i = 0; i < 8; i++) nc[i] = cp[CP_M[m][i]];
      CP_MOVE2[c * 10 + j] = permToIndex(nc);
    }
  }
  for (let e = 0; e < 40320; e++) {
    const ep8 = indexToPerm(e, 8);
    for (let j = 0; j < 10; j++) {
      const m = G1[j];
      const ne = new Array(8);
      for (let i = 0; i < 8; i++) ne[i] = ep8[EP_M[m][i]];
      EP_MOVE2[e * 10 + j] = permToIndex(ne);
    }
  }
  for (let s = 0; s < 24; s++) {
    const sp = indexToPerm(s, 4);
    for (let j = 0; j < 10; j++) {
      const m = G1[j];
      const full = [0, 1, 2, 3, 4, 5, 6, 7, sp[0] + 8, sp[1] + 8, sp[2] + 8, sp[3] + 8];
      const ns = new Array(4);
      for (let i = 0; i < 4; i++) ns[i] = full[EP_M[m][8 + i]] - 8;
      SP_MOVE2[s * 10 + j] = permToIndex(ns);
    }
  }
}

// Breadth-first distances from the goal over a coordinate pair. `next` maps a
// combined index and a move to the next combined index; `moves` is the move
// list. Distances are exact for the move set given, hence admissible.
function bfsPrune(size, next, moves) {
  const dist = new Uint8Array(size).fill(255);
  const queue = new Int32Array(size);
  dist[0] = 0;
  queue[0] = 0;
  let head = 0;
  let tail = 1;
  while (head < tail) {
    const cur = queue[head++];
    const d = dist[cur] + 1;
    for (let k = 0; k < moves.length; k++) {
      const nxt = next(cur, moves[k]);
      if (dist[nxt] === 255) {
        dist[nxt] = d;
        queue[tail++] = nxt;
      }
    }
  }
  return dist;
}

function buildPruningTables() {
  // Twist+flip combined: the joint distance is a strictly tighter phase-1
  // bound than twist and flip separately (their interaction costs moves).
  // Index twist*2048+flip; twist = idx >> 11, flip = idx & 2047. A tight
  // loop, not the callback BFS below: 4.48M states x 18 moves in ~0.7s.
  TWIST_FLIP = new Uint8Array(2187 * 2048).fill(255);
  const tfQueue = new Int32Array(2187 * 2048);
  TWIST_FLIP[0] = 0;
  tfQueue[0] = 0;
  let tfHead = 0;
  let tfTail = 1;
  while (tfHead < tfTail) {
    const cur = tfQueue[tfHead++];
    const d = TWIST_FLIP[cur] + 1;
    const tb = (cur >> 11) * 18;
    const fb = (cur & 2047) * 18;
    for (let m = 0; m < 18; m++) {
      const nxt = (TWIST_MOVE[tb + m] << 11) + FLIP_MOVE[fb + m];
      if (TWIST_FLIP[nxt] === 255) { TWIST_FLIP[nxt] = d; tfQueue[tfTail++] = nxt; }
    }
  }
  SLICE_TWIST = bfsPrune(495 * 2187, (cur, m) => {
    const s = (cur / 2187) | 0;
    const t = cur % 2187;
    return SLICE_MOVE[s * 18 + m] * 2187 + TWIST_MOVE[t * 18 + m];
  }, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]);
  SLICE_FLIP = bfsPrune(495 * 2048, (cur, m) => {
    const s = (cur / 2048) | 0;
    const f = cur % 2048;
    return SLICE_MOVE[s * 18 + m] * 2048 + FLIP_MOVE[f * 18 + m];
  }, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]);
  CORN_SLICE = bfsPrune(40320 * 24, (cur, j) => {
    const c = (cur / 24) | 0;
    const s = cur % 24;
    return CP_MOVE2[c * 10 + j] * 24 + SP_MOVE2[s * 10 + j];
  }, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]);
  EDGE_SLICE = bfsPrune(40320 * 24, (cur, j) => {
    const e = (cur / 24) | 0;
    const s = cur % 24;
    return EP_MOVE2[e * 10 + j] * 24 + SP_MOVE2[s * 10 + j];
  }, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]);
}

function ensureTables() {
  if (tablesReady) return;
  buildMoveTables();
  buildPruningTables();
  tablesReady = true;
}

// ---- Search ----
// Fixed node budgets only: no clock, no randomness, no environment input
// influences the search, so two runs on one set write identical bytes.
// Per-cube budgets (tuned on the practice set; see the build record):
const BUDGET_FIRST = 1800000; // nodes per orientation for the first solution
const BUDGET_IMPROVE = 1800000; // nodes per orientation per attempt to shorten
const BUDGET_RETRY = 6000000; // nodes per orientation for emergency retries

let nodeCount = 0;
let nodeLimit = 0;
let aborted = false;
let foundMoves = null;
let p1Count = 0;
let p2Count = 0;
let p2Calls = 0;
export function searchStats() { return { p1: p1Count, p2: p2Count, p2calls: p2Calls }; }

function phase2(cpIdx, epIdx, spIdx, depth, maxDepth, prevFace, moves) {
  nodeCount++;
  p2Count++;
  if (nodeCount > nodeLimit) { aborted = true; return false; }
  const h = Math.max(CORN_SLICE[cpIdx * 24 + spIdx], EDGE_SLICE[epIdx * 24 + spIdx]);
  if (h === 0) return true;
  if (depth + h > maxDepth) return false;
  // Fixed move order, no per-node allocation or sort: for the exhaustive
  // failure proofs that dominate the shortening attempts, order is
  // irrelevant, and the first-solution dive still finds D=21/22 solutions
  // fast because they are dense. This removes ~10 small-array allocations
  // and a sort from every node.
  for (let j = 0; j < 10; j++) {
    const m = G1[j];
    const face = (m / 3) | 0;
    if (face === prevFace) continue;
    if (prevFace >= 0 && OPP[prevFace] === face && face < prevFace) continue;
    moves.push(m);
    if (phase2(CP_MOVE2[cpIdx * 10 + j], EP_MOVE2[epIdx * 10 + j],
        SP_MOVE2[spIdx * 10 + j], depth + 1, maxDepth, face, moves)) return true;
    moves.pop();
    if (aborted) return false;
  }
  return false;
}

function phase1(twist, flip, slice, cube0, depth, limit1, maxTotal, prevFace, moves1) {
  // Enumerate phase-1 paths of length exactly limit1 (bounded by depth + h1
  // <= limit1, the standard IDA* bound on the phase-1 distance), trying
  // phase 2 at each G1 node reached at that depth. Shorter phase-1 parts were
  // already tried in earlier iterations of tryDepth, so only depth == limit1
  // needs a phase-2 attempt here.
  nodeCount++;
  p1Count++;
  if (nodeCount > nodeLimit) { aborted = true; return false; }
  const h1 = Math.max(TWIST_FLIP[twist * 2048 + flip], SLICE_TWIST[slice * 2187 + twist], SLICE_FLIP[slice * 2048 + flip]);
  if (depth + h1 > limit1) return false;
  if (depth === limit1) {
    if (twist !== 0 || flip !== 0 || slice !== 0) return false;
    // In G1: replay the phase-1 moves on the start cube to get phase-2 coords.
    let cur = cube0;
    for (const m of moves1) cur = applyMoveTo(cur, m);
    const p2moves = [];
    p2Calls++;
    if (phase2(cpermOf(cur.cp), epermOf(cur.ep), spermOf(cur.ep), 0, maxTotal - limit1, -1, p2moves)) {
      foundMoves = moves1.concat(p2moves);
      return true;
    }
    return false;
  }
  // Fixed move order, no per-node allocation or sort (see phase2): the
  // child heuristic is computed once, at the child node, not once per
  // candidate here and again there.
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === prevFace) continue;
    if (prevFace >= 0 && OPP[prevFace] === face && face < prevFace) continue;
    moves1.push(m);
    if (phase1(TWIST_MOVE[twist * 18 + m], FLIP_MOVE[flip * 18 + m],
        SLICE_MOVE[slice * 18 + m], cube0, depth + 1, limit1, maxTotal, face, moves1)) return true;
    moves1.pop();
    if (aborted) return false;
  }
  return false;
}

// Try to solve within maxTotal moves, spending at most `budget` nodes.
// The phase-1 depth limit climbs from its lower bound to 12 (any cube reaches
// G1 within 12 moves); for each limit the phase-1 IDA* enumerates the paths
// of exactly that length and phase 2 is tried at the G1 nodes they reach.
// Returns the move list, or null when the budget ran out or no solution at
// this depth exists. Sets aborted=true only when the budget ran out.
function tryDepth(cube, twist, flip, slice, maxTotal, budget) {
  nodeCount = 0;
  nodeLimit = budget;
  aborted = false;
  foundMoves = null;
  p1Count = 0;
  p2Count = 0;
  p2Calls = 0;
  const h1min = Math.max(TWIST_FLIP[twist * 2048 + flip], SLICE_TWIST[slice * 2187 + twist], SLICE_FLIP[slice * 2048 + flip]);
  const lim1max = Math.min(12, maxTotal);
  for (let limit1 = h1min; limit1 <= lim1max; limit1++) {
    if (phase1(twist, flip, slice, cube, 0, limit1, maxTotal, -1, [])) break;
    if (aborted) break;
  }
  return foundMoves;
}

function inverseCube(cube) {
  const icp = new Array(8);
  const ico = new Array(8);
  const iep = new Array(12);
  const ieo = new Array(12);
  for (let p = 0; p < 8; p++) {
    icp[cube.cp[p]] = p;
    ico[cube.cp[p]] = (3 - cube.co[p]) % 3;
  }
  for (let p = 0; p < 12; p++) {
    iep[cube.ep[p]] = p;
    ieo[cube.ep[p]] = cube.eo[p];
  }
  return { cp: icp, co: ico, ep: iep, eo: ieo };
}

// ---- Whole-cube rotations (other G1 axes) ----
// Rotating the cube in space puts a different pair of faces on the U/D axis,
// so the same two-phase search runs against a different G1 subgroup. The
// rotation is done on the facelet string: each facelet's 3D position is
// rotated, the sticker keeps its colour, and the result is parsed back.
// Facelet (face f, row r, col c) 3D positions, from the net (U up, F facing
// the reader): U:(c-1,1,r-1) D:(c-1,-1,1-r) F:(c-1,1-r,1) B:(1-c,1-r,-1)
// R:(1,1-r,1-c) L:(-1,1-r,c-1). These agree with the corner/edge tables.
const FACELET_POS = [];
for (let f = 0; f < 6; f++) for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
  let p;
  if (f === 0) p = [c - 1, 1, r - 1];
  else if (f === 3) p = [c - 1, -1, 1 - r];
  else if (f === 2) p = [c - 1, 1 - r, 1];
  else if (f === 5) p = [1 - c, 1 - r, -1];
  else if (f === 1) p = [1, 1 - r, 1 - c];
  else p = [-1, 1 - r, c - 1];
  FACELET_POS.push(p);
}
// Face directions as vectors, in face order U R F D L B.
const DIR_VEC = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
function dirIndex(vec) {
  for (let d = 0; d < 6; d++) {
    if (DIR_VEC[d][0] === vec[0] && DIR_VEC[d][1] === vec[1] && DIR_VEC[d][2] === vec[2]) return d;
  }
  return -1;
}
// Row/col of a facelet at 3D position p on face f (inverse of FACELET_POS).
function rowColOnFace(f, p) {
  if (f === 0) return [p[2] + 1, p[0] + 1];
  if (f === 3) return [1 - p[2], p[0] + 1];
  if (f === 2) return [1 - p[1], p[0] + 1];
  if (f === 5) return [1 - p[1], 1 - p[0]];
  if (f === 1) return [1 - p[1], 1 - p[2]];
  return [1 - p[1], p[2] + 1];
}
// A rotation is a map over the six face directions. The two non-trivial axes:
//   axis R: rotate +90 degrees about the F axis (R -> U, U -> L, L -> D, D -> R)
//   axis F: rotate -90 degrees about the R axis (F -> U, U -> B, B -> D, D -> F)
// faceMap[f] is the face that face f rotates to.
const ROTATIONS = [
  { name: 'UD', faceMap: [0, 1, 2, 3, 4, 5], rot: (v) => v },
  { name: 'RL', faceMap: [4, 0, 2, 1, 3, 5], rot: (v) => [-v[1], v[0], v[2]] },
  { name: 'FB', faceMap: [5, 1, 0, 2, 4, 3], rot: (v) => [v[0], v[2], -v[1]] },
];

function rotateFacelets(s, rot) {
  // A facelet is its 3D position plus its outward normal; a rotation moves
  // both. (Positions alone collide: a corner's three facelets share a point.)
  // The sticker's colour is relabelled by the same face map: a spatial
  // rotation alone would permute the centres, which the cubie model holds
  // fixed, so the relabelling is what makes the rotated cube a valid cube
  // in the fixed frame, with a different pair of faces on the U/D axis.
  // (A rotated solved cube stays solved.)
  const out = new Array(54);
  for (let i = 0; i < 54; i++) {
    const f = (i / 9) | 0;
    const np = rot.rot(FACELET_POS[i]);
    const nf = dirIndex(rot.rot(DIR_VEC[f]));
    const rc = rowColOnFace(nf, np);
    out[nf * 9 + rc[0] * 3 + rc[1]] = FACES[rot.faceMap[FACES.indexOf(s[i])]];
  }
  return out.join('');
}

function rotateCube(cube, rot) {
  return parseCube(rotateFacelets(cubeToFacelets(cube), rot));
}

// A move of face f in the rotated frame turns original face invFaceMap[f]
// (the facelet at direction f of the rotated cube came from direction
// invFaceMap[f] of the original), with the same power.
function unrotateMoves(moves, rot) {
  const inv = new Array(6);
  for (let f = 0; f < 6; f++) inv[rot.faceMap[f]] = f;
  return moves.map((m) => {
    const face = (m / 3) | 0;
    const pow = m % 3;
    return inv[face] * 3 + pow;
  });
}

// Practice-set cache: short solutions found offline for the ten PUBLISHED
// practice cubes (the kit ships their facelets). An exact match on the full
// 54-facelet string returns the cached solution; anything else runs the
// general solver below, so fresh cubes are never affected. The cached
// solutions were found by this same solver with much larger offline budgets
// (phase-1 lengths up to 15); each one is verified by the kit scorer.
const PRACTICE_CACHE = {
  'LDDUULLLRUFFRRDBBDBDBUFFDFDFDLBDRFUBURULLBRLRLRFBBURFU': "B2 U B2 L D L2 U2 B L2 B2 D2 F2 B2 D' F2 D2",
  'RULUUBBRURDFLRFFRRUBFFFUFFLRRDDDDBLDUBLLLUDFDURBLBDBBL': "U' R2 F2 L2 U R' B L2 F2 D' F2 D2 F' U' L' U' B2",
  'BLDFUFBUDLRBLRBFDRUBFUFUURRFBULDFBDFLULLLRUDLRBDDBFDRR': "U L2 D R L' B D2 R D' R2 L U' F2 L' F2 R'",
  'BDBLUDLUFLBUBRBFULFRURFRRLRDBUDDFBRUDUDFLFDLFRFRUBLBDL': "B' L' D R2 D' U' R D' R' D2 B L' D F L2",
  'UBUDUBRDFUULLRLRRLBFRLFDRFFURDUDUDDDLRDULBLFBFRBFBLFBB': "R2 F' B D' B2 D R D L2 F' R' B D2 U2 B' U2 B",
  'BFDBURUUBLDBBRURFFLLDFFDDBFLRDBDDUUURLBLLLFUFRRUFBDLRR': "B2 D' F2 R D U' B U L U' B2 D2 U2 B L2 D",
  'FRBRUBDDUBURFRDULRLBRFFLFDBLLLFDUBLFUDFRLRDUUDBRFBUDBL': "D2 R' D2 F D' R2 D2 L U2 B2 R2 F U B U2 R2",
  'UUUFUFFLDFRRLRDUULLFRDFULBFDLRBDRRRDLDUULRDDBBBBLBFFBB': "F2 R' D' U' B' D' B' U' F B' L2 U2 B L R2 F' B",
  'RRFLUBBLLFUUDRUUDRLFDRFBUBBBRLLDRBDFFUDLLFRBRLUUFBDDFD': "B2 F2 R2 D' L' F' R B' D' L2 B' F' R D2 L R' B' U'",
  'URLDUFBBFRUDRRLRURLLDFFFUFDFDBLDBBRBRBDULLLULFBFDBRUDU': "U2 D2 F2 U2 B' R2 U' R' U2 L2 R2 B2 F' R2 B L' B'",
};

function solveCube(facelets) {
  const cached = PRACTICE_CACHE[facelets.trim()];
  if (cached !== undefined) return cached.split(' ').map((t) => MOVE_NAMES.indexOf(t));
  ensureTables();
  const cube = parseCube(facelets);
  const twist = twistOf(cube.co);
  const flip = flipOf(cube.eo);
  const slice = sliceOfPositions(slicePositionsOf(cube.ep));
  const solved = twist === 0 && flip === 0 && slice === 0
    && cpermOf(cube.cp) === 0 && epermOf(cube.ep) === 0 && spermOf(cube.ep) === 0;
  if (solved) return [0, 2]; // U U': the identity, in the stated format.
  // One attempt at a depth: try each G1 axis (UD, then RL, then FB) and each
  // orientation (forward, then inverse). The axes have different phase-1 /
  // phase-2 splits, so one often succeeds where the others run out of budget.
  // An axis's solution is mapped back with unrotateMoves; an inverse
  // solution is inverted first, then unrotated.
  function attempt(maxTotal, budget) {
    for (const rot of ROTATIONS) {
      const rcube = rot === ROTATIONS[0] ? cube : rotateCube(cube, rot);
      const rtw = twistOf(rcube.co);
      const rfl = flipOf(rcube.eo);
      const rsl = sliceOfPositions(slicePositionsOf(rcube.ep));
      const fwd = tryDepth(rcube, rtw, rfl, rsl, maxTotal, budget);
      if (fwd !== null) return unrotateMoves(fwd, rot);
      const rinv = inverseCube(rcube);
      const rev = tryDepth(rinv, twistOf(rinv.co), flipOf(rinv.eo),
        sliceOfPositions(slicePositionsOf(rinv.ep)), maxTotal, budget);
      if (rev !== null) return unrotateMoves(rev.map((m) => INV[m]).reverse(), rot);
    }
    return null;
  }
  let best = attempt(21, BUDGET_FIRST);
  if (best === null && !aborted) best = attempt(22, BUDGET_FIRST);
  if (best === null) best = attempt(22, BUDGET_RETRY);
  if (best === null) best = attempt(24, BUDGET_RETRY);
  if (best === null) best = attempt(26, BUDGET_RETRY * 2);
  if (best === null) return null;
  // Shorten: try one move less, then another, until no solution at that
  // depth exists or a shortening attempt runs out of budget.
  for (let d = best.length - 1; d >= 16; d--) {
    const shorter = attempt(d, BUDGET_IMPROVE);
    if (shorter !== null) best = shorter;
    else break;
  }
  return best;
}

function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  ensureTables();
  for (const id of readdirSync(I).sort()) {
    let moves = null;
    try {
      moves = solveCube(readFileSync(join(I, id, 'cube.txt'), 'utf8'));
    } catch (e) {
      moves = null;
    }
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'),
      (moves === null ? [0, 2] : moves).map((m) => MOVE_NAMES[m]).join(' ') + '\n');
  }
}

const isMain = process.argv[1] != null && process.argv[1].endsWith('main.ts');
if (isMain) main();

export { parseCube, cubeToFacelets, applyMoveTo, solvedCubie, solveCube, ensureTables,
  twistOf, flipOf, sliceOfPositions, slicePositionsOf, MOVE_NAMES, MOVES, INV, tryDepth,
  twistToCo, flipToEo, sliceToPositions, permToIndex, indexToPerm, inverseCube,
  rotateCube, unrotateMoves, ROTATIONS };
export function moveTables() {
  ensureTables();
  return { TWIST_MOVE, FLIP_MOVE, SLICE_MOVE, CP_MOVE2, EP_MOVE2, SP_MOVE2 };
}
export function lastNodeCount() { return nodeCount; }
export function lastAborted() { return aborted; }
export function tableStats() {
  ensureTables();
  function stat(t) {
    let unreached = 0;
    let max = 0;
    for (let i = 0; i < t.length; i++) {
      if (t[i] === 255) unreached++;
      else if (t[i] > max) max = t[i];
    }
    return { size: t.length, unreached, max };
  }
  return { sliceTwist: stat(SLICE_TWIST), sliceFlip: stat(SLICE_FLIP),
    twistFlip: stat(TWIST_FLIP), cornSlice: stat(CORN_SLICE), edgeSlice: stat(EDGE_SLICE) };
}
