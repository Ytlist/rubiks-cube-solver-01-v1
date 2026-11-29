// Beginner's-method Rubik's Cube solver, written for
// make.fun rubiks-cube-solver-01-run-20261129.
// Pipeline: D cross (bounded deepening search) -> D corners one by one
// (cross kept intact) -> middle-layer edges (standard insertion moves,
// tried in both orientations) -> last layer in four small exact searches
// (edge orientation, corner orientation with Sune, corner permutation
// with A-perm, edge permutation with U-perm).
// Everything is bounded by depth / node counts, never by the clock:
// no Date, no Math.random, no environment reads, so two runs of the
// same input produce byte-identical output.
// Node 22, erasable TypeScript only (runs as plain JavaScript).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ------------------------------------------------------------ cube state
// Faces are U R F D L B (indices 0..5). A move is face*3 + power, where
// power 0 = quarter turn, 1 = half turn, 2 = counter-clockwise quarter.
// State is Kociemba cubies: corner slots URF UFL ULB UBR DFR DLF DBL DRB
// and edge slots UR UF UL UB DR DF DL DB FR FL BL BR.
const FACE_LETTERS = 'URFDLB';

// Quarter-turn tables for the six faces, in Kociemba's canonical form:
// for each face, where each cubie goes (cp/ep) and how its orientation
// changes (co/eo).
const QUARTER = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

function moveText(m) {
  return FACE_LETTERS[(m / 3) | 0] + ['', '2', "'"][m % 3];
}
function moveInverse(m) {
  return m % 3 === 0 ? m + 2 : m % 3 === 1 ? m : m - 2;
}

class CubeState {
  constructor(src) {
    this.cp = src ? src.cp.slice() : [0, 1, 2, 3, 4, 5, 6, 7];
    this.co = src ? src.co.slice() : [0, 0, 0, 0, 0, 0, 0, 0];
    this.ep = src ? src.ep.slice() : [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    this.eo = src ? src.eo.slice() : [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  }
  copy() { return new CubeState(this); }
  // Apply one move (face*3 + power); a half turn is two quarter turns.
  doMove(m) {
    const q = QUARTER[(m / 3) | 0];
    const times = (m % 3) + 1;
    for (let t = 0; t < times; t++) {
      const ncp = new Array(8), nco = new Array(8);
      const nep = new Array(12), neo = new Array(12);
      for (let i = 0; i < 8; i++) {
        ncp[i] = this.cp[q.cp[i]];
        nco[i] = (this.co[q.cp[i]] + q.co[i]) % 3;
      }
      for (let i = 0; i < 12; i++) {
        nep[i] = this.ep[q.ep[i]];
        neo[i] = (this.eo[q.ep[i]] + q.eo[i]) % 2;
      }
      this.cp = ncp; this.co = nco; this.ep = nep; this.eo = neo;
    }
    return this;
  }
  doMoves(list) { for (const m of list) this.doMove(m); return this; }
  solved() {
    for (let i = 0; i < 8; i++) if (this.cp[i] !== i || this.co[i] !== 0) return false;
    for (let i = 0; i < 12; i++) if (this.ep[i] !== i || this.eo[i] !== 0) return false;
    return true;
  }
}

// ------------------------------------------------------------ facelet input
function faceletIndex(face, n) {
  return 9 * FACE_LETTERS.indexOf(face) + n - 1;
}
// For each corner slot, the three facelet positions (U/D face first).
const CORNER_SPOTS = [
  [faceletIndex('U', 9), faceletIndex('R', 1), faceletIndex('F', 3)],
  [faceletIndex('U', 7), faceletIndex('F', 1), faceletIndex('L', 3)],
  [faceletIndex('U', 1), faceletIndex('L', 1), faceletIndex('B', 3)],
  [faceletIndex('U', 3), faceletIndex('B', 1), faceletIndex('R', 3)],
  [faceletIndex('D', 3), faceletIndex('F', 9), faceletIndex('R', 7)],
  [faceletIndex('D', 1), faceletIndex('L', 9), faceletIndex('F', 7)],
  [faceletIndex('D', 7), faceletIndex('B', 9), faceletIndex('L', 7)],
  [faceletIndex('D', 9), faceletIndex('R', 9), faceletIndex('B', 7)],
];
// For each edge slot, its two facelet positions.
const EDGE_SPOTS = [
  [faceletIndex('U', 6), faceletIndex('R', 2)],
  [faceletIndex('U', 8), faceletIndex('F', 2)],
  [faceletIndex('U', 4), faceletIndex('L', 2)],
  [faceletIndex('U', 2), faceletIndex('B', 2)],
  [faceletIndex('D', 6), faceletIndex('R', 8)],
  [faceletIndex('D', 2), faceletIndex('F', 8)],
  [faceletIndex('D', 4), faceletIndex('L', 8)],
  [faceletIndex('D', 8), faceletIndex('B', 8)],
  [faceletIndex('F', 6), faceletIndex('R', 4)],
  [faceletIndex('F', 4), faceletIndex('L', 6)],
  [faceletIndex('B', 6), faceletIndex('L', 4)],
  [faceletIndex('B', 4), faceletIndex('R', 6)],
];
const CORNER_NAMES = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_NAMES = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function parseFacelets(str) {
  if (typeof str !== 'string' || !/^[URFDLB]{54}$/.test(str)) return null;
  // Centres must match their faces.
  for (let i = 0; i < 6; i++) if (str[9 * i + 4] !== FACE_LETTERS[i]) return null;
  const cube = new CubeState();
  const seenCorners = new Set();
  for (let slot = 0; slot < 8; slot++) {
    // Find which of the three stickers sits on the U/D face: that is the twist.
    let twist = 0;
    while (twist < 3 && str[CORNER_SPOTS[slot][twist]] !== 'U' && str[CORNER_SPOTS[slot][twist]] !== 'D') twist++;
    if (twist === 3) return null;
    const piece = CORNER_NAMES.findIndex((name) =>
      name[0] === str[CORNER_SPOTS[slot][twist]] &&
      name[1] === str[CORNER_SPOTS[slot][(twist + 1) % 3]] &&
      name[2] === str[CORNER_SPOTS[slot][(twist + 2) % 3]]);
    if (piece < 0 || seenCorners.has(piece)) return null;
    seenCorners.add(piece);
    cube.cp[slot] = piece;
    cube.co[slot] = twist;
  }
  const seenEdges = new Set();
  for (let slot = 0; slot < 12; slot++) {
    const a = str[EDGE_SPOTS[slot][0]], b = str[EDGE_SPOTS[slot][1]];
    let piece = EDGE_NAMES.findIndex((name) => name[0] === a && name[1] === b);
    let flip = 0;
    if (piece < 0) {
      piece = EDGE_NAMES.findIndex((name) => name[0] === b && name[1] === a);
      flip = 1;
    }
    if (piece < 0 || seenEdges.has(piece)) return null;
    seenEdges.add(piece);
    cube.ep[slot] = piece;
    cube.eo[slot] = flip;
  }
  return cube;
}

function parseMoveString(text) {
  const moves = [];
  for (const tok of text.split(/\s+/)) {
    if (tok === '') continue;
    const m = /^([URFDLB])([2']?)$/.exec(tok);
    if (m === null) return null;
    moves.push(FACE_LETTERS.indexOf(m[1]) * 3 + (m[2] === '' ? 0 : m[2] === '2' ? 1 : 2));
  }
  return moves;
}

// ------------------------------------------------------------ bounded search
// Iterative-deepening depth-first search over the 18 moves, never turning
// the same face twice in a row. `estimate` is an admissible-ish lower bound
// on the moves still needed; the search is bounded by depth, never by time.
function deepeningSearch(start, estimate, depthLimit) {
  const path = [];
  function recurse(state, depth, prevFace) {
    if (estimate(state) === 0) return true;
    if (depth + estimate(state) > depthLimit) return false;
    for (let face = 0; face < 6; face++) {
      if (face === prevFace) continue;
      for (let power = 0; power < 3; power++) {
        const m = face * 3 + power;
        state.doMove(m);
        path.push(m);
        if (recurse(state, depth + 1, face)) return true;
        path.pop();
        state.doMove(moveInverse(m));
      }
    }
    return false;
  }
  for (let limit = 0; limit <= depthLimit; limit++) {
    path.length = 0;
    if (recurse(start.copy(), 0, -1)) return path.slice();
  }
  return null;
}

// D-cross heuristic: one per D edge (slots 4..7) that is not home and oriented.
function crossEstimate(c) {
  let bad = 0;
  for (let i = 4; i < 8; i++) if (c.ep[i] !== i || c.eo[i] !== 0) bad++;
  return bad;
}
// D-corner heuristic for target slot `target`, with `finished` corners
// already placed: 3 per corner still wrong, 1 for a twisted-but-placed
// target corner, 2 per cross edge disturbed.
function cornerEstimateFactory(finished) {
  return (c, target) => {
    let h = 0;
    const where = c.cp.indexOf(target);
    if (where !== target) h += 3;
    else if (c.co[target] !== 0) h += 1;
    for (let i = 4; i < 8; i++) if (c.ep[i] !== i || c.eo[i] !== 0) h += 2;
    for (const d of finished) if (c.cp[d] !== d || c.co[d] !== 0) h += 3;
    return h;
  };
}

// ------------------------------------------------------------ short BFS
// Breadth-first search over short algorithm sequences for one last-layer
// sub-goal. `algs` are move lists; `signature` identifies the relevant
// part of the state; `done` tests the goal.
function algBfs(start, algs, signature, done) {
  const first = start.copy();
  if (done(first)) return [];
  const parent = new Map([[signature(first), null]]);
  const queue = [first];
  const queueAlg = [null];
  while (queue.length > 0) {
    const cur = queue.shift();
    const curKey = signature(cur);
    for (let a = 0; a < algs.length; a++) {
      const next = cur.copy().doMoves(algs[a]);
      const key = signature(next);
      if (parent.has(key)) continue;
      parent.set(key, { prev: curKey, alg: a });
      if (done(next)) {
        const seq = [a];
        let k = curKey;
        while (parent.get(k) !== null) {
          const entry = parent.get(k);
          seq.unshift(entry.alg);
          k = entry.prev;
        }
        const out = [];
        for (const ai of seq) out.push(...algs[ai]);
        return out;
      }
      queue.push(next);
      queueAlg.push(a);
    }
  }
  return null;
}

const SUNE = parseMoveString("R U R' U R U2 R'");
const SUNE_REV = parseMoveString("R U2 R' U' R U' R'");
const A_PERM = parseMoveString("R' F R' B2 R F' R' B2 R2");
const A_PERM_REV = A_PERM.map(moveInverse).reverse();
const U_PERM = parseMoveString("R U' R U R U R U' R' U' R2");
const U_PERM_REV = U_PERM.map(moveInverse).reverse();
const EDGE_FLIP = parseMoveString("F R U R' U' F'");
// U, U2, U' as one-move "algorithms".
const U_ALGS = [[0], [1], [2]];

// Relabel the faces of a move list through `map` (face letter -> face letter).
function relabelMoves(moves, map) {
  return moves.map((m) => FACE_LETTERS.indexOf(map[FACE_LETTERS[(m / 3) | 0]]) * 3 + (m % 3));
}
// Rotate the whole frame around the U-D axis k quarter turns.
function rotateFrame(moves, k) {
  const frames = [
    { U: 'U', R: 'R', F: 'F', D: 'D', L: 'L', B: 'B' },
    { U: 'U', R: 'B', F: 'R', D: 'D', L: 'F', B: 'L' },
    { U: 'U', R: 'L', F: 'B', D: 'D', L: 'R', B: 'F' },
    { U: 'U', R: 'F', F: 'L', D: 'D', L: 'B', B: 'R' },
  ];
  return relabelMoves(moves, frames[k % 4]);
}

// ------------------------------------------------------------ the solver
function solveOne(cube) {
  const all = [];
  const commit = (moves) => { cube.doMoves(moves); all.push(...moves); };

  // 1. D cross (white on D), at most 8 moves.
  const cross = deepeningSearch(cube, crossEstimate, 8);
  if (cross === null) return null;
  commit(cross);

  // 2. D corners, one slot at a time; the cross and the corners already
  // placed are charged in the heuristic so the search protects them.
  const placed = [];
  for (let slot = 4; slot < 8; slot++) {
    const estimate = cornerEstimateFactory(placed);
    const found = deepeningSearch(cube, (c) => estimate(c, slot), 13);
    if (found === null) return null;
    commit(found);
    placed.push(slot);
  }

  // 3. Middle-layer edges. Standard right/left insertion moves, rotated to
  // each slot; each slot is tried from its two neighbouring U positions.
  const INSERT_R = parseMoveString("U R U' R' U' F' U F");
  const INSERT_L = parseMoveString("U' L' U L U F U' F'");
  // slot -> [frame rotation, U position for the right insertion,
  //          U position for the left insertion]; U edge slots: 0=UR, 1=UF,
  //          2=UL, 3=UB.
  const SLOT_PLAN = { 8: [0, 1, 0], 11: [1, 0, 3], 10: [2, 3, 2], 9: [3, 2, 1] };
  const edgeHome = (s) => cube.ep[s] === s && cube.eo[s] === 0;
  function tryInsert(slot) {
    const [rot, uposR, uposL] = SLOT_PLAN[slot];
    const tries = [
      { alg: rotateFrame(INSERT_R, rot), upos: uposR },
      { alg: rotateFrame(INSERT_L, (rot + 1) % 4), upos: uposL },
    ];
    for (const t of tries) {
      // Bring the wanted edge to the right U position with U turns.
      let ok = false;
      for (let k = 0; k < 4; k++) {
        if (cube.ep.indexOf(slot) === t.upos) { ok = true; break; }
        commit([0]); // U
      }
      if (!ok) return false;
      const trial = cube.copy().doMoves(t.alg);
      if (trial.ep[slot] === slot && trial.eo[slot] === 0) {
        commit(t.alg);
        return true;
      }
    }
    return false;
  }
  for (let slot = 8; slot < 12; slot++) {
    if (edgeHome(slot)) continue;
    let guard = 0;
    while (!edgeHome(slot) && guard++ < 6) {
      const where = cube.ep.indexOf(slot);
      if (where >= 8 && where <= 11) {
        // Edge is stuck in another middle slot: push it out to the U layer.
        const [rot] = SLOT_PLAN[where];
        commit(rotateFrame(INSERT_R, rot));
      } else if (!tryInsert(slot)) {
        return null;
      }
    }
    if (!edgeHome(slot)) return null;
  }

  // 4. Orient the U edges (BFS over the edge-flip algorithm + U turns).
  const edgeSig = (c) => c.ep.slice(0, 4).join(',') + '|' + c.eo.slice(0, 4).join(',');
  const edgesOriented = (c) => c.eo[0] === 0 && c.eo[1] === 0 && c.eo[2] === 0 && c.eo[3] === 0;
  const step4 = algBfs(cube, [EDGE_FLIP, ...U_ALGS], edgeSig, edgesOriented);
  if (step4 === null) return null;
  commit(step4);

  // 5. Orient the U corners (BFS over Sune and its inverse + U turns;
  // edge permutation may move, that is fixed later).
  const cornerSig = (c) => c.cp.slice(0, 4).join(',') + '|' + c.co.slice(0, 4).join(',');
  const cornersOriented = (c) => c.co[0] === 0 && c.co[1] === 0 && c.co[2] === 0 && c.co[3] === 0;
  const step5 = algBfs(cube, [SUNE, SUNE_REV, ...U_ALGS], cornerSig, cornersOriented);
  if (step5 === null) return null;
  commit(step5);

  // 6. Permute the U corners (BFS over A-perm and its inverse + U turns;
  // orientation is preserved by these algorithms).
  const cornersPlaced = (c) => c.cp[0] === 0 && c.cp[1] === 1 && c.cp[2] === 2 && c.cp[3] === 3;
  const step6 = algBfs(cube, [A_PERM, A_PERM_REV, ...U_ALGS], cornerSig, cornersPlaced);
  if (step6 === null) return null;
  commit(step6);

  // 7. Permute the U edges (BFS over U-perm and its inverse + U turns).
  // The goal also re-checks corner permutation, because the U turns in
  // this search move the U corners that step 6 just placed.
  const bothSig = (c) => cornerSig(c) + '|' + edgeSig(c);
  const edgesPlaced = (c) =>
    c.ep[0] === 0 && c.ep[1] === 1 && c.ep[2] === 2 && c.ep[3] === 3 && cornersPlaced(c);
  const step7 = algBfs(cube, [U_PERM, U_PERM_REV, ...U_ALGS], bothSig, edgesPlaced);
  if (step7 === null) return null;
  commit(step7);

  return cube.solved() ? all : null;
}

// ------------------------------------------------------------ entry point
const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(INPUT_DIR).sort()) {
  const cube = parseFacelets(readFileSync(join(INPUT_DIR, id, 'cube.txt'), 'utf8').trim());
  if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
  const moves = solveOne(cube);
  if (moves === null) throw new Error(`${id}: solver failed`);
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), moves.map(moveText).join(' ') + '\n');
}
