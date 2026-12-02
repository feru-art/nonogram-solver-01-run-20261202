import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';

const IDS = Array.from({ length: 10 }, (_, i) => 'i' + String(i + 1).padStart(3, '0'));
const INPUT_ROOT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_ROOT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
let workLimit = 0;
const MAXN = 71;
const MAXK = 36;
const VS = new Uint8Array(MAXK * MAXN);
const FS = new Uint8Array(MAXK * MAXN);
const BS = new Uint8Array(MAXK * MAXN);
const FE = new Uint8Array(MAXK * MAXN);
const PREF_E = new Int16Array(MAXN + 1);
const PREF_F = new Int16Array(MAXN + 1);
const CNT = new Int16Array(MAXN + 1);
const SUF = new Int16Array(MAXN + 2);
const DIFF = new Int16Array(MAXN + 1);
const LASTF_B = new Int16Array(MAXN + 1);
const NEXTF_B = new Int16Array(MAXN + 1);
const LASTF_C = new Int16Array(MAXN);
const NEXTF_C = new Int16Array(MAXN);
const CANF = new Uint8Array(MAXN);
const CANE = new Uint8Array(MAXN);
let work = 0;
let best = null;
let bestKnown = -1;

function parseClue(line) {
  const s = line.trim();
  return s === '0' || s === '' ? [] : s.split(/\s+/).map(Number);
}

function parsePuzzle(text) {
  const lines = text.trim().split(/\r?\n/);
  const [w, h] = lines[0].trim().split(/\s+/).map(Number);
  const rows = lines.slice(1, 1 + h).map(parseClue);
  const cols = lines.slice(1 + h, 1 + h + w).map(parseClue);
  return {
    w,
    h,
    rows,
    cols,
    rowSum: rows.map((clue) => clue.reduce((a, b) => a + b, 0)),
    colSum: cols.map((clue) => clue.reduce((a, b) => a + b, 0)),
  };
}

function lineForced(cells, clue) {
  work += cells.length * (clue.length + 1);
  if (work > workLimit) throw new Error('work budget');
  const n = cells.length;
  const k = clue.length;
  if (k === 0) {
    for (let i = 0; i < n; i++) if (cells[i] === 1) return null;
    return new Uint8Array(n).fill(2);
  }
  PREF_E[0] = 0;
  PREF_F[0] = 0;
  for (let i = 0; i < n; i++) {
    PREF_E[i + 1] = PREF_E[i] + (cells[i] === 2 ? 1 : 0);
    PREF_F[i + 1] = PREF_F[i] + (cells[i] === 1 ? 1 : 0);
  }
  for (let s = 0; s <= n; s++) LASTF_B[s] = s === 0 ? -1 : cells[s - 1] === 1 ? s - 1 : LASTF_B[s - 1];
  for (let e = n; e >= 0; e--) NEXTF_B[e] = e === n ? n : cells[e] === 1 ? e : NEXTF_B[e + 1];
  for (let i = 0; i < n; i++) LASTF_C[i] = i === 0 ? -1 : cells[i - 1] === 1 ? i - 1 : LASTF_C[i - 1];
  for (let i = n - 1; i >= 0; i--) NEXTF_C[i] = i === n - 1 ? n : cells[i + 1] === 1 ? i + 1 : NEXTF_C[i + 1];
  for (let j = 0; j < k; j++) {
    const c = clue[j];
    const base = j * MAXN;
    for (let s = 0; s <= n; s++) {
      VS[base + s] = s + c <= n && PREF_E[s + c] - PREF_E[s] === 0 ? 1 : 0;
      FS[base + s] = 0;
      BS[base + s] = 0;
      FE[base + s] = 0;
    }
  }
  for (let j = 0; j < k; j++) {
    const c = clue[j];
    const base = j * MAXN;
    if (j === 0) {
      for (let s = 0; s <= n; s++) FS[base + s] = VS[base + s] && PREF_F[s] === 0 ? 1 : 0;
    } else {
      const prev = (j - 1) * MAXN;
      CNT[0] = 0;
      for (let e = 0; e <= n; e++) CNT[e + 1] = CNT[e] + FE[prev + e];
      for (let s = 0; s <= n; s++) {
        const f = LASTF_B[s];
        FS[base + s] = VS[base + s] && CNT[s] - CNT[f + 1] > 0 ? 1 : 0;
      }
    }
    for (let s = 0; s <= n; s++) if (FS[base + s]) FE[base + s + c] = 1;
  }
  for (let j = k - 1; j >= 0; j--) {
    const c = clue[j];
    const base = j * MAXN;
    if (j === k - 1) {
      for (let s = 0; s <= n; s++) BS[base + s] = VS[base + s] && PREF_F[n] - PREF_F[s + c] === 0 ? 1 : 0;
    } else {
      const next = (j + 1) * MAXN;
      SUF[n + 1] = 0;
      for (let t = n; t >= 0; t--) SUF[t] = SUF[t + 1] + BS[next + t];
      for (let s = 0; s <= n; s++) {
        if (!VS[base + s]) continue;
        const e = s + c;
        const nf = NEXTF_B[e];
        BS[base + s] = SUF[e + 1] - SUF[nf + 1] > 0 ? 1 : 0;
      }
    }
  }
  for (let i = 0; i <= n; i++) DIFF[i] = 0;
  for (let j = 0; j < k; j++) {
    const c = clue[j];
    const base = j * MAXN;
    let any = 0;
    for (let s = 0; s <= n; s++) {
      if (FS[base + s] && BS[base + s]) {
        any = 1;
        DIFF[s]++;
        DIFF[s + c]--;
      }
    }
    if (!any) return null;
  }
  let run = 0;
  for (let i = 0; i < n; i++) {
    run += DIFF[i];
    CANF[i] = run > 0 ? 1 : 0;
    CANE[i] = 0;
  }
  for (let gap = -1; gap < k; gap++) {
    if (gap >= 0) {
      const base = gap * MAXN;
      CNT[0] = 0;
      for (let e = 0; e <= n; e++) CNT[e + 1] = CNT[e] + FE[base + e];
    }
    if (gap < k - 1) {
      const next = (gap + 1) * MAXN;
      SUF[n + 1] = 0;
      for (let t = n; t >= 0; t--) SUF[t] = SUF[t + 1] + BS[next + t];
    }
    for (let i = 0; i < n; i++) {
      if (cells[i] === 1 || CANE[i]) continue;
      const lf = LASTF_C[i];
      const left = gap < 0 ? lf < 0 : CNT[i + 1] - CNT[lf + 1] > 0;
      if (!left) continue;
      const nf = NEXTF_C[i];
      const right = gap === k - 1 ? nf === n : SUF[i + 1] - SUF[nf + 1] > 0;
      if (right) CANE[i] = 1;
    }
  }
  const forced = new Uint8Array(n);
  for (let i = 0; i < n; i++) {
    if (CANF[i] && CANE[i]) forced[i] = 0;
    else if (CANF[i]) forced[i] = 1;
    else if (CANE[i]) forced[i] = 2;
    else return null;
    if (cells[i] === 1 && forced[i] !== 1) return null;
    if (cells[i] === 2 && forced[i] !== 2) return null;
  }
  return forced;
}

function lineCells(puzzle, grid, line) {
  const { w, h } = puzzle;
  const isRow = line < h;
  const n = isRow ? w : h;
  const cells = new Uint8Array(n);
  for (let i = 0; i < n; i++) cells[i] = isRow ? grid[line * w + i] : grid[i * w + line - h];
  return cells;
}

function lineClue(puzzle, line) {
  return line < puzzle.h ? puzzle.rows[line] : puzzle.cols[line - puzzle.h];
}

function propagate(puzzle, grid, seed = null) {
  const { w, h } = puzzle;
  const queue = [];
  const queued = new Uint8Array(w + h);
  if (seed) {
    for (const line of seed) {
      if (!queued[line]) {
        queue.push(line);
        queued[line] = 1;
      }
    }
  } else {
    for (let i = 0; i < w + h; i++) {
      queue.push(i);
      queued[i] = 1;
    }
  }
  for (let head = 0; head < queue.length; head++) {
    const line = queue[head];
    queued[line] = 0;
    const forced = lineForced(lineCells(puzzle, grid, line), lineClue(puzzle, line));
    if (!forced) return false;
    const isRow = line < h;
    const n = isRow ? w : h;
    for (let i = 0; i < n; i++) {
      if (!forced[i]) continue;
      const idx = isRow ? line * w + i : i * w + line - h;
      if (grid[idx] === 0) {
        grid[idx] = forced[i];
        const other = isRow ? h + i : i;
        if (!queued[other]) {
          queue.push(other);
          queued[other] = 1;
        }
      } else if (grid[idx] !== forced[i]) return false;
    }
  }
  return true;
}

function runsOf(values) {
  const runs = [];
  let run = 0;
  for (const value of values) {
    if (value === 1) run++;
    else if (run > 0) {
      runs.push(run);
      run = 0;
    }
  }
  if (run > 0) runs.push(run);
  return runs;
}

function sameClue(a, b) {
  return a.length === b.length && a.every((value, i) => value === b[i]);
}

function valid(puzzle, grid) {
  if (grid.includes(0)) return false;
  const { w, h, rows, cols } = puzzle;
  for (let y = 0; y < h; y++) if (!sameClue(runsOf(grid.slice(y * w, y * w + w)), rows[y])) return false;
  for (let x = 0; x < w; x++) {
    const col = [];
    for (let y = 0; y < h; y++) col.push(grid[y * w + x]);
    if (!sameClue(runsOf(col), cols[x])) return false;
  }
  return true;
}

function knownCount(grid) {
  let count = 0;
  for (const value of grid) if (value) count++;
  return count;
}

function linePlacements(cells, clue, cap) {
  const n = cells.length;
  const k = clue.length;
  work += n * (k + 1);
  if (work > workLimit) throw new Error('work budget');
  const prefF = new Int16Array(n + 1);
  for (let i = 0; i < n; i++) prefF[i + 1] = prefF[i] + (cells[i] === 1 ? 1 : 0);
  const suf = new Int16Array(k + 1);
  for (let j = k - 1; j >= 0; j--) suf[j] = suf[j + 1] + clue[j] + (j < k - 1 ? 1 : 0);
  const starts = new Int16Array(k);
  const out = [];
  let nodes = 0;
  function rec(j, lo) {
    if (out.length > cap) return;
    if ((++nodes & 255) === 0) {
      work += 2048;
      if (work > workLimit) throw new Error('work budget');
    }
    if (j === k) {
      if (prefF[n] - prefF[lo] > 0) return;
      const p = new Uint8Array(n).fill(2);
      for (let t = 0; t < k; t++) for (let i = starts[t]; i < starts[t] + clue[t]; i++) p[i] = 1;
      out.push(p);
      return;
    }
    const c = clue[j];
    const lastStart = n - suf[j];
    for (let s = lo; s <= lastStart; s++) {
      if (prefF[s] - prefF[lo] > 0) break;
      let ok = true;
      for (let i = s; i < s + c; i++) {
        if (cells[i] === 2) {
          ok = false;
          break;
        }
      }
      if (!ok) continue;
      if (s + c < n && cells[s + c] === 1) continue;
      starts[j] = s;
      rec(j + 1, s + c + 1);
      if (out.length > cap) return;
    }
  }
  rec(0, 0);
  return out.length > cap ? null : out;
}

function probe(puzzle, grid, cap) {
  const { w, h } = puzzle;
  for (let round = 0; round < 4; round++) {
    work += w * h * 2;
    if (work > workLimit) throw new Error('work budget');
    const rowU = new Int16Array(h);
    const colU = new Int16Array(w);
    let unknowns = 0;
    for (let y = 0; y < h; y++) {
      for (let x = 0; x < w; x++) {
        if (grid[y * w + x] === 0) {
          rowU[y]++;
          colU[x]++;
          unknowns++;
        }
      }
    }
    if (!unknowns) return true;
    const cand = [];
    for (let y = 0; y < h; y++) {
      for (let x = 0; x < w; x++) {
        const idx = y * w + x;
        if (grid[idx] === 0) cand.push([rowU[y] * colU[x], rowU[y] + colU[x], idx]);
      }
    }
    cand.sort((a, b) => a[0] - b[0] || a[1] - b[1] || a[2] - b[2]);
    let changed = false;
    const take = Math.min(cap, cand.length);
    for (let ci = 0; ci < take; ci++) {
      const idx = cand[ci][2];
      if (grid[idx] !== 0) continue;
      const y = Math.floor(idx / w);
      const x = idx % w;
      const branches = [null, null];
      for (let vi = 0; vi < 2; vi++) {
        const copy = grid.slice();
        copy[idx] = vi === 0 ? 1 : 2;
        branches[vi] = propagate(puzzle, copy, [y, h + x]) ? copy : null;
      }
      if (!branches[0] && !branches[1]) return false;
      if (!branches[0] || !branches[1]) {
        grid.set(branches[0] || branches[1]);
        changed = true;
        break;
      }
      const seeds = [];
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === 0 && branches[0][i] !== 0 && branches[0][i] === branches[1][i]) {
          grid[i] = branches[0][i];
          seeds.push(Math.floor(i / w), h + (i % w));
        }
      }
      if (seeds.length) {
        if (!propagate(puzzle, grid, seeds)) return false;
        changed = true;
      }
    }
    if (!changed) return true;
  }
  return true;
}

function chooseCell(puzzle, grid) {
  const { w, h, rows, cols } = puzzle;
  const rowUnknown = new Array(h).fill(0);
  const colUnknown = new Array(w).fill(0);
  for (let y = 0; y < h; y++) {
    for (let x = 0; x < w; x++) {
      if (grid[y * w + x] === 0) {
        rowUnknown[y]++;
        colUnknown[x]++;
      }
    }
  }
  let bestIdx = -1;
  let bestScore = Infinity;
  let bestWide = Infinity;
  for (let y = 0; y < h; y++) {
    for (let x = 0; x < w; x++) {
      const idx = y * w + x;
      if (grid[idx] !== 0) continue;
      const score = rowUnknown[y] * colUnknown[x];
      const wide = rowUnknown[y] + colUnknown[x];
      if (score < bestScore || (score === bestScore && wide < bestWide)) {
        bestIdx = idx;
        bestScore = score;
        bestWide = wide;
      }
    }
  }
  if (bestIdx < 0) return null;
  const y = Math.floor(bestIdx / w);
  const x = bestIdx % w;
  const rowSum = rows[y].reduce((a, b) => a + b, 0);
  const colSum = cols[x].reduce((a, b) => a + b, 0);
  const fillFirst = rowSum / w + colSum / h >= 1;
  return { idx: bestIdx, values: fillFirst ? [1, 2] : [2, 1] };
}

function placementScore(puzzle, line, placement) {
  const { w, h, rowSum, colSum } = puzzle;
  let score = 0;
  if (line < h) {
    for (let x = 0; x < w; x++) {
      const density = colSum[x] / h;
      score += placement[x] === 1 ? density : 1 - density;
    }
  } else {
    for (let y = 0; y < h; y++) {
      const density = rowSum[y] / w;
      score += placement[y] === 1 ? density : 1 - density;
    }
  }
  return score;
}

function chooseLineBranch(puzzle, grid) {
  const { w, h } = puzzle;
  const counts = new Int16Array(w + h);
  for (let y = 0; y < h; y++) {
    for (let x = 0; x < w; x++) {
      if (grid[y * w + x] === 0) {
        counts[y]++;
        counts[h + x]++;
      }
    }
  }
  const lines = [];
  for (let line = 0; line < w + h; line++) if (counts[line] > 0) lines.push(line);
  lines.sort((a, b) => counts[a] - counts[b] || a - b);
  let chosen = null;
  const limit = Math.min(lines.length, 18);
  for (let i = 0; i < limit; i++) {
    const line = lines[i];
    const placements = linePlacements(lineCells(puzzle, grid, line), lineClue(puzzle, line), 48);
    if (!placements) continue;
    if (placements.length === 0) return { line, placements };
    if (
      !chosen ||
      placements.length < chosen.placements.length ||
      (placements.length === chosen.placements.length && counts[line] < counts[chosen.line])
    ) {
      chosen = { line, placements };
      if (placements.length === 2) break;
    }
  }
  if (!chosen) return null;
  chosen.placements.sort((a, b) => placementScore(puzzle, chosen.line, b) - placementScore(puzzle, chosen.line, a));
  return chosen;
}

function assignLine(puzzle, grid, line, placement) {
  const { w, h } = puzzle;
  const seeds = [];
  if (line < h) {
    for (let x = 0; x < w; x++) {
      const idx = line * w + x;
      if (grid[idx] !== placement[x]) {
        grid[idx] = placement[x];
        seeds.push(h + x);
      }
    }
  } else {
    const x = line - h;
    for (let y = 0; y < h; y++) {
      const idx = y * w + x;
      if (grid[idx] !== placement[y]) {
        grid[idx] = placement[y];
        seeds.push(y);
      }
    }
  }
  return seeds;
}

function remember(grid) {
  const known = knownCount(grid);
  if (known > bestKnown) {
    bestKnown = known;
    best = grid.slice();
  }
  return known;
}

const MAXS = 192;
const ALP = new Float64Array((MAXN + 1) * MAXS);
const BET = new Float64Array((MAXN + 1) * MAXS);
const PBUF = new Float64Array(MAXN);
const MBUF = new Float64Array(MAXN);
const BEPS = 1e-6;

function buildAuto(clue) {
  const k = clue.length;
  const ids = new Map();
  const states = [];
  const add = (j, run) => {
    const key = j * 256 + run;
    if (!ids.has(key)) {
      ids.set(key, states.length);
      states.push([j, run]);
    }
    return ids.get(key);
  };
  for (let j = 0; j <= k; j++) {
    add(j, 0);
    if (j < k) for (let r = 1; r <= clue[j]; r++) add(j, r);
  }
  const ns = states.length;
  const t0 = new Int16Array(ns).fill(-1);
  const t1 = new Int16Array(ns).fill(-1);
  const acc = new Uint8Array(ns);
  states.forEach(([j, run], s) => {
    if (run === 0) t0[s] = ids.get(j * 256);
    else if (run === clue[j]) t0[s] = ids.get((j + 1) * 256);
    if (j < k && run < clue[j]) t1[s] = ids.get(j * 256 + run + 1);
    if ((j === k && run === 0) || (k > 0 && j === k - 1 && run === clue[k - 1])) acc[s] = 1;
  });
  return { ns, t0, t1, acc, start: ids.get(0) };
}

function lineMarginal(auto, p, n, out) {
  const { ns, t0, t1, acc, start } = auto;
  work += (n * ns) >> 4;
  if (work > workLimit) throw new Error('work budget');
  ALP.fill(0, 0, (n + 1) * ns);
  BET.fill(0, 0, (n + 1) * ns);
  ALP[start] = 1;
  for (let i = 0; i < n; i++) {
    const a = i * ns;
    const b = (i + 1) * ns;
    const q1 = p[i];
    const q0 = 1 - q1;
    for (let s = 0; s < ns; s++) {
      const v = ALP[a + s];
      if (!v) continue;
      if (t0[s] >= 0) ALP[b + t0[s]] += v * q0;
      if (t1[s] >= 0) ALP[b + t1[s]] += v * q1;
    }
    let sum = 0;
    for (let s = 0; s < ns; s++) sum += ALP[b + s];
    if (!sum) return false;
    for (let s = 0; s < ns; s++) ALP[b + s] /= sum;
  }
  for (let s = 0; s < ns; s++) BET[n * ns + s] = acc[s];
  for (let i = n - 1; i >= 0; i--) {
    const a = i * ns;
    const b = (i + 1) * ns;
    const q1 = p[i];
    const q0 = 1 - q1;
    for (let s = 0; s < ns; s++) {
      let v = 0;
      if (t0[s] >= 0) v += q0 * BET[b + t0[s]];
      if (t1[s] >= 0) v += q1 * BET[b + t1[s]];
      BET[a + s] = v;
    }
    let sum = 0;
    for (let s = 0; s < ns; s++) sum += BET[a + s];
    if (!sum) return false;
    for (let s = 0; s < ns; s++) BET[a + s] /= sum;
  }
  for (let i = 0; i < n; i++) {
    const a = i * ns;
    const b = (i + 1) * ns;
    const q1 = p[i];
    const q0 = 1 - q1;
    let m1 = 0;
    let m0 = 0;
    for (let s = 0; s < ns; s++) {
      const v = ALP[a + s];
      if (!v) continue;
      if (t1[s] >= 0) m1 += v * q1 * BET[b + t1[s]];
      if (t0[s] >= 0) m0 += v * q0 * BET[b + t0[s]];
    }
    const tot = m0 + m1;
    out[i] = tot ? m1 / tot : 0.5;
  }
  return true;
}

function clipP(p) {
  return p < BEPS ? BEPS : p > 1 - BEPS ? 1 - BEPS : p;
}

function runBP(puzzle, grid, autos, rMsg, cMsg, sweeps, belief) {
  const { w, h } = puzzle;
  for (let sweep = 0; sweep < sweeps; sweep++) {
    for (let y = 0; y < h; y++) {
      for (let x = 0; x < w; x++) {
        const idx = y * w + x;
        PBUF[x] = grid[idx] === 1 ? 1 - BEPS : grid[idx] === 2 ? BEPS : cMsg[idx];
      }
      if (!lineMarginal(autos[y], PBUF, w, MBUF)) return false;
      for (let x = 0; x < w; x++) {
        const idx = y * w + x;
        if (grid[idx] !== 0) continue;
        const a = MBUF[x] / PBUF[x];
        const b = (1 - MBUF[x]) / (1 - PBUF[x]);
        rMsg[idx] = clipP(rMsg[idx] * 0.5 + clipP(a / (a + b)) * 0.5);
      }
    }
    for (let x = 0; x < w; x++) {
      for (let y = 0; y < h; y++) {
        const idx = y * w + x;
        PBUF[y] = grid[idx] === 1 ? 1 - BEPS : grid[idx] === 2 ? BEPS : rMsg[idx];
      }
      if (!lineMarginal(autos[h + x], PBUF, h, MBUF)) return false;
      for (let y = 0; y < h; y++) {
        const idx = y * w + x;
        if (grid[idx] !== 0) continue;
        const a = MBUF[y] / PBUF[y];
        const b = (1 - MBUF[y]) / (1 - PBUF[y]);
        cMsg[idx] = clipP(cMsg[idx] * 0.5 + clipP(a / (a + b)) * 0.5);
      }
    }
  }
  for (let i = 0; i < grid.length; i++) {
    if (grid[i] === 1) belief[i] = 1;
    else if (grid[i] === 2) belief[i] = 0;
    else {
      const o = (rMsg[i] / (1 - rMsg[i])) * (cMsg[i] / (1 - cMsg[i]));
      belief[i] = o / (1 + o);
    }
  }
  return true;
}

function bpSearch(puzzle, grid, seed, depth, state) {
  if (++state.nodes > state.maxNodes) return null;
  if (!propagate(puzzle, grid, seed)) return null;
  const known = remember(grid);
  if (known === grid.length) return valid(puzzle, grid) ? grid : null;
  if (grid.length - known <= 100) return search(puzzle, grid, null, depth);
  if (!runBP(puzzle, grid, state.autos, state.rMsg, state.cMsg, depth === 0 ? 8 : 1, state.belief)) return null;
  let cell = -1;
  let bestConf = -1;
  for (let i = 0; i < grid.length; i++) {
    if (grid[i] !== 0) continue;
    const conf = Math.abs(state.belief[i] - 0.5);
    if (conf > bestConf) {
      bestConf = conf;
      cell = i;
    }
  }
  if (cell < 0) return valid(puzzle, grid) ? grid : null;
  const y = Math.floor(cell / puzzle.w);
  const x = cell % puzzle.w;
  const first = state.belief[cell] > 0.5 ? 1 : 2;
  for (const v of [first, first === 1 ? 2 : 1]) {
    const next = grid.slice();
    next[cell] = v;
    const child = {
      nodes: state.nodes,
      maxNodes: state.maxNodes,
      autos: state.autos,
      rMsg: state.rMsg.slice(),
      cMsg: state.cMsg.slice(),
      belief: state.belief,
    };
    const solved = bpSearch(puzzle, next, [y, puzzle.h + x], depth + 1, child);
    state.nodes = child.nodes;
    if (solved) return solved;
    if (state.nodes > state.maxNodes) return null;
  }
  return null;
}

function search(puzzle, grid, seed = null, depth = 0) {
  if (!propagate(puzzle, grid, seed)) return null;
  work += (puzzle.w * puzzle.h) >> 1;
  if (work > workLimit) throw new Error('work budget');
  let known = remember(grid);
  if (known === grid.length) return valid(puzzle, grid) ? grid : null;
  if (depth === 0 || (depth <= 3 && known < grid.length * 0.98)) {
    if (!probe(puzzle, grid, depth === 0 ? 36 : 12)) return null;
    known = remember(grid);
    if (known === grid.length) return valid(puzzle, grid) ? grid : null;
  }
  const branch = chooseLineBranch(puzzle, grid);
  if (branch) {
    if (branch.placements.length === 0) return null;
    for (const placement of branch.placements) {
      const next = grid.slice();
      const seeds = assignLine(puzzle, next, branch.line, placement);
      const solved = search(puzzle, next, seeds, depth + 1);
      if (solved) return solved;
    }
    return null;
  }
  const choice = chooseCell(puzzle, grid);
  if (!choice) return valid(puzzle, grid) ? grid : null;
  const y = Math.floor(choice.idx / puzzle.w);
  const x = choice.idx % puzzle.w;
  for (const value of choice.values) {
    const next = grid.slice();
    next[choice.idx] = value;
    const solved = search(puzzle, next, [y, puzzle.h + x], depth + 1);
    if (solved) return solved;
  }
  return null;
}

function workBudgetFor(puzzle) {
  const area = puzzle.w * puzzle.h;
  const side = Math.max(puzzle.w, puzzle.h);
  const cap = side <= 30 ? 16000000 : side <= 50 ? 90000000 : 170000000;
  return Math.min(cap, 42000 * area);
}

function solve(puzzle) {
  work = 0;
  workLimit = workBudgetFor(puzzle);
  best = null;
  bestKnown = -1;
  try {
    const area = puzzle.w * puzzle.h;
    const grid = new Uint8Array(area);
    if (!propagate(puzzle, grid)) return new Uint8Array(area).fill(2);
    const known = remember(grid);
    if (known === area) return valid(puzzle, grid) ? grid : new Uint8Array(area).fill(2);
    if (area >= 1200 && known < area * 0.6) {
      const autos = [...puzzle.rows, ...puzzle.cols].map(buildAuto);
      const state = {
        nodes: 0,
        maxNodes: area > 3500 ? 2200 : 900,
        autos,
        rMsg: new Float64Array(area).fill(0.5),
        cMsg: new Float64Array(area).fill(0.5),
        belief: new Float64Array(area).fill(0.5),
      };
      const solved = bpSearch(puzzle, grid, null, 0, state);
      if (solved) return solved;
      return best || new Uint8Array(area).fill(2);
    }
    return search(puzzle, grid, null) || best || new Uint8Array(area).fill(2);
  } catch {
    return best || new Uint8Array(puzzle.w * puzzle.h).fill(2);
  }
}

function gridText(puzzle, grid) {
  const lines = [];
  for (let y = 0; y < puzzle.h; y++) {
    let line = '';
    for (let x = 0; x < puzzle.w; x++) line += grid[y * puzzle.w + x] === 1 ? '#' : '.';
    lines.push(line);
  }
  return lines.join('\n') + '\n';
}

for (const id of IDS) {
  let puzzle = null;
  let grid = null;
  try {
    puzzle = parsePuzzle(readFileSync(`${INPUT_ROOT}/${id}/puzzle.txt`, 'utf8'));
    grid = solve(puzzle);
  } catch {
    if (puzzle) grid = new Uint8Array(puzzle.w * puzzle.h).fill(2);
  }
  if (puzzle && grid) {
    mkdirSync(`${OUTPUT_ROOT}/${id}`, { recursive: true });
    writeFileSync(`${OUTPUT_ROOT}/${id}/solution.txt`, gridText(puzzle, grid));
  }
}
