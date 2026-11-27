// A fast drop-in replacement for makefun-diff 1.0.0's diffPatch.
//
// The output contract is exactly makefun-diff's: lines are cut after every
// "\n" (a "\r" belongs to its line; a trailing line without "\n" is a line of
// its own), the common line prefix and then the common line suffix are kept,
// and between them the edit script is the one Myers's greedy search finds
// when it keeps, on each diagonal, the path reaching furthest into the old
// text and prefers the deletion on a tie. The patch rendering (header,
// hunks with 3 lines of context, "%" after a line that ends its text
// without a newline) is makefun-diff's as well.
//
// Where this implementation differs from the reference is only in how the
// search is carried out: lines are hashed to integer ids once, the search
// runs on typed arrays (one furthest-x row per edit distance, kept for the
// walk back), and the script is recovered by replaying the search's own
// choice rule backwards from the far corner. No path objects, no linked
// lists, no per-step allocation in the hot loop.

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;
const KEEP = 0;
const DELETE = 1;
const INSERT = 2;
const OPS = ['=', '-', '+'];

/** A text's lines, each with its "\n" except a last line that has none. */
function tokenize(text) {
  if (text === '') return [];
  const parts = text.split('\n');
  const last = parts.length - 1;
  if (parts[last] === '') {
    // The text ends with "\n": every part but the empty tail is a line.
    for (let i = 0; i < last; i++) parts[i] += '\n';
    parts.length = last;
    return parts;
  }
  for (let i = 0; i < last; i++) parts[i] += '\n';
  return parts;
}

/** Integer ids for a token array, shared across both texts of one case. */
function idsFor(a, b, map) {
  const ai = new Int32Array(a.length);
  const bi = new Int32Array(b.length);
  let next = 0;
  for (let i = 0; i < a.length; i++) {
    const t = a[i];
    let id = map.get(t);
    if (id === undefined) { id = next++; map.set(t, id); }
    ai[i] = id;
  }
  for (let i = 0; i < b.length; i++) {
    const t = b[i];
    let id = map.get(t);
    if (id === undefined) { id = next++; map.set(t, id); }
    bi[i] = id;
  }
  return [ai, bi];
}

/**
 * The edit runs of A into B (arrays of line ids), by the reference search:
 * furthest old position per diagonal, deletion preferred on ties, no move
 * past either end, and every run of equal lines followed to its end.
 * Returns a flat list of [kind, count] pairs in order.
 */
function editRuns(A, B) {
  const n = A.length;
  const m = B.length;
  if (n === 0) return m === 0 ? [] : [[INSERT, m]];
  if (m === 0) return [[DELETE, n]];

  // snaps[d] holds, for diagonals k = -d, -d + 2, ..., d at index (k + d) / 2,
  // the furthest old position (last old line consumed, -1 for none).
  const snaps = [];
  let prev = new Int32Array(1);
  let x = -1;
  let y = -1;
  while (x + 1 < n && y + 1 < m && A[x + 1] === B[y + 1]) { x++; y++; }
  prev[0] = x;
  snaps.push(prev);
  if (x + 1 >= n && y + 1 >= m) return x >= 0 ? [[KEEP, x + 1]] : [];

  let D = -1;
  outer:
  for (let d = 1; d <= n + m; d++) {
    const cur = new Int32Array(d + 1);
    for (let k = -d; k <= d; k += 2) {
      const ci = (k + d) / 2;
      // The deletion extends diagonal k - 1 of the previous row, the
      // insertion diagonal k + 1; either is absent at the row's edges.
      const hasDel = k > -d;
      const hasIns = k < d;
      const delFrom = hasDel ? prev[(k - 1 + d - 1) / 2] : 0;
      const insFrom = hasIns ? prev[(k + 1 + d - 1) / 2] : 0;
      const canDel = hasDel && delFrom >= -1 && delFrom + 1 < n;
      const canIns = hasIns && insFrom >= -1 && insFrom - k < m;
      let oldPos;
      if (canDel && (!canIns || delFrom + 1 >= insFrom)) {
        oldPos = delFrom + 1;
      } else if (canIns) {
        oldPos = insFrom;
      } else {
        cur[ci] = -2; // no candidate reaches this diagonal
        continue;
      }
      let newPos = oldPos - k;
      while (oldPos + 1 < n && newPos + 1 < m && A[oldPos + 1] === B[newPos + 1]) {
        oldPos++;
        newPos++;
      }
      cur[ci] = oldPos;
      if (oldPos + 1 >= n && newPos + 1 >= m) { D = d; snaps.push(cur); break outer; }
    }
    snaps.push(cur);
    prev = cur;
  }
  if (D < 0) throw new Error('diff: the search ended without reaching both ends');

  // Walk back from the far corner, replaying the same choice rule on the
  // stored rows, and collect the runs in reverse.
  const rev = [];
  const pushRev = (kind, count) => {
    if (count <= 0) return;
    const last = rev[rev.length - 1];
    if (last !== undefined && last[0] === kind) last[1] += count;
    else rev.push([kind, count]);
  };
  let ox = n - 1;
  let oy = m - 1;
  for (let d = D; d >= 1; d--) {
    const k = ox - oy;
    const prow = snaps[d - 1];
    const hasDel = k > -d;
    const hasIns = k < d;
    const delFrom = hasDel ? prow[(k - 1 + d - 1) / 2] : 0;
    const insFrom = hasIns ? prow[(k + 1 + d - 1) / 2] : 0;
    const canDel = hasDel && delFrom >= -1 && delFrom + 1 < n;
    const canIns = hasIns && insFrom >= -1 && insFrom - k < m;
    if (canDel && (!canIns || delFrom + 1 >= insFrom)) {
      // The step was a deletion from (delFrom, delFrom - (k - 1)).
      const moveOld = delFrom + 1;
      pushRev(KEEP, ox - moveOld);
      pushRev(DELETE, 1);
      ox = delFrom;
      oy = delFrom - (k - 1);
    } else {
      // The step was an insertion from (insFrom, insFrom - (k + 1)).
      const moveOld = insFrom;
      pushRev(KEEP, ox - moveOld);
      pushRev(INSERT, 1);
      ox = insFrom;
      oy = insFrom - (k + 1);
    }
  }
  pushRev(KEEP, ox + 1);
  rev.reverse();
  return rev;
}

/** A line as the patch writes it, with "%" after one that has no newline. */
function written(op, line, out) {
  if (line.charCodeAt(line.length - 1) === 10) out.push(op + line);
  else out.push(op + line + '\n%\n');
}

/** makefun-diff's patch of input.old into input.new. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('diff: the input is { old, new }, two strings');
  }
  const a = tokenize(input.old);
  const b = tokenize(input.new);
  const n = a.length;
  const m = b.length;

  const map = new Map();
  const [ai, bi] = idsFor(a, b, map);

  let prefix = 0;
  while (prefix < n && prefix < m && ai[prefix] === bi[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && ai[n - 1 - suffix] === bi[m - 1 - suffix]) suffix++;

  if (prefix === n && prefix === m) {
    return `${FORMAT} old=${n} new=${m} hunks=0 deleted=0 inserted=0\n`;
  }

  const mid = editRuns(ai.subarray(prefix, n - suffix), bi.subarray(prefix, m - suffix));
  const runs = [];
  const pushRun = (kind, count) => {
    if (count <= 0) return;
    const last = runs[runs.length - 1];
    if (last !== undefined && last[0] === kind) last[1] += count;
    else runs.push([kind, count]);
  };
  pushRun(KEEP, prefix);
  for (const [kind, count] of mid) pushRun(kind, count);
  pushRun(KEEP, suffix);

  // Change runs: stretches of deletions/insertions between kept lines.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const [kind, count] of runs) {
    if (kind === KEEP) { o += count; p += count; continue; }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (kind === DELETE) { c.dels += count; o += count; deleted += count; }
    else { c.ins += count; p += count; inserted += count; }
  }

  // Hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prevC = h !== undefined ? h[h.length - 1] : undefined;
    if (prevC !== undefined && c.o - (prevC.o + prevC.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }

  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) written('=', a[at], out);
      for (let i = 0; i < c.dels; i++) written('-', a[c.o + i], out);
      for (let i = 0; i < c.ins; i++) written('+', b[c.p + i], out);
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) written('=', a[at], out);
  }
  return out.join('');
}
