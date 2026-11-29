// Enumerate vertices from the halfspaces in Primitive6D/Witnesses.lean and
// IvanovSixBridge/Cube.lean, then compare the complete sets with the two certificates
// or the cube's sign vectors and compute the affine dimensions of its row faces.
// BigInt arithmetic only. No Lean theorem reads this script or its output, and it
// needs no Lean: the certificates are the files of this repository.
//   node bridge/checks/facet-rank.mjs
import { readFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const certificates = join(dirname(fileURLToPath(import.meta.url)), '../../certificates');
function cert(name) {
  try {
    return JSON.parse(readFileSync(join(certificates, name), 'utf8'));
  } catch (cause) {
    throw new Error(`cannot read vertex certificate ${name}`, { cause });
  }
}

const unit = (i, s) => Array.from({ length: 6 }, (_, j) => (j === i ? s : 0n));
const lower = Array.from({ length: 6 }, (_, i) => [unit(i, -1n), 0n]);
const row = (a, c) => [a.map(BigInt), BigInt(c)];

const systems = {
  'ten rows, 44 vertices': {
    rows: [...lower, row([1, 1, 1, 0, 0, 0], 10), row([2, 1, 0, 1, 0, 0], 11),
      row([3, 1, 0, 0, 1, 0], 13), row([4, 1, 0, 0, 0, 1], 16)],
    vertices: cert('ten-sharp.json').vertices, expect: [10, 44],
  },
  'eleven rows, 48 vertices': {
    rows: [...lower, row([1, 1, 0, 0, 0, 0], 1), row([0, 0, 1, 0, 0, 0], 2),
      row([0, 0, 0, 1, 0, 0], 2), row([0, 0, 0, 0, 1, 0], 2), row([0, 0, 0, 0, 0, 1], 2)],
    vertices: cert('sharp-example.json').vertices, expect: [11, 48],
  },
  'cube, twelve rows, 64 vertices': {
    rows: [...Array.from({ length: 6 }, (_, i) => [unit(i, 1n), 1n]),
      ...Array.from({ length: 6 }, (_, i) => [unit(i, -1n), 1n])],
    vertices: Array.from({ length: 64 }, (_, k) =>
      Array.from({ length: 6 }, (_, j) => ((k >> j) & 1 ? '1' : '-1'))),
    expect: [12, 64],
  },
};

const dot = (a, p) => a.reduce((s, x, i) => s + x * p[i], 0n);

// Bareiss elimination: each division is exact, including after a row exchange.
function det(input) {
  const m = input.map(row => [...row]);
  let previous = 1n, sign = 1n;
  for (let i = 0; i < 5; i++) {
    const k = m.findIndex((r, j) => j >= i && r[i] !== 0n);
    if (k < 0) return 0n;
    if (i !== k) { [m[k], m[i]] = [m[i], m[k]]; sign = -sign; }
    const pivot = m[i][i];
    for (let h = i + 1; h < 6; h++) for (let j = i + 1; j < 6; j++) {
      const t = m[h][j] * pivot - m[h][i] * m[i][j];
      if (t % previous) throw new Error('inexact determinant division');
      m[h][j] = t / previous;
    }
    previous = pivot;
  }
  return sign * m[5][5];
}

// In dimension six every vertex has six linearly independent active normals.
// Cramer's rule solves each such subsystem; test feasibility before dividing.
function enumerate(rows) {
  const keys = new Set();
  function visit(idx, chosen) {
    if (chosen.length < 6) {
      for (let i = idx; i <= rows.length - (6 - chosen.length); i++) visit(i + 1, [...chosen, rows[i]]);
      return;
    }
    const a = chosen.map(([r]) => r), b = chosen.map(([, c]) => c);
    let den = det(a);
    if (!den) return;
    let x = a[0].map((_, col) => det(a.map((r, i) => r.map((v, j) => j === col ? b[i] : v))));
    if (den < 0n) { den = -den; x = x.map(v => -v); }
    if (!rows.every(([r, c]) => dot(r, x) <= c * den)) return;
    if (x.some(v => v % den)) throw new Error('unexpected fractional vertex of these integer witnesses');
    keys.add(x.map(v => v / den).join(','));
  }
  visit(0, []);
  return keys;
}

// Rank of integer vectors by fraction-free elimination.
function rank(vectors) {
  const m = vectors.map((v) => [...v]);
  let r = 0;
  for (let c = 0; c < 6 && r < m.length; c++) {
    const p = m.findIndex((v, k) => k >= r && v[c] !== 0n);
    if (p < 0) continue;
    [m[r], m[p]] = [m[p], m[r]];
    for (let k = r + 1; k < m.length; k++) {
      const [f, g] = [m[k][c], m[r][c]];
      if (f !== 0n) m[k] = m[k].map((x, j) => x * g - f * m[r][j]);
    }
    r++;
  }
  return r;
}

let ok = true;
const report = {};
for (const [name, { rows, vertices, expect }] of Object.entries(systems)) {
  const pts = vertices.map((v) => v.map((s) => {
    if (!/^-?\d+$/.test(s)) throw new Error(`non-integer coordinate ${s}`);
    return BigInt(s);
  }));
  const keys = new Set(pts.map((p) => p.join(',')));
  const found = enumerate(rows), distinct = found.size;
  const sameSet = distinct === keys.size && [...found].every(k => keys.has(k));
  const feasible = pts.every((p) => rows.every(([a, c]) => dot(a, p) <= c));
  // The vertices on a row hyperplane span it exactly when their affine rank is five.
  const dims = rows.map(([a, c]) => {
    const tight = pts.filter((p) => dot(a, p) === c);
    return tight.length ? rank(tight.slice(1).map((p) => p.map((x, j) => x - tight[0][j]))) : -1;
  });
  const tightSets = new Set(rows.map(([a, c]) =>
    pts.map((p) => (dot(a, p) === c ? '1' : '0')).join('')));
  const facets = dims.filter((d) => d === 5).length;
  const whole = rank(pts.slice(1).map((p) => p.map((x, j) => x - pts[0][j])));
  report[name] = { rows: rows.length, vertices: distinct, matchesFullVertexList: sameSet, feasible, dimension: whole,
    rowFaceDimensions: dims, facetsOfDimensionFive: facets, distinctRowFaces: tightSets.size };
  ok &&= sameSet && feasible && whole === 6 && facets === expect[0] && tightSets.size === expect[0]
    && rows.length === expect[0] && distinct === expect[1] && pts.length === expect[1];
}
console.log(JSON.stringify(report, null, 1));
if (!ok) { console.error('MISMATCH'); process.exit(1); }
