// Rubik's Cube solver entry (plain JavaScript in a .ts file, Node, no deps).
// Everything is deterministic: search budgets count visited nodes, never
// wall-clock time, so repeated runs produce identical output files.
// Method: a Kociemba-style two-phase search first secures a valid solution
// for every cube. Six variants per cube (three axis relabellings, each on
// the cube and on its inverse) feed resumable sessions in an embedded
// WebAssembly core (built from solver.c in this repo) that enumerates
// phase-1 endpoints by increasing phase-2 lower bound and closes them with
// pattern-database guided IDA* plus a meet-in-the-middle tail table.
// Improvement rounds then spend a fixed node pool where the remaining gap
// to the lower bound looks most promising, finishing with deep dives.
// If the WASM module cannot load or throws, a pure-JavaScript engine with
// the same two-phase design takes over; its tables are built only then.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { gunzipSync } from 'node:zlib';

const FACES = 'URFDLB';
// Corners URF UFL ULB UBR DFR DLF DBL DRB; edges UR UF UL UB DR DF DL DB FR FL BL BR.
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
// Quarter turns U R F D L B as cubie transforms (new.cp[to] = old.cp[cp[to]]).
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];
function composeT(a, b) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = a.cp[b.cp[i]]; co[i] = (a.co[b.cp[i]] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = a.ep[b.ep[i]]; eo[i] = (a.eo[b.ep[i]] + b.eo[i]) % 2; }
  return { cp, co, ep, eo };
}
const IDT = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
const MOVES = [];
for (let f = 0; f < 6; f++) {
  let t = IDT;
  for (let p = 0; p < 3; p++) { t = composeT(t, BASIC[f]); MOVES.push(t); }
}
function solvedCube() { return { cp: IDT.cp.slice(), co: IDT.co.slice(), ep: IDT.ep.slice(), eo: IDT.eo.slice() }; }
function applyT(c, t) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = c.cp[t.cp[i]]; co[i] = (c.co[t.cp[i]] + t.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = c.ep[t.ep[i]]; eo[i] = (c.eo[t.ep[i]] + t.eo[i]) % 2; }
  return { cp, co, ep, eo };
}
function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}
function fromFacelets(s) {
  if (!/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = solvedCube();
  const seenC = new Set(), seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const a = s[CORNER_FACELET[i][ori]], b = s[CORNER_FACELET[i][(ori + 1) % 3]], d = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === a && cc[1] === b && cc[2] === d);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j); c.cp[i] = j; c.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b), o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j); c.ep[i] = j; c.eo[i] = o;
  }
  return c;
}
function invertCube(c) {
  const r = solvedCube();
  for (let i = 0; i < 8; i++) { r.cp[c.cp[i]] = i; r.co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { r.ep[c.ep[i]] = i; r.eo[c.ep[i]] = c.eo[i]; }
  return r;
}
const INV_POW = [2, 1, 0];
function invMove(m) { return ((m / 3) | 0) * 3 + INV_POW[m % 3]; }
function invertSeq(seq) { return seq.slice().reverse().map(invMove); }
function verify(cube, seq) {
  let c = cube;
  for (const m of seq) c = applyT(c, MOVES[m]);
  return isSolved(c);
}
function simplify(seq) {
  let a = seq.slice();
  const q = (m) => [1, 2, 3][m % 3];
  const mk = (f, v) => f * 3 + (v === 1 ? 0 : v === 2 ? 1 : 2);
  let changed = true;
  while (changed) {
    changed = false;
    const out = [];
    for (const m of a) {
      const f = (m / 3) | 0;
      if (out.length && ((out[out.length - 1] / 3) | 0) === f) {
        const v = (q(out.pop()) + q(m)) % 4;
        if (v !== 0) out.push(mk(f, v));
        changed = true;
      } else out.push(m);
    }
    a = out;
    for (let i = 0; i + 2 < a.length; i++) {
      const f0 = (a[i] / 3) | 0, f1 = (a[i + 1] / 3) | 0, f2 = (a[i + 2] / 3) | 0;
      if (f0 === f2 && f1 !== f0 && f1 % 3 === f0 % 3) {
        const v = (q(a[i]) + q(a[i + 2])) % 4;
        const mid = a[i + 1];
        a.splice(i, 3, ...(v === 0 ? [mid] : [mk(f0, v), mid]));
        changed = true;
        break;
      }
    }
  }
  return a;
}
const CNK = [];
for (let n = 0; n <= 12; n++) { CNK.push(new Array(13).fill(0)); for (let k = 0; k <= n; k++) CNK[n][k] = k === 0 || k === n ? 1 : CNK[n - 1][k - 1] + CNK[n - 1][k]; }
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320, 362880, 3628800, 39916800, 479001600];
const POP = new Uint8Array(4096);
for (let i = 1; i < 4096; i++) POP[i] = POP[i >> 1] + (i & 1);

// ---- Axis variants (rotations only, no mirror) ------------------------------
function faceletCoord(face, r, c) {
  switch (face) {
    case 0: return [c - 1, 1, r - 1, 0, 1, 0];
    case 1: return [1, 1 - r, 1 - c, 1, 0, 0];
    case 2: return [c - 1, 1 - r, 1, 0, 0, 1];
    case 3: return [c - 1, -1, 1 - r, 0, -1, 0];
    case 4: return [-1, 1 - r, c - 1, -1, 0, 0];
    default: return [1 - c, 1 - r, -1, 0, 0, -1];
  }
}
const COORD_INDEX = new Map();
for (let f = 0; f < 6; f++) for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) COORD_INDEX.set(faceletCoord(f, r, c).join(','), f * 9 + r * 3 + c);
function rotationPerm(rot) {
  const perm = new Array(54);
  for (let f = 0; f < 6; f++) for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
    const [x, y, z, nx, ny, nz] = faceletCoord(f, r, c);
    const t = rot === 1 ? [y, -x, z, ny, -nx, nz] : [x, z, -y, nx, nz, -ny];
    perm[f * 9 + r * 3 + c] = COORD_INDEX.get(t.join(','));
  }
  return perm;
}
const ROTATIONS = [
  { perm: null, rename: [0, 1, 2, 3, 4, 5] },
  { perm: rotationPerm(1), rename: [1, 3, 2, 4, 0, 5] },
  { perm: rotationPerm(2), rename: [5, 1, 0, 2, 4, 3] },
];
function variantFacelets(s, rot) {
  if (rot === 0) return s;
  const { perm, rename } = ROTATIONS[rot];
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[perm[i]] = FACES[rename[FACES.indexOf(s[i])]];
  return out.join('');
}
function unmapMoves(seq, rot, useInverseRename) {
  const { rename } = ROTATIONS[rot];
  const inv = new Array(6);
  for (let i = 0; i < 6; i++) inv[rename[i]] = i;
  const map = useInverseRename ? inv : rename;
  return seq.map((m) => map[(m / 3) | 0] * 3 + (m % 3));
}
function convertSolution(seq, variant, orig) {
  const s = variant.inverse ? invertSeq(seq) : seq.slice();
  for (const useInv of [false, true]) {
    const cand = simplify(unmapMoves(s, variant.axis, useInv));
    if (verify(orig, cand)) return cand;
  }
  return null;
}
// ---- Embedded WASM core ------------------------------------------------------
// solver.wasm built from solver.c (see README), gzip-9 then base64.
const WASM_B64 = "H4sICPenFGsCA3NvbHZlci53YXNtAORba3BcRXbu+xqNNBo8BmMEMtD3MozH2rHWu+uV2TG7yxVrG2O9/OD9Mg8BvpJsyxYqloc0NgbkB6AsDnE2bOIfVMGPrYp4k4UfYuNknUftKlVUID+Scp7LJlStU8sPfqTK+c7pvnfuSCNLGkOWJFDy6XP6nNtf9+0+53T3HXH33gFDCGHcld5ujo4ao9utUSY2yKjYLlAUgoViu0EVdaPqPxRNEjaMRv8JZYWaei0Z0U8cEdayZsMwLct2EnVJS4h60dCQMgxLJEWjbdqOsdswTcc2xE/XJBrQkH/83Sf/wUjV7U4lBnoHdu35vimcB3qHNu4UVgK0+6EhYds7du4YEk5yYMfQwNYdj/SKhrq9u/qHe7f1iFTi3ofu6e1oF0vqhna39z6wY6e4sHFo9w2777t7qLe9d++QWJoY2r11qHe3uCiF512766GdQ7179oqL6+sM4Rsp47yGj561mt8ExFHzGmmuSwtp+nWDruUL1yaJn9zIsocHXYdk1jVSSDvwTGkUBSsHYSkRlZyoZEclKyqZUcnQJUfafjLw7A1pkUpJi1BQI66J1syysmtKyx8NPIvVROodw7BjsK04bFvBfmwmbCKJlUJEEBL4J+JN4s0ybxFvhTwBtSuBGgxU4aVmbGnGHo4am4hdifyDpJEm5IZvAicBTguLWOjY1BHHN9wEK4wEvkV9sakvNomhmJA0QtbiEv4Twr98OKhB4CbooWiQQKEtZx2DSFRTdAiZo9BjQEYDHyqZ/aSCEUj0eehJd1o0mlDgN1GnBj/Jr8Kt584Zw9Lsdxv0O6rnt9wQuKn4C6I34zYCRIo4Jxr3RiL0prxG0kjLRmACd57WOE+mlYZZoWFW0bBirTjETWslGX/JAFoXzceErHMdGiIyt2GeAH5ujuwapR2CrBgxvLNF0bvGg8zAbYQsQ3LrGpM6nsHABPFRH72eVReRnEcsoUaMSgAA6Ao2uunIBuJsjcJW3eTBSZMG+s1z0EtpjZQ8T2mYFRpmFQ0r1opN3LRWkugtvbSKoVJj1BiCgrGtIM54E9MGSi4iyaIUbGmMZIZQZ6SxQVeOEvf/cQapGRItuHBe0NJbFC69VCqVFP744dKHBheeocIL+wwzGDVHruBp5R83+jyR5bJ5jS9WivGxTz80aFb5cLLMYCTpz+QFe5wkgW+0mdCP/0++bRM5P/8lVpEmVGBmNRqpstDwTz9NhbwpPBvcJyEXkLbhWpB9LNbzc14JTT6NTCwMGLcM6Ys0CegtE9Q28+RBKMHZoObHoeFnkaEjLd0CtTplrE8boBOh4n/FWnCiFg6YqgVLtfDOIWrBohbeCA1LY+XeWLE+vGOuT5tEQ8UDY9X68IlZ0YdXDlMLNrXwXmg4Nla9D8et9WlqaTJUPDJWrQ8fWBV9OHaEWnCohROh4fgsfRiz16eppZOh4tGqfXjP3qCmS5s59gw9PUFP/+vQ6FhopJ5NMwAGjppfU8/w/CLbybBYFKfKxY/LxdPlYunZqDheLh4rF49TUQp/GS0agUQCIzxBMgQh4WcCzgqSFJrbxRpaXopQyuELtd6o1IaSaC/tHzs2eXzfE3WkIvxUUTSDHFyyVlyM2n0Hjhyfmnz/ieQasRhLN+k39mP5/ccYFlRQEMKD26qXFnkvODz0/t/jNSlV08g1v4rXpFXNeVzzcbxmkarJcM0v4zWLVc35XPNv8ZoLVM0SrvnXeM2FqmYp1/xLvOYiVdPENf8cr7lY1VzCNf8Ur2lWNcu45h/jNZeqmsu45lS85nJVIxESkr415Jn+01G1E7gupU/+U5HIC9wrWPRkJMoG7pUsOhCJcoG7nEVPRKJ84K5g0f5I1BK4X2HRvkhUCNyVLCpFotbA/SpAv3tQC9xV4H4ScV8D9ycR93Va9BH3DXBvR9xqcG9F3DfBvRlxbeRVIm4NuNcj7ipwr0Xct8C9GnFFcmMRtxbA3w6Bu1eDeyvivg3uzYj7Drg3Iu674F6POPLlr0WcD+7ViGsHNxFx1yLw4B19DwTvZR0I3sV6EIz/BhCM+XUgGOeNIBjb60Ewnpt0PLmQHuLIC4h4cjGRrFxEJCfTRPIyRaRF1hMpSIq7bqvkYNwhG4h0ysuprkteSqRbNhPpkRcT2SwvImLIDGlukSuJ2yq/QmSbXEHkBrmcyI3ySiI3ySuI3CxdIrfITWR3q7yeyG1yI5Hb5XVE7pAbiNwp1xO5S64jsl1+j8jd8jIi98hlRO6VlxC5TzYR6ZVLidwvlxB5QJ5P5EH5VWpvB5aCjNKpHfJaJPq7iBHywaK4COSBolgKcn9RXAjSWxRLQO4rigtA7i2K80HuKcIRCXl3UcDXye1FQdn7XUXhgNxZFDbIHUVhgdxeFLRLua0o4CvlraqhW+TVqtVFYG6W31bMeWBukt9RTBrMjfK7imkEc4O8RjGUlmyTvmIawGyV7Yqph8tsCrytcgs348vA24JcZU3gm9xDbA4CDzBWCPbEBvyvtCMmE0hLM0Jullcpq8vB9MhvKeYyMN2yqJhLwXTJtYpZBqaTnbbsKIpLaAYW4boN4JFbo6cW5CqlvpwmrPyaYnI0ieXXFXMlTWz5DcVkabLL1Yq5ghaA/KZiPFoUsk0xLtqRgdyi2zH9PHac/meC8kBZh0KAkJSkpDPpc85M2ZbKxEqHsczCTIwZFJGofYhoOU5symdCiS/nZsyp+OyPDLomwrPlG4O86534eb3eVvpTXGQnN/XqMIIy6qje5dRGPYQM91C4tjlaUl6FdAZvSNdzCsJYrlOYrZRKE6XVZpaOUiBW2JwZ2OwQmx1iGy9F2Ca4iOEz/dNnCBvqqN61Y9hsjc0hbPZMbM40bHaIzW4zj8SweTOwOSE2J8Q29UK4HfdPcxHvGTB/9TiwoY7qXSeGzdHYPMLWMxObNw1bT4itp808sEBs48deNaKBU2VGd/qXPx+hoYOIdWYHaMwN0MA/kjLHoyqlOoqNSBfktGWpyI0eRmXJXCvGoNV+aOka8QNSRw71Q6ZrxR9Sxf6nxl85dWrfgfo14hB5HeyVdqJxa7dnFsU+lgCA1Y89DCa90qjfSfVeUexXfDPz2aJ4QvF/I1iQK4oDSvAbgwX5onhSCf7OYUFLUTxFAuoxAhaCFQIVghQClH/GGCQVtL2XOtxcFE8bOmcMdz+Clquk3kyJIPMUb7wod5GiIO4EZqJ3BLpwe1i4LSzcGhZuCQs364wYYdLgkzG4hpPKNVgoYOGp/ajjH16sfYPFOIQam+nDj0HepwedhoZS1eeJPj3+0hRkz7FJ6cD4ROn9/Yk16CCdL/gNw+i1MVjkFwS+fhgwiP+R4pPDnsP8i4qvG/Y85v9A8YlhL8v8DxXvDHs55n9f8fawl2f+mOKtYa+F+d9TvDnsFZh/QfHGsNfK/O9qftCD3z6q5kZHQANu8IvL8ktsDZBY4A3iPbLVH83ntdn6te1Cxkl00HeGWLDTN1VhDwpE90KDBQ/5BguGQ42hwLdVaXdU6ud/B6A6+6u1+dXS8R9ereWXMurV5k3eIyPX6aINSzfwwrjAsRIpD4VPpDy8e+mUPW4Ovcuid11q69JdZbeCKUGVJWzCDqoBMdX5qTqFpJ12wDu91YFnA6ZFu7RsB2HMShtMHx86Yioqc4vjCZugkkMALD1Y2tJhMwdu5dhowKYe72vHI1N96MmmjjLNwxQmbOrJfGSa90fR8kdjoSktArIhU49NYQgDNiygjxZiuiIdinQqQv23kooInj82rVj629jsEW4D1CMQG5vpvfLBBiuycFOzRyasuIkMtDHKdGxMD8ESldZ0YxZuokpDsqI2NioVqdqiJ0dCWuF02EoOH/N3AyZfkT2qX+8n4ZWo2XXYp0PB9shJHdT+DLp8lL2OTri4Psn1hyrr0Y91ur6R6w9Xr+9kAKg/Mqv9Eq5/pnp9R2j/7Kz2y7j+uer1raH9+Kz2Wa7/ner1hdD+B7F6VUu2hWbyjNpP2JGPsCt8RAviABbzdni/uus9s5nyMhLc7ScRG32sIkk1eCd4ff4H0TkH5qqRUqr3sCovOKU1drCK1r3Ttd6rpnXfdK3T1bR6p2u9dKiK1v3TtT6qpvXAdK0jh6toPThda7Ka1o7pWp9W0wqma71ypIpWX6gFhVOVCsjP6VZJZa555WVt8rLa9+bY9+ZkllrI+r+2Qt/L6Q35V/itOk5wspzg0FQ4De/RhPIBlKdQzlAeg/Iq5Vvo8DSj/Avcpz+xfCfimznkoV3yWEVxHabS1M39tDdGOgyVXzxvbqK8zbdkS59vDdJZcIs/upduSfiYFfOVUMOaemJxCBnFkPDJb4v/WHQB1LhHhTi1eyKrFaZYY+oNlOE3hryJuIEhXbZBHx5TVjTlDCAbh+vRODfigROP9NOOPsd55h8vpzsHm1ADqk1QPb5Zo/DJGeDZkdohUr9OOn18JeZQe+zUzwrX4OyULozCZxHkHFbpgOfEIF+PB46N9tN5Qx6Qc/7PEgTZoQ4AslOG7BDk3JyQnRjknIKcOxfIeb9pwMvFEG/C8x7sp5ORAgDn/ZcNApwj+ACcKwPOEeD8nIBzMcB5BTh/LoALfmLAy8cAd+B5mBQFJCEAXPBXEN48oQfefBlvnvAW5sSbj+EtKLyFc8Hb6psDXiGGt1O24onGkNfd53YCcaufJsQFgg/EhTLiAiFunRNxIYa4VSFuPRfEnWTMULsAr9PnGduFZT2xvJ82t1NOP23TPqNkMuc34d+8n8C/3UjafBotpKx5luf8U4J1T1lsObkUpMWf/JHRH/QxPI/2dhY7Qd05glvZP5VuFEU37fZkh75iF+Qp6aiRYiQd9vFZKPI/acG1wTrSmKjUGEYW3kedQKvco1DvtQo9h8LnkEc3WpQa4ql7PGtwR5/qd2jzeoUN6dm6dSRY2qAppv/G7G1E+omY/pvzeL4xVNZ/a+7nl5Xfrnw4P9IfRQtw9aTYZqrvITgXz9MefMrhKNXBUaoDG4FRbLaRU9u0L9cxq/SuGZ4TUVoY0K6P7yXCCwt/URDf5ZHkoiDcAxKXjTSbA9ojCrWjTM6466DdwzIpMk9TPkQTv30cpXFzDYfGZyk0Gmusq1A+QqER5VW090d5AuU8ymOkj7JcWCj1BXa8FJbVUdKvLdkDjOdLM0MPxDweO6ruekoZ0jqitah8QJ9TxJTHtXL8kTFDUvZFqHyURF/AAVy1wxq72mHNrKdwztyncE5KXfVJp818UfU6r6Ai9gOREd7UAlOIHY/4RXpT2kjR9o7dhX66R1tAbadt6O40vVFfYRv+6bTqBXzAHjoPS6PWNenAiAB7GKbjPMDUz/DI7gwQo5sZvnJ2e2ALyWRa89j1ulkkYJ3oR66mBCxXJQF7WCdgOZWA5b6sCdj3ywmY96VMwLwZCdgjOgHzVALmRQmYVzUB8xaUgHkKsnfOCZgXQ/wonjczAfN0AuaVAXvzS8C8LzoBe+x/WQL2eJiAdfW5HV/GBKwjSsBGAK9DJWCd1RMwL5aAdc1IwLw5E7DsAhKwUUQ52qD2Y534N7NfoeP8jw+FUcVQR4/qPNPP04cG758lPVNqk3OmZ0rvpwtKz5TNn847PVP6J+adnin9P5t3eqb0/3x+6ZlS/lmFshGmZ8b09IzfEvL0UTp4zdLby+I14bXmwlyMg5bltkRBa/bglNhZ4YwexhR6JBaYFiMs0TYQemFc8uYdl1RQMafHFPpOD6sRaz3PQcU515jCS9H6XAJKPlqKj7AzNglbC/pMs6Cg1ptN643X4cKX1KOyez5LSi+mvwhnhJojgf/wjFVl+CdnUVILyxiiG5F+UvzL6oqzrSwy+avqJnPNzRaamy3T5mZTuEugpPVdMzrk8ptktz9JA+A3lNPel8KEWmmq5LGJipzCzTR45YvKk9+NLlwnuKiy5BN04Yo6qp89RTbnTpHN8MLVbDN/zNkpnTZSEnrmJ6bKQi+BiL7BOPsVtlW+wkbG/Im+woZT/URfYVv+6ef5CvuTeqqf4wrbms8V9lnvhq3y3XA1QN4MQLNeC1szAXnV7vvJswi+tQgPUFt8gzYZdN3jFuA5aPRhYoRXOAV6EJyloJVML5kWO3rAS5Q9jpcLvPxKDP4Z+r4TSY2jvoZRCzWnlnt4GGyGXmDBVsmarBprssrUZLWkJqummqyW1WQla7LK1mSVr8mqUJPVqpqsVtdkdVVNVlfXZDUpajI7oV01gkrZLFdpZsXMyudVCMdZvqKlK2N9amBzquHv5u0yrfyRQXXvyRkEdsjxwwcKDx5vHI1yjICnPnPmb3nXVhlKuJYueB0VH13+8jzyWtR6gbcdv5XWv6APu84pXhpzx0vuxfQASXGU7lSnB0nz8wiS5tmCpBlEL8mlr8RmBEmzIkian0eQNM8WJOOAvGmAzhIkzYogac4IkiYHSZODpDHvIGmW17D6yIPP6eYKkrNaJWuyytZkla/JqlCTVaYmq9U1WS2ryWryrD7XLPtcbVbd55ozfK4pzbjX46ue8oGvE65bD+sgqPxIM/J6lWuca+kbGS9Qe0VyKLP53P/x1nn5GepTJNr6raSfHPB6cuicW0U2+iVnn5flD3XCkVeynJZdXRblteiqsqigRavLolYtWlUWdWhRoSzq1KJ8WdSlRdmyqFuLZFnUo0XLyqLNWtRUFm3RoiVl0VYtypRF27SosSy6QYuSZdGNWmSXRTcpUcTTxzf4o+9hJOqY3qjpDZpu03Srpls03axpj6bdmnZp2qlph6atmhY0zWua0zRLFH7Vo9Xhwa+epPnFFw96V2wuMBTPK5yEodgKQzGHk4pQPGs4yc4dTrIqvgmZbTMn1MUKbfwtPhOBocMflKFA8xzhcyD81SfknvpFcyilXzWjodhd4kJSjlJJlj/Y5rJKOs6cuYs/2S5J1jn3qyxDXWW9Efswep4AMzGAmRjAXQpghnVmB9g5N8DOEGBnm/kOvw11uYWO68sse9YDhCqQP/rPpRFkVVZfwb/87A6CDBHrVIXszJLLOVW+5V5YghShsiJUPKeno5p1WnfPPa27U2EsIDdvDXqW/pU8fSs8hGm9whLtxmPtxo38ian+wJM+HB4KfHX+xzL1O8Lx50rq2pPPrdzN0WmWu6WcgW1FBtaDv234oxuTbrcVYaKbb0ch7+KfTGbpl6vbfGfI7SAOf11Q3Qzn1EW4gMoLZNDeVPL62ptGHn9ZHTPm4NyC9tLY2pIW5OHl+tqx0vZrQYv+ej7PR6fqZI3Hnw6GPSNYbQpSH0GUYuYxPB2eTZXR1qu/+XtjBI90x558OTxsUdsSOsnlIbMYXPvo5rQ63nINGci+LTogo2ILvV7Zp0ZSpRMefVvt+dYuz+jzsTtaR2eZSP3XN3NsbUVuQV9C9/FI0wVP4BX0cPOnCXBP4dfqDXwo3kVMl+xRN56twJB1ezCgkG7z60lKl0OUHLT+traD3dR69/+p7WCpZMdcnx1zfY8q12ezzufmm99buG82YgCNGMARBdBgnc/tkHdy4QDPcQTntatWv6o5URE47HB7fZSdWIk8Q+Yg/07/DZYcL0sa63jLG/3cXXvC8FfztDngLWj0a/VQQf/o3dYKdvRj81DhnZlPOFGhMBl7QvRT77DyZMyaPhf5b+quN0aS46pP/5mZnunu+bc9u7M7u7fVfXtnm9jJSURnK5YCvcj2cbZMPvgDQnzk0+xc5FuvUYjO3jMX22d85g5iWxfJwkbKH4MOsJWgBLDEQgwYuIQLxGAjQJvEIlawxEnOB0tYHO/3XlVXz+4sd/YHG2zdTtXr96pfV1dXvX/1auLix8VNg+k9YjdN/pwzkuwD4eOB424i8Ew58MmZjCmoBbyHG9H02lsnewoDg62TtaDpBtwoDXaheHKpQK8YdJ3LhbSRvAn0pkV3p6DrVC+0iOUh0EOL7k1B9wUdQyYSD1iB7k9Brwo61voY6LFFr05Brwl6jdBbQG9Z9NoU9LqgI/VKG+hti17fgY74FL7QEZqO9P0ib6PPKnKFSWRTpZt3IVg69JP55TeWL+FOS+LGUn7xymSjp5v3hKy3k2wfyPbtSTYjZDM7yZZBtrwnWSJkyU4yNeKdmXuR9YWsv5MsBVm6J9mskM3uJMtAlu1JNidkczvJ9oNs/55kAyEb7CRbAdnKnmTzQja/k+wAyA7sSbYgZAs7yQ6C7OCeZEMhG+4kuw5k100nC3/gOd5msSdKNmJ0aDqVjRiQUSs07ojA7sVwpu3F8Eg94l0DNNwM9tTtGBZxZhriS1MQk2mIl6cg9qch2n0ZFnF2GuJrUxDnpiHa3RkWcTANcWsK4vw0xB9PQVyYhmi3aVjEYRlxYqcG4ygvfDhwQp7xx2mdFprKtYpDqk7zWH7v8SzAatvQa3uT1/ZKaW0PsbZHxEwoa3uktLk3UkF+aISFvalowSD4GtanRspLkl7SQ72kN3ETpLEiPBIFzfW0qSoTSzrCQGgdV3Wt/QXEJj22cBqjESQpMvbyxjVw2zTcxprbhmqC2yZz25zKbQM3qu/mtrGDW5YePhBm4qszE4dIG6VTr9RVTScXgjpxN2ePakEVi9MW8mMRfoe4baUxLiiq30VaDhJDpR261qB/XQ5lbamuji7JOMfWMfpxx2uihNV5QygXa8pPEbEYsbE9QLYzqAKki4U8XN0x8cTFEUGypjXINlUHHMf0oNCgQnlmYqSBzvCRjimCQTaCOtTF19JVbdaNYmKgkbaRr4oVkRiKSAxFRCJXCkUE6dcqWWQUkaZ5OVlDRSN8MuYNVawiMvki+WpThTTSwV8kA3VCDWrh7q0P5e4qCH/9Onew6ZmEVNu1tcwVkRAijI7w4RIJnL6UgsNuIKXosBtJqXPY7UgpOewmxUyCxUImlktPljJbXZLwFS343xZXikjp1I8gndvZh5nlFE2Ts5BxcBV2amPuoSbPnny9iphqnZzNQ66z2i5DN8nW1jlGFCay2iPFg2viILvy5c+y4vF6lbHgI6tOOMdEfXi9qmeeOgeBCzMBf9pe6Z3UcGPkSqtpHTU/9523tUrm5y9ImfOVXf79M6ySEYhx0lpYtARqvr/MwfjGkT2qsObT9OdNfOMN/GmSHhzkYYpYc7e0UcAtbRRwSyHfbink27VRda6Nqmvm5170Pk1D9PK3T4yR+C2mBSXCx9sSVxkn2mvmf/DMARPxHZnIukhH1vn8hnijYE2Ptxq/mk2dCZEwP6MjvluI+PZ5h4xvotB0hBsM5mxI13WOgffzG8X+EecvXHcsa3Eceoz0TS61hTA9ZrKLOSA/+6KHL4imNma0xbF57LxpIVNcfFU+W4bPnG64BscitYrwPK8g3YNZj12apeyPNKO+4x2jhes09WsHWaV0W8LwDDHcyb/yEfAbpx3mN7b8xuC3c1V+4xK/HeG383757eW3HMs6+ZGx6iHTlW5JuO0Tt738hz647aQ95rZjue2A295Vue2UuO0Jt733y22S149lvfxXxipB9i3dknA7R9wm+cUKuO2lCXPbs9z2wG1yVW57JW4T4TZ5v9y6alYvpWCHKk3whu+Cvr7xiMYdhxLHNGTop5PfQn97eX0Mw0cv/yUaQPm2M14jhO02/bQ4QnqNyLdejsdrzFGA2aPGySNN3ClW0IlHIpEDsZX02bWx7gJBzUmpOlKJlLyR6kvJHakZKTkj1RXZos0rdZJHYzU3wt8+/53hv91Rfog4b+LuIVwrtDyBiYDuS4t3M9/61vUmD8d7mV8v/sdsMb9KWebXrz7JVnQCMc7e82t49fk1NFt/SAp5pWTyuiYG3/7nasGglIXBM1/ilYdAjLM3g4OrMziAyWtw2L3IzMnWe087ZsXYz+YFvB9tLxJo10IdC+1ZqGuhMxbqWWhiob6F9i20aqGzFlqz0DkLrVvowEIDC5230IaFLlho00KHFhrKkL9ehvwhrBzbJiHUPHVRQ81j7Kc1NsmF1L0DyXoqCYYhYpi28JJbo/wiBxObdKuMkTujMlKnjNQrkNwJpKiMlBRI3gRSu4zULZD8CaSZMlK/QKpOIM2WkeZoGNZlnaRJOlJtNUOTTzQeTfyjb1ZPGU3VR9IMf0PN4be6sU5iN2fRWKdvngouFXooOFSIqbAuE8QhdHvpWydJBfkDMt9syQx5S2aoBjTy0gG9C5oP5s18QOJYtSw28wyb+UbeC8xXlzUxdXv20/Os2Dz5hfLVgFPBslmZFWb7OanGbaTzNCCxe+yC/8BuzemcxVb+vzks3uMEuf3lpJh/pCzzz7OvI9Qdlxln7/nHu/r842FXAM0KAzw6ycvUngn3Fu0ik7w2yIJ6ZA0LGjjj5Q0aB61NvqodWcOQpcvvaHiUBUhcyXD8reEvr39QSdDrqskXm3wRfwP8xeLIukpGop1qMUqLUVqMgr9N/KV5aCOjaWtRUsNcT/z7o3Lk3TV18Fsvu0UHS1k6+PN/wsEJBGKcvTvYv3oH++ItYEWJ2tLKSPL/g83oA2Xz2oarN8liWyX/p8ept5F5o1UHWlmkdAlaNS/4Ke+9ZsEknYHJh3q5Pfl8LdWlaXcm7YmFh41NHeNpX/gUdfLCqvPI6u++qv/fPAXA6VVTf7Vy6nPpkF1aPda6h2pBYdq7SfbwHB+mi6xcu6z9La66j6xe/MJX/x3/7jqF+ulVqV38wk9SU4uiivsa239k9fL3vvno2d966Z17ge2fXkUZsLbFDjR28Mjqyf8+9c7Z7T89uQns4PTqlYfeffTys1tXKha7o7E7hH3y3StnT/40cDuEe+XUyctXfooxSfmDiM+O/UAF1BuEox5TiwgKOz78HDocSy0n73ewZvVE5WxirWrSeoelq6dzpxdrVoxlLpbk05wLOeKdVvQO6YaQxXGjhMcoAjA2Hz6VLdKtiO/FT3H0AMAKWMyBT/OUZKfDFOWpxc9+ZX0k2dEXVzdPqEUiX60gBCF30iA0rBpuAgkHSNAfyYewrrHdJRKrwId0d2uF+8DvrlwSNo0jNhRbGBzO4e8M/e6m82DbJoy/7Fn7HFyAGWdd+BqSzBv3HrFKoG9YUEDiLeJCCPqShYrBDbVAai9IrSO1J6XWkNp5qTWl9ozUQqk9J7WIvX30tATasrfpj7I6QC9b0CyyrWI6siBSBjFVTXD3RanFUnteai2pXZBaW2qXpDaQ2skzXFthVxsA37XNHhhlDU5TcaYALTDOaxbnIFRNAp0+U+7BGUb7F4t23Sjj1FVnLNoi42xbnOsZcA4YWVQ01WfoGxbtBgY8yWhxgTbL0Dct2k8w4DyjtQo06bq3LNpHGPAMo7ULtAFDL1u0GxnwHKN1jHcVoB9bnJsY8EXG6RpXKkDvWJyPMuB5xukZvylA71qcjzHggu4p+BMPu2/pLY+VGzw+lCCbUc7vnbjZe83AP1HZtsU3bPFNLm5KNg1uV/YR3lhpZEnuqGQj62N3JwGCLDEbrkF7kySpH45p2ZY6Z6ofqmTM6M1sluhnN+iH6Pvc1nqWyL5rITgnDTB6mAGlr283qxKNOxDUkyXUaLLlArUmqJxcX6PGe7TqCuqbJdTWHq0yIqfxHzJeO+tzQ/kmtStbWAXnkuCQ1odFOuFRyJ0ZQCf0xqouQQpj1m65UDUF3xQ8U3ARopDN5SGpi01RKjl/OAeuxflgI5+5n2ZY+p29n6QP+u3fPyINkQpz99M6yRdI09ySfJ6R/PITrIw4BTl2m2cDLVHgy2JmB/l/QszCMJdcOdk8o/A8yKlqSB9lFIEjYr165xASnPLplzpO9Y8O5fklslc6xMMCfKe+cIFDgDg0SG51hm+1sBvzImN+bSfmsIypKkfMsQ3nn+CQSQRR8hkhEbZ+0arSzzs40aOvKj+HH3pv6SJ+RukSrUr7VB9ma8jL5gyQ4lNCgT+jX8A9cPzRgDTFp8SV736ssnKrs/20rt1Qmb+58tBTRe3gzc73ny4w01srj5lrN1X2f6LyuG3lo7c6P3paf5WH3cvSz4qUcxprC4okQXq1m/lm5wleuDAi2QOEvLCtfOu8To/DdLnKHwKWHKeSs5mzuJjxHlYci5FwQCTH+m2O+OilJH/rvE5Tyn3m5J9hp2GCA5GqG9hkcF77ve9guhPiAs9fmQAL7KKB3R47MBEz/Wvn9UkaEQRhiFpefsnAfAvbMjAdMitQuY2q0ijQsARyXxJy9EvqlM2rXRzPFNMb9o6ny9R7ienULiAKvXkf/AD5JdhT2ZacqiW1D2ZmzuzSggUVa4H02t2xx5Zs7jx4ZpnFNBD2tb+1gad0NPfohhYfJ6LHT7bfTs8rPx/zB8Vb1RGUZkhotRzwjvui/7KqnU+e1+hFh9OqCXRBcaBU3TlMa5bvjuohcg/vOjkyhP/ILY3w6yXiEem88q+/5I7xh2YbhNKPVQhx6MW3/7Uyvg+iWOW45BfATWlA3C5eRg5ITOv89PQp3sFuvrpii9ftsRdyNC923O1qQJ8xhgKCBk1bQkqwUBh8WT+xJqRRfkQ7YTmi3B11zvJ8QIP4LurSTSRuUG1smIBaWkNk4hp1TE05BCMdtkYXY5fFzODojpbO2ZYqEy05oFtUnVJXmjYlIHm/Wnkg27+69cTXqcw/9wzVygnk3ZRl9vQfP/Rvjtws5xPGqP0Vfdvf4Nv6OBRL7+RgbD58jQ90qt0egwftyOUVm3Vu9AXvbO3eJufiIGmRlGRg60wW7I5IxCRtUkzQUO7aeoB6z9Yj1GdsndNdxDr/qLw5xfoF4l8c/RVxEDtNK8ss5Ccc4Gi30lKDcPWUD4rrcvAx+4FS6Quc07XReUgsWT59gYg0ltZxl0Ojzm/qd2RG+N2xiGR8VTmdz+M6dwdCUt/So4e/2q1v4B0Inr1NWEyNmEgiTCQIqVGwYiD+IWuoRAc5m0kX3k6crJX3TcZVvk+KA5X0qT+o77pS0EsABXsMEiq276Qm+4D01SIm40W1D7V9yuNzcIytkiftrsQkObzmEUJfOWkFAlwkG+74WaXP9BOXH9YQcFiA5ofm/U0O4i2mJzXzQLbySfecrKVqZVWd/qT7pK7REnq34pgEFiPXWY6SknPfcb0Cmz5/5glZt/kN4s0n+TIRL3PuaBoQBV/0+j2ttCknfNZ3aptaSTuE7VgI2LR7JFyO1NSWduNJcawfxbhRHOtEMT4Ux3pQjAPFse4T4z1xrO/EuE4c6zgxfhPHek2M08SxLhPjMXGsv8S4SxzrLBFfictJsM0k50m9Yuq7jWN8PTDXWQRja1bVWMkYITIIE2Y0mu5q2lzGWB2DVSesOmPVGavOprG6tpsxbmJweYMc47qM6zIu/tbxF4ZeespF7EXgCGXxYNCorZuaj1rN1DzUqqbmouaZGrZuiOULPg7+L/zevOeQLj80g+SF6lrWNEe/lYQ3aJV6+b3HWPl50PMHoMJVh5QkLeZpcT2LkIASiXR4UY0L0ThrKUcLx3ylXUjEtMxWyle6qq26JMC2ac5s029MD6rqR2XJZAUr68nzCYqKSWBuFwIzKW/eZDuFyJwl2gY4cYllZJK8q+VLHIRm5IDZu9nGS68TS3QcO2WRsJqf/MPBEdM9b+j1JZf9dkZuqopsI4KK7Net4XwwN3/0KZ3oh4/DfKSoIVD74aLGZ1oVNdghThU1WB5+tah1cYhVUYMl5GRRs7ogib1G5USsnNZGETKn9cp0rpCiqInHTRMk02aDHHPSr5VB8xvZAkMfK0OHG9kiQ0+XoS7psUvQ/wa79b9sMCSZfQEq5NKk9pjND9WQ53flih49oYRmC2McMltWYTPSTEd0O70ZQR4lIH7qwpa/kS3RT7yR9einvZHN0E93g/X2aIM13wqxOrue7VvPltcztZ6lYDso2FbEbV14SgVATPpqCQBFAEVMxaRMUnUZ1eEYbktU92ndXLUI1mUVQc0a3V7NETBi9UpVrM1ANQhcYXOB6vCz4b/M7MQ4L7srjFDssWQrH5Rjhd9KCayPI5CxyFkHauaYXB7t0Fs40qmWv0sSaB0HtmIc63tJpG6+9Ue0SvKmvToiO/mEJpczblV4neHkVEW9J7pxUZ8Z8eYIXXd5U48KOGQyqxQH6YJvRCvjViOdaqxKs78oP1pOc4tGdB5dlpuMwMTeSj47s02CiXcviQcBfrJiKyAftDIeQd8xuWNdgczZBLGOQAZF+lgTOjpfODUycLdVOZZpalV4PrA05b0xdCVYyYGj29sv+yDGSNoFebq2scYH2TlcOiibfdmjYbTLQER55EzFNknv03TbAGdZ4vSrSv4ABMrGzw65E+mBGbmiMlYn2zS65mkQcDwsT9YDXZOJ04fZX2bkOX1B5sZYFVO1mSxjnkcRVhDDjCETteqpZU3Y1YQ+AsGOAnNGCWyBIAtMm6iDnMqNoPeRMsCE9OCjbHEHYl8dIFlXI6oS4lIZUbXpY4Jk28TWjmG+Mh4R7dJhd5GuL8LtS0wfdhP6qSJSNMZ8HNFPBbGkMSRf5hYfBmsow9CMponjW3KXU/WRLIbOHeYPStixy/elGbuJw1u6EjUe0c9glLZopHaFL5fWRnAGiRrRVuwrc/NbTAXW5a2KqTXZgqsrriQFwJlAUNuxaU128EqAs3cX7/VcGSkR94iQGS/Szx6Sj66o3zJie3lRp9uyBbkA/KJ8UJv4vOFT4I11cprrJueckCeS59HZKFQTVgZXb37qckXvwomKyuJItXRFZzzxiW/qu1g2/tKAk0lgKIL5kO+n2vpozaf58+8SG7JAUTc7+Y8ECnFD1qi0gyM1BdqgoqxRvMC9KdABzjgVKE6D+6FAF6goq3M6xDGaAl2koqzS6RKO0BRoj4qyWqczOD5ToNB2ZdWG3pD/QKCzVJTVmyYhJ/++QJepKKt4qnBkpkBxaJys5jRHOPm2QFewh1CgBxClU0yNB2XsQYN0qRcPiJBR0ciZzf9SRZpD12YEzWKzHQd6dRF2g49C3zTjDTv3AWU/q5N/tpsWeui3ClqiLkgUk/z5bhKaJ/JvTyXZxyTf3E0yS+C/m0rSZ5KXd5MkUKKmkswwyV/sJoF16ztTSZaY5C93k2An3N9PJRkyyV/tJkGCwX+YSjLPJK/sJoFr6btTSeaY5K93k8Bz9upUkg6T/M1uEkw//ziVJGKSv91NAsnzn6aSHFTVwzq6VMybkf7t6N9E/w70L6czoXWqjlPhjqlgl+GWE6PokFAkCNBe7heqxnX5M477IAlrlY+7vmyhp1LA++epEJ2A8FNccswlhy95SHHi3TMMf9t3mpuk3fs7LX5Yoq3FryIWP5iaJi1+daPvBTssfg2zv4QXZ9HqMhL/2eZHqqO1+ZWbkJmwxja/oq1Mk6dBCE5JLiCBQOnDpJuFDTALVdFUPReDv0mM4NvECJFNjBAzj/VcweLfbCN1Q5Oj7+r5MvEl+6EQHqcP/a7y1mhIM3ynrC6abqmfIi09Kbnk8ORSAkg/Xq0Xy13n2s679q5TtseogeAODl8udc7mUZKRECHmcFQiP7Q2btZVc0SDCjhD7L3ww/9yfedBj3TpKo21C3o4XeDB5F44kfk6RYMvKRrYUMspTNIar9g4x12yNdRNeEsguRrqshwGyudcDfRuG/zcqLJPnd9q0zJe1W+VlrhqjkQssgPKvORwr5dMjyh7lqp4r/ydFu8FWSlI9OOXox+ueIkC1s8amlcv0GmP/t6eV2+ekjpMv6XnXD4qGOGLLTZjzBozxrazljWmmTGIvLBfsHWYujMUG0azbMMAxZsoMpBLYixcV+66Tn7CNlNP4rCD/Bxbpr2S3dXTLZMs4itvjXX1aXNFa3KUt7FzYnKW6UqIOh66t2MCmVG9lOR4HRwVsqeEljLer02fukwkXY7z0e0XdqpQfw05WmlNTibSQMoxKKFMJLeztwtxWpE81oz1KxRtRjL2qFNVlFd/WcX0CXFNPiJs/tOOhg5b3WnZAYr0J+S6KR0JHjq3cbAKm8a5Fb5lYfXswH7Ovb0p45tV3yyZ0HI7hfKbQQazF2b/h7rrDZKjuO4zOzu7ezu7d3u3J+nQSaeeQaCTdAIB+gcIyAh2VzqJFZxlLGNsY4uTXSsRQFw5SRWKZIfESgIEOSRRHJIoiZLwAcdKQmKqQpUVG9uyjUG2seMPfFA5rpQ/UClSURIlIZD3e6+758+tc4CdSkXUsa9fv+l/09P9uvv9XtPzi2lZ0aBEaVY7ENVgWDw9rprj0RKUD+97SVzZySsnW4/HdT1wzIEi0rrH9IwfuyaFQHdMuV1xDAvy+0kl9fGz1H7MZl06br9psy5dlqxm9bp0ebyXVyUTHlA61tt1GGhYJS8MA5pko6bysX68RDXh+aXZ4YU/RzfVUl43jpEetZyEaVBo8ntfwc1JLabNw6VZF5EiJBzF8cJvkt7WpOZe3FMMvuFGmIhHacBvqhrWYU2lsA5rqhVYhzUBXyjCyhtDkuzoA3hDC7CGLL4WUwUmZPE1gcXXIlgLCtJ0Bf1UBBozqpubCoO8GqQf62XUAKU2ZgIN0UHoq11M/XaFfI1oMzZXVzVBltLipYni4EEui14iIVX6Xy0JH8SyA8gRIB/1kqmBN8tokkZgOgGXCfWHLjagl0wNPkLSC6PFMa8ZVlDmVC/F6FbSp/n0JOAm4I6HriV9D8ugASwDGlwDmE7KZ9pkNC2Dlya5kHICjSrSuy3ixd/LB5AVfaoW6O5B45ha0qkXs+NTLRmfGrnxyedxqSHjkk8LcmiEMirhKTsqpROQUQnbxX9DlSDO5x/9HLWcr3Q+alC7zpShihb5BTHgafA+Kz8VJIOTPLME++ZNmLrVikH2eBBvk1pyAu9oolUv8BnhEfkK+4zB4UigNZ38YBxwZUeksoFUlt6pGYT7VXfEqCT5AZgfRvdoJHqcHtxS1dItRkMokAuqcQAnmakBtx4febDxadaDqSecN45VVBB833cH7XTpHYg8M12aoy8vPoNpKnfsFRcPicccbdmgz/F9EWckCgDCJdGgvHthPM3Qf53mSRdT3xFYvAHbptHDNOjUWAHjOayGu57R+eg3qhzoxYXembh4X1TmGchXAwy9Z7KKqTwuQCloj0N1oP9X+CXz0Cm5sa7KiGF8Mk5gLGNlHwMvXPte4qM/Lq2zy7ZAkkpUN1O7I9uhDgYbAG5odIYyxRhWeaqEHRJZYQ/oZhAL7UFUtsxnxQySQRBbG0C1tHna8O6jinj3gTcEY2eA48A5GFVtW3B6QUtsbiVD+46CsAwFUSJxeMEtVOEWqnALicVngNYoQ51nNb1C05EG2fOk7/XkaJT1MZzzwFZcbE5ILywdoKHENAf2e1VwAAao2BsrxYd7cqZumlBhsejwnFqGJEaon7WHljG9A4++SnrxPGTp11PlEkaBvh0J9wKzPm6OZnXiuf55PnX8+Q++65s+fs6xfZwhVTQs4s5YTAKOtouZhEEiLengIiPNbACECF84aWalR28RLogMUzlMTcplWtuxPmFJcSI2eVDfiac8e920l2Tu85JXB0q8HtaBMi+WbSaeZDL/egvxHaa8dc4kXvw6Z738rOZbzNk1gRdf1RNHBQ9I3BqOK0jc1dm4tXL7ucRdk42b4riixG3Ixq3jOF/iNmbjruC4ksRtysZdyXFliducjduSkLe0KPpajnbbDxD9Jd6NaoG8jtkFZn85YV/PbI/ZX0nYW5ldZPbZhH0Ds31mfzVh38jsErO/lrBvYnaZ2V9P2GeYjCvMfyHh/63wB5j/jYT/BeFXmf9iwv+i8APmv6T5IX9X55ykn38ycJekjvkd4yoBpthuxhQbPm+iQsYU29Gm2F7GFNvJmGI7GVNsJ2OK7WRMsZ2MKbaTMcV22ONSxhQbjnDECPz5hLVYG2yfTVg5U2wnY4rtZEyxnYwptpMxxXYypthO3hTbgSl2OWOK7eRNsR2YYlcypth8Z2LaDtuBHfZAxg7bydth4yZ3Mel+PJFZnjXCduLV2p77iURmImuB7cRrelHN2mALa0XW/Nph8+sp58nEmNvpY37tsPn1lHMyMeZ28ubXDptfTzmnEktuJ29+7bD59ZTzVGLG7eTNr5155tfGcLYsJrXw7rSyJ6a6FILpLkAoQwg0NHB3jvQbb07VDFaUWQNi3CvWwsyl18UnVU5iizvA2lU5scUtadvi/9mSWAjXEA7bFhckdUkysX+AazhSPCrMLiQm4Q5Mn3HJjwNbaX8OUAzQ9agyR52G6VpUncNyAXQQ1UjzELoaDc6RysD0QNSYi4aFrkS4MWjkUNQ8FI0eihbhsDp1q2jarhpmK/aQOWWTrWCmBYPt+WbdPBNTVB/jcPb9Q1HN+Sbm/LIoaqSPpTotCIYR570lQ3jPHnGzzUboJSbRwijmTaEda+DM8X7eADoXj9l9vRlOYTUET0Bl2IBGbFPEvzTBT+MX7maKzPFx/MwUJaBKO8eDU0vdzdgnLrAS+abDOwbxxX92cMRyHlkLNqcQv/KJj+MoBU5ERYF+m34/ZdfQTyF6ysAkVninVqA98ePGJXMlPi0emUtEvqYdMsMfs4L+ZxLBg4fEBsC4/KzAJ7qJD7Fnl3X5CYMpwSP5b6tclaRclaRcP8Pl4vgft1zS6PF5buV3VsYgKWOQlHGOyxgg/idUxh++8zKe8W0ZmZQyfp79M5zxEf8TKuMLv2DLyH57YHX0+FFtZpICSH2CmTKtpYBUHxd2kINcHRV2LQfOepO/EzEYS0HD3hD2YA5H9l/CHsohzl4XdiOluIB9Qdh+SrsB+1+EPZxSbMD+V2GPpDQcsP9N2M2UqgP2RWGPpnQesP9d2ItSKgvY/yHsxSndBez/FPaSlBID9sPSVGMpbYb90gq7klJrwP5FYV+Sw5kdF3Y5hzX7JWEvzSHOPiXsUg519klhj+eAZ78u7GU58NkxYS/PQdCeEPZERv0pxL8s7BU5JNpvCFsleLRQIn5FIqIcJO03hX1pAkxbKRG/KhGX5bBpvyXsyxOE2iqJeEQiJnMgtRPCXp1A1dZIxKMSsTYHWPttYU8lsLV1EvGYRFyRA699WthXJhC29RLxaxJxVQ7I9jvCvjqtT2HfWGw+XuUetU3bWfxA+tc1JvykPLsBRgnY66E5Th47eZwjNgpoipSdwGg9NUPUDTFoiCFDNEBEugSnJKlNVrWrsDIXaozVBIfW6dB6g7haw0grtUogWWql5ouSt0wreaVEydNXnzwlmW1Wvlb1xFY4flr4W9QSHFXXAFHjM+s5GlFctQj00ByNF64aBT0qdn9N0M05hrSNgB6Zo2/TVcOgh+eiEBc3gg5I/1p5KFp1KFpzKFp3KFoP/avWT/+qY6uvp9bn9S/s9RB/XR/9a1RMANf00b/g+4SiVvXRv0bUEkSt7Kd/DVPrU1zwlvSvwOpfYmQdnz6ux0XRtnyNJatJ7DPH9fD4TCZWTMLjZ48no7soxAFvkw4mirPLirNHg7rsn1aTxYEYo9HLFpuzaqLAuzqmKgieYdbecL4kv4MAmchi+HQq14AUvYAFalaHzEUkyqPG6blQ+lCZIdYtsSuBzakqq6YwmuIabvt7baH1HAcVnsNVHJ4kimIx7BqbQ1DxVHLP5Dmebbfp589ySBvsx6+ytsC+7u7XX/Qn0vEXJPSmG7/sJCk+/QaXYcw62n3yKE/oFcv4jEhcYhm/KxJly/gzkVhqGb8nEiXL+KxIjFvG74vEMss4LRLLLeOkSExYxp+LxArL+AORUJbxFyIRWcYfisSllvGXInGZZfyRSFxuGc+IxKRlnBKJ1ZbxVyKx1jL+WCSmLOOvReIKy/gTkbjSMj4nEldZxp+KxNXC4H3WuqAANtAPNjWvkVHbqIbc65iF/Ve9kvDjs9KlNmoPR378gjA2WcY5YWy2jJeFscUyvieMEcu4IIyChF7jUHxEQj+ULv0m/Rvi7cr4vHCkHzLnFXm+KQnGrjg85Xo8JQ0xwP7fCzSRzFsemXkIcA3l7pKDVogHr2z0ike8n787DWORlRqts7z566xi/JrV8VilNkf/Jd4WLwFu9pmHosqd7LZFr8kGiHyEvxx28nTmEeYCGiazJ47w9YcGx1l6XREOEikLuXAIj3ELhA0inxdymEjR7+FKS6vRYZNIaW34ztIjIpxf6VYPFyNjIZcgBSHHUAYhL0EZhFyKMgg5TqQMvuEyIuUNh8vhkUbICSKlI4QriJQpMVS43lzIkEiZQMMI5RXyUiJlDg9XEimaAaySdUcML0fRpZqrUHQhJyEgNV6NjIVcg9yEXIvcuGuEU2gz4a5DSwp5BZHPCXklGkrI9aimkFehbkJejQoJeQ3SFXIDii7kRhRdyE1EPinkZiJPCLmFyCeEvBYIISGvQ9cQ8noijwm5lciHhbyByKNC3kjk61L5m4i8KCRcAsmwHMbImHt6uA11k+a7GS9W+tktqgQUKA6DDm97dsmeuqtuwRaBm8BNVZwAOBmieDO+mW08gDCK8adS8a6Oh7fDlMhNKZGCESlkRG5MiXhGxMuI3JASKRqRYkZka0rENyJ+RuT6lEjJiJQyItelRMpGpJwRuTYlUjEilYzIlpTIgBEZyIhsTolUjUg1I7IpJRIYkSAjsjElUjMitYzIhpRI3YjUMyLXpEQGjchgRuTqlMiQERnKiFyVEmkYkUZGZH1KZNiIDGdErkyJjBiRkYzIFSmRphFpJiJqnRVw41EjMCoC3bp2L7AazCWwCpmCeKvOx45yrZP+htrYGbHDOn0kD6nKHfSdtHkuIz1wCt5AcZLX0nPbakn2SM8awev79SSsenISZ0zqx3qqZQONnhzGmTB7Ra2YsEe/YVmtEhv8VTxlqZaxey+LbUlBVRoneGuxLU1wRMzW1gpGcQ3X3xNEx7x6FdVaNgGSolZkfsWVgVzJSu9HFhT3QCRGLfNrmWsFrkq+vJkSAoPi7QhbBgHRqsOSIlAtGMK5895Sn7p4/8/eUc2j6kk/jB2xAsu0iKPKpmqF/8PXhI28m80oz8tgnAPr78pRcXYxMCkrhdXys0o0vKUSukRCY/KzRJiXq8t07peqlZoK+e5ZUCuU0tRyNaGpcbVMU4slpSnRamkZK3yU+JY+mq6qUXwLAp4xsSlS/wJuK37WPxi1e1FH60jRdv2e2L6ZXkTOePO8Nd5kSnW0vhTtwHPTCUp1J0WJGhPtkiSx+Oxo3Se6Fbwur/x2JwjW21RXDn06WnOKbk/kZhI867sM0rWrHUvM6OXobv7t9vi1Re40daCO1gnRcaZlWIx2dyliWrkwx+sYNW8PkVq3ezeRWqG7g0itKL6HSK0o7o31cQkvYMP32kVueKddCofvs2vx8K7EOd/7E+d8H0jshD9oMXHh3RYMF37IouDCD1OO+1LwtL2oR1vMx9oapbYbKLUuKtWGPeOMeo8IeferLrXs4Z7azZC1LqwB9LNdNcOmhzt0P79H7VQfpm6+y1yCzJvku/ntfYj4t2b4M9z+bXWbmpEXcjeJ3J4RmWaRrnoXZc4iwpilnGfxrqj0XfptyzvDFHWX+iClckcmlVmdCgmr9jQee58S3n7i7KcE9qs71bu5t1BVgfzrAtqn3q9cCo9QMoxp+wCl3LXJMrTtIzrp/VyO/eq9as87SeajuWTu6dmhoqP2MXKrG5/4FH+PH8Un2o2fkNBHJPS4hGYl9IiEpiV0TEIzEnpYQrsldFRCroRel+XifgldlFAboX2YX/YFCW4TzjI00o461D4x9NwHW6NbFeYfDA1eL5ymQZG9Zz58uBfeBlOgh3rh7aQCz/JHUAj38n2SFfQdio52cF0zo3GjR+NBZjymKWqXuWjXjsAVnlcmC0XquuydfbfaG7bVNM0vs2Er8X/EkfjaxZqMzcHCLsPl1O5OvWBBWNS5d9XZ/x6N911ByKzUTYXrgQ1gRsLrc57Zt/QYOGPDZ/jyOYvawwAawmzmLuBk2hhO29YStYXStFkiULeTLLcJXiAcUfGb81SBDVArPHOpe7Q1KppJ7bQBmrh26RLuxYvbq6YBzJlWO9hFh5rFz6zaoW4Ve67tMrt09EJX7ZNhX7mWJXqh2s4dQS7Sk32sqEWTUpsd44/B2TNVh7TrNiNnpftu0YPBJMCBCbRtxgCUinoDjEYEm0hHrmZLEG8dNWNxS61EbgZ6Oo3jKdhbx6Tbzom5KRDcjOr0T25QkvvCAsnx1W4vLpzckCT3xQWS46vfXlo4uYYk9/wCyTWQ3LmFkxuW5L60QHLDSO6bCyc3Isl9eYHkRpDctxZOrinJfWWB5JpI7tsLJzcqyZ1dILlRJPfywsktkuS+ukByi5DcdxZObrEk97UFkluM5L67UHIt3FeHtcHX539t7ZyYmwIHtlIfWVHksIqQzTgZf6ZEBzejwOW4jtI/CAxrV25hZ78HPAtKqMih53WowqGzOlTj0As61ODQOR0aJZovbMciR8qCLMcoQErpFAbt2LsX6HHXbMCvFMFlmwoKSm1XrMHFw8IAjYA1nmG+8Y98kR2qoNy5qMWmL/ELhvuWDmHcg3jmRf1Ml1LqztEPpdTiVA9Fbl+XkF78kn4Gci2de1e5+oG8X0gvPtcvDyuf9azR4ie+qZ+YoSdm5ugnk0PWPUeXn/iWfqJDT3Tm6OcId0b9RMrZxwyuCoy/rcVnaVB2cbI228djSGecZvZ47GC0E498Rx6BnxHd7LPS7C+nIrjlVfcg3jCX67tJZLq5ZtNNTN8AF+rvElmPG4jK5SUuQVCcbmKvdEr3iTYtkc1aYy+jYkQIR1bDotvKCm46dWDU6VHVG1pLa7DqFeRBYqRxpuBlewVedg/qkYGXeYkLuCx4YYbBC1Tnjmjb4juHoQttXtv2SUCm8pagKbsJeMEzzudiJwEs2Ae9A7ic5WPwZb59nNquQ/XskK7cIZU7nIWON6t2o6Y7UY1j13MbyQ3gbTXEM7til3r/9HMH46GPiTs8nAV4VucS43dWJwd5x4E0VLmWra6vYu6JLnX0aHk7KWJD847harI+rcd6wUopt1QbFvq7jSu+8gMmayBG6IXprKhTmA0tempVyt/eKt7/gLN23hlo0xCjz3YmRerNFYByTFqVR8Th90Q/E7bxOjoYyNrQFCv0cw+GvHbMI1jbamFtXirhDL6RgDrapBaGLd42rrK3FBrCxUJdvLAURePGPgI/zhdLjPDWCfItknI2ir/t46nNnkhuZBszmzhSdOzIeQfiqXt1DaVBZUMF+iYlOGUuFDZnNGVV2SPG7Ljy77D2PQoPSroqJ3W4qHcMOOMTlil769xmmwpPWvZzx63sqccM80zCfMoyn0+YT1vmD5KsTj/GTtm4ewn25dSjYlDI2xgnOX9xNePGcOTQz0NbYmoYfLZeAmYY4NUK/fXF49AHtFU88hdpcAFAAb77xc8UtdxFu9Nx0bhZ5cYEwAU++ssCj+E3pmF/G+h9VlJuMwWlMmZuC6jyCrGccpSJGwbEQ6bE1ej11HaOh3XlU3/w2SfmYD+PmEOqmhqUBqxHzFp2UPJToOvMoCSwVspMX62ovc2UeVgaYlchfZLo6AvasogqX2x+A2CIGWqUDE1+FjtNwzSkaCXlGriqb/xi+vTf4PR42MB8D8yVf4DeCDUE8eoBrDumI589Y9bFM2Y6LQ0eN54xy7jIhtNyg21YW5YOR8PwnnDHeATnR/S3Z1yVHmL/J4PKZx80vqwv0/4wOYsYgxX8YRZ0ZscNPnW67mYBbz57VYnq7XpJ+8OkTnP0mOlHTHHnwVIbnZu+vBoAOuiF7BFUuuWFB4GWmSy89mBUPhBV46MNdi4k4p4Blh5tYCz3wyr7EIavAHY9SlMv41GH2GUAUEZtZr8hHqZwC8FQPAUAIbJ49UHqdH4v3gPYTU3pbDEiMq+m17plLKBryYZpGevSmt5Q5fAYwmNJuIFwIwlXEK6YcJLzvGz/1/L04+85QMDXAfHrRUPSmxk3zMUhNiYPP12aqGwfnuxxiey5vupxiWz8WI9LZMONHpfIhis9LpGEGcKxiTIBoLDKI/uFB3UxqlIMhjjlMnRzGbq5DN1chm6q9spNKHRB5DmKj42R1ow896XHHrM9lim5c3M7n+t7D/ClsDXmFXcwT7suqzIi3+OOBaOcGiwilxkfrT4OMMtyU/mmpD0mknCNHV8kYdjS0gdewzZVzUBxh8SrK41OyxDt8fWTPT7aLbPB2KbE0VEZs26ZjeWjIX7XxdC3UHFPBif5ptNYcR4MYaPrKY2+1E5duVts7fKXONrTKDnfenSF0fqmwla5Sle+V9kwYrE0mI4/5EYGVBf8tJPaX7fzs3WXsNk7kXBeE87JhMMz1I2FpxIOjzU3Fp5OOMeEcxqc4Puu6x2Z72a5vyMFPzupOD9K0y1pTZdBaiXlpDDJRcaI9kkgh0l2NSbZ5SfYaUYGk+xYTLLbF5Msz7D2EwSvF1yqRCW4UPAct1D0S+WiW3DKfslzfWIVS2Vie2A7hZJXdH0Ke+WiXyg5+l/BcVyXfugx+p+T/LMMIUz6lYFqUKE0AyQ6UHWcgYJXrJTKrl8NTF6QcdyqV/QHypVCCfyAnq1WBryys9A/V/5c9+1LuVIfx6O/Iv35qThUGJlX6G+A/qjkTtAn0UIuHunU9bP/XQLVNLUNA1E54DhOXBzoF9CZTo7tQDLjcOGckHaYliGDwzkj2xtXgyQLaQW4px76R3rp7+iP6LE/plI4aPbt6u17uzt078/fgIx+ReTHz/eE/OvsSiqAJAPT8AfQk0dqRPC78450BQgDGPhYqrYT3ptG405YA17K3a4L1xbDnudfSobdLlWKt6soMpyVcL3p9YqNWVKmr+K4sIxXi+XFrJ94/hVDkbPvMBj4LPfGq2USg6qKedPo6kWosotP+d5eKdRCVqphEr9AmyZquniiJW47hrHwMh7uh2rq+AexYUJxtmnnL2O3iwM53L/qe5O5LeDr7PXWcKVmUDP5Zvic3KqKIszA4Nv+cyVHUIcDVDdWLr9RA9Oj1H98Bpw3ViJoc+wcc8DoICDpem2Qlnfr7Zig435AoolunCgl57FyyJauJUgcLMEYqMZFGyS3hZOyo5JTWe9n55Nscjb6kNltNftITlOk2h15vQGKVoPpnKTCIi04jGveFJSbk55htRzDE/4HbD3k2b3LAAA=";
function loadWasm() {
  try {
    const bytes = gunzipSync(Buffer.from(WASM_B64, 'base64'));
    return new WebAssembly.Instance(new WebAssembly.Module(bytes), {}).exports;
  } catch {
    return null;
  }
}
// Frozen configuration (node counts only; no environment overrides).
const P1_SLICE = 60000;
const P1_CAP = 240000;
const RESCUE_CAP = 2000000;
const IMP_POOL = 17000000;
const IMP_SLICE = 300000;
const IMP_CAP = Math.floor(IMP_POOL / 10 * 1.4);
const DIVE_RESERVE = Math.floor(IMP_POOL * 0.35);
const RESCUE_SLICE = 200000;
const DIVE_SLICE = 800000;
const SHARE_MIN = 20000;
const FB_PASS1 = 90000;
const FB_POOL = 6000000;
const FB_SLICE = 400000;
const FB_CAP = 1500000;
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
function maxrssMB() {
  try { return Math.round(parseInt(readFileSync('/proc/self/status', 'utf8').match(/VmHWM:\s*(\d+) kB/)[1]) / 1024); } catch { return -1; }
}
// ---- WASM orchestration --------------------------------------------------------
let W = null;
let totalNodes = 0;
let sessBase = 0;
function mem32() { return new Int32Array(W.memory.buffer); }
function writeCube(cube) {
  const m = mem32(); const p = W.getIn() / 4;
  for (let i = 0; i < 8; i++) { m[p + i] = cube.cp[i]; m[p + 8 + i] = cube.co[i]; }
  for (let i = 0; i < 12; i++) { m[p + 16 + i] = cube.ep[i]; m[p + 28 + i] = cube.eo[i]; }
}
function readOut() {
  const m = mem32(); const p = W.getOut() / 4;
  return { used: (m[p] >>> 0) + (m[p + 1] >>> 0) * 4294967296, exhausted: m[p + 2], bestLen: m[p + 3], improved: m[p + 4], moves: Array.from(m.slice(p + 5, p + 37)), d1: m[p + 37], minPotential: m[p + 38], endpointsSeen: m[p + 39], done: m[p + 40] };
}
function stepVariant(st, v, budget) {
  if (v.exhausted || budget <= 0) return 0;
  W.tpStep(v.sess, budget);
  const o = readOut();
  totalNodes += o.used; st.nodes += o.used; v.nodes += o.used;
  v.d1 = o.d1; v.minPotential = o.minPotential; v.endpointsSeen = o.endpointsSeen;
  if (o.exhausted) v.exhausted = true;
  if (o.improved && o.bestLen < 99) {
    const cand = convertSolution(o.moves.slice(0, o.bestLen), v, st.orig);
    if (cand && cand.length < st.bestLen) {
      st.best = cand; st.bestLen = cand.length; st.stale = 0; v.stale = 0;
      for (const vv of st.variants) W.tpUpdateBest(vv.sess, st.bestLen);
    }
  }
  return o.used;
}
function buildVariants(facelets, orig) {
  const vars = [];
  for (let axis = 0; axis < 3; axis++) {
    const cubeA = axis === 0 ? orig : fromFacelets(variantFacelets(facelets, axis));
    if (!cubeA) continue;
    vars.push({ axis, inverse: false, cube: cubeA });
    vars.push({ axis, inverse: true, cube: invertCube(cubeA) });
  }
  vars.forEach((v, i) => {
    v.sess = sessBase + i; v.exhausted = false; v.nodes = 0; v.d1 = 0; v.minPotential = 99; v.endpointsSeen = 0; v.stale = 0;
    writeCube(v.cube);
    v.lb = W.tpBegin(v.sess, 99);
  });
  sessBase += vars.length;
  return vars;
}
function variantWeight(st, v) {
  const gap = Math.max(0, st.bestLen - Math.min(v.minPotential, st.bestLen));
  let w = gap <= 1 ? 6 : gap === 2 ? 3.5 : gap === 3 ? 2 : gap === 4 ? 1.2 : 0.6;
  if (v.endpointsSeen === 0) w *= 0.5;
  return w / (1 + (v.stale || 0));
}
function cubeWeight(st) {
  const minGap = Math.min(...st.variants.filter((v) => !v.exhausted).map((v) => Math.max(0, st.bestLen - Math.min(v.minPotential, st.bestLen))));
  return 1 / (1 + minGap) / (1 + (st.stale || 0));
}
function solveWasm(wasm, items, t0) {
  W = wasm;
  totalNodes = 0;
  sessBase = 0;
  const ti0 = process.cpuUsage();
  W.init();
  const initCpu = process.cpuUsage(ti0);
  const states = items.map((it) => {
    const orig = fromFacelets(it.facelets);
    const st = { id: it.id, facelets: it.facelets, orig, best: null, bestLen: 99, lb: 0, nodes: 0, variants: [], stale: 0 };
    if (orig) {
      if (isSolved(orig)) { st.best = []; st.bestLen = 0; }
      else {
        st.variants = buildVariants(it.facelets, orig);
        st.lb = Math.max(...st.variants.map((v) => v.lb));
      }
    }
    return st;
  });
  // Pass 1: every cube gets a solution first.
  for (const st of states) {
    if (st.bestLen < 99 || !st.variants.length) continue;
    let spent = 0;
    while (st.bestLen >= 99 && spent < P1_CAP * st.variants.length) {
      let anyOpen = false;
      for (const v of st.variants) {
        if (v.exhausted || v.nodes >= P1_CAP) continue;
        anyOpen = true;
        spent += stepVariant(st, v, P1_SLICE);
        if (st.bestLen < 99) break;
      }
      if (!anyOpen) break;
    }
  }
  writeAll(states);
  // Rescue: unsolved cubes get priority budget.
  for (const st of states) {
    if (st.bestLen < 99 || !st.variants.length) continue;
    let spent = 0;
    while (st.bestLen >= 99 && spent < RESCUE_CAP) {
      let anyOpen = false;
      for (const v of st.variants) {
        if (v.exhausted) continue;
        anyOpen = true;
        spent += stepVariant(st, v, RESCUE_SLICE);
        if (st.bestLen < 99) break;
      }
      if (!anyOpen) break;
    }
  }
  writeAll(states);
  // Improvement rounds with focus weighting.
  let pool = IMP_POOL;
  let round = 0;
  while (pool > DIVE_RESERVE) {
    const open = states.filter((st) => st.variants.length && st.bestLen > st.lb && st.nodes < IMP_CAP && st.variants.some((v) => !v.exhausted));
    if (!open.length) break;
    open.sort((a, b) => cubeWeight(b) - cubeWeight(a) || (a.id < b.id ? -1 : 1));
    const totalW = open.reduce((s, st) => s + cubeWeight(st), 0);
    let progressed = false;
    for (const st of open) {
      if (pool <= 0) break;
      let slice = Math.min(Math.floor(IMP_SLICE * open.length * cubeWeight(st) / totalW) || IMP_SLICE, pool - DIVE_RESERVE, IMP_CAP - st.nodes);
      if (slice <= 0) continue;
      const vs = st.variants.filter((v) => !v.exhausted);
      const wsum = vs.reduce((s2, v) => s2 + variantWeight(st, v), 0);
      const ordered = vs.slice().sort((a, b) => variantWeight(st, b) - variantWeight(st, a) || a.sess - b.sess);
      for (const v of ordered) {
        if (slice <= 0) break;
        const share = Math.max(SHARE_MIN, Math.floor(slice * variantWeight(st, v) / wsum));
        const used = stepVariant(st, v, Math.min(share, slice));
        slice -= used; pool -= used;
        if (used > 0) progressed = true;
      }
    }
    round++;
    for (const st of states) { st.stale = (st.stale || 0) + 1; for (const v of st.variants) v.stale = (v.stale || 0) + 1; }
    if (!progressed) break;
  }
  // Deep-dive: remaining pool goes to each cube's most promising variant in large slices.
  let diveRound = 0;
  while (pool > 0) {
    const open = states.filter((st) => st.variants.length && st.bestLen > st.lb && st.variants.some((v) => !v.exhausted));
    if (!open.length) break;
    open.sort((a, b) => {
      const ga = Math.min(...a.variants.filter((v) => !v.exhausted).map((v) => Math.max(0, a.bestLen - Math.min(v.minPotential, a.bestLen))));
      const gb = Math.min(...b.variants.filter((v) => !v.exhausted).map((v) => Math.max(0, b.bestLen - Math.min(v.minPotential, b.bestLen))));
      return ga - gb || (a.id < b.id ? -1 : 1);
    });
    let progressed = false;
    for (const st of open) {
      if (pool <= 0) break;
      const vs = st.variants.filter((v) => !v.exhausted);
      vs.sort((a, b) => (Math.min(a.minPotential, st.bestLen) - Math.min(b.minPotential, st.bestLen)) || (b.endpointsSeen - a.endpointsSeen) || a.sess - b.sess);
      const v = vs[diveRound % Math.min(2, vs.length)];
      const slice = Math.min(DIVE_SLICE, pool);
      const used = stepVariant(st, v, slice);
      pool -= used;
      if (used > 0) progressed = true;
    }
    diveRound++;
    if (!progressed) break;
  }
  writeAll(states);
  const cpu = process.cpuUsage(t0);
  for (const st of states) {
    const vd = st.variants.map((v) => `a${v.axis}${v.inverse ? 'i' : ''}:lb${v.lb},d1=${v.d1},mp${v.minPotential},ep${v.endpointsSeen},n${v.nodes}${v.exhausted ? ',EX' : ''}`).join(' ');
    console.error(`${st.id} moves=${st.bestLen} lb=${st.lb} nodes=${st.nodes} [${vd}]`);
  }
  W.getCounters(); const cm = mem32(); const cp2 = W.getOut() / 4;
  const p1n = (cm[cp2] >>> 0) + (cm[cp2 + 1] >>> 0) * 4294967296;
  const p2n = (cm[cp2 + 2] >>> 0) + (cm[cp2 + 3] >>> 0) * 4294967296;
  console.error(`totalNodes=${totalNodes} p1Nodes=${p1n} p2Nodes=${p2n} p2Att=${cm[cp2 + 6]} p2Cut=${cm[cp2 + 7]} p2Sol=${cm[cp2 + 8]} initUserMs=${Math.round(initCpu.user / 1000)} userMs=${Math.round(cpu.user / 1000)} sysMs=${Math.round(cpu.system / 1000)} maxrssMB=${maxrssMB()} rounds=${round} poolLeft=${pool}`);
}

// ---- Pure-JS fallback engine (tables built lazily, only if needed) ----------
let nodes = 0;
let p2Cut = false;
let TWIST_M, FLIP_M, SLICE_M, CORN_M, UDEDGE_M, SLICEP_M;
let TS_P, FS_P, TF_P, CP_P, UD_P, CP18_P;
let SLICE_SOLVED;
const ALL18 = []; for (let m = 0; m < 18; m++) ALL18.push(m);
const G1MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const MITM_DEPTH = 7;
const MITM_CAP = 1 << 22;
let MITM_KEY, MITM_VAL, MITM_SIZE = 0;
const P2_CAP = 1 << 22;
const P2_SIZE_CAP = 3000000;
let P2_KEY1, P2_KEY2, P2_VAL, P2_SIZE = 0;
let P2K, P1K, EP_STACK, CP_STACK;
const COLLECT_CAP = 250000;
const EPDB_W = [7920, 720, 72, 8, 1];
let EPDB_A, EPDB_B;
let fallbackReady = false;
function permRankArr(p, off, n, sub) {
  let v = 0, seen = 0;
  for (let i = 0; i < n; i++) {
    const x = p[off + i] - sub;
    const digit = x - POP[seen & ((1 << x) - 1)];
    v += digit * FACT[n - 1 - i];
    seen |= 1 << x;
  }
  return v;
}
function unperm(v, n) {
  const avail = []; for (let i = 0; i < n; i++) avail.push(i);
  const p = [];
  for (let i = n - 1; i >= 0; i--) { const d = (v / FACT[i]) | 0; v -= d * FACT[i]; p.push(avail.splice(d, 1)[0]); }
  return p;
}
function twistOf(c) { let v = 0; for (let i = 6; i >= 0; i--) v = v * 3 + c.co[i]; return v; }
function flipOf(c) { let v = 0; for (let i = 10; i >= 0; i--) v = v * 2 + c.eo[i]; return v; }
function sliceOf(c) {
  let v = 0, k = 0;
  for (let i = 0; i < 12; i++) if (c.ep[i] >= 8) { v += CNK[i][k + 1]; k++; }
  return v;
}
function unrankSlice(v) {
  const pos = [];
  let rem = v;
  for (let k = 4; k >= 1; k--) {
    let p = k - 1;
    while (CNK[p + 1][k] <= rem) p++;
    pos.unshift(p); rem -= CNK[p][k];
  }
  return pos;
}
function buildMoveTable(n, coordFn, repFn, moves) {
  const t = new Int32Array(n * 18).fill(-1);
  for (let i = 0; i < n; i++) {
    const rep = repFn(i);
    for (const m of moves) t[i * 18 + m] = coordFn(applyT(rep, MOVES[m]));
  }
  return t;
}
function buildPermTable(n, size, repPerm, movePermOf, moves) {
  const t = new Int32Array(n * 18).fill(-1);
  const tmp = new Array(size);
  for (let i = 0; i < n; i++) {
    const rep = repPerm(i);
    for (const m of moves) {
      const mp = movePermOf(m);
      for (let k = 0; k < size; k++) tmp[k] = rep[mp[k]];
      t[i * 18 + m] = permRankArr(tmp, 0, size, 0);
    }
  }
  return t;
}
function bfsPair(n1, t1, n2, t2, moves, start1, start2) {
  const dist = new Uint8Array(n1 * n2).fill(255);
  const start = start1 * n2 + start2;
  dist[start] = 0;
  let frontier = new Int32Array(n1 * n2);
  let next = new Int32Array(n1 * n2);
  frontier[0] = start;
  let fn = 1, d = 0;
  while (fn) {
    d++;
    let nn = 0;
    for (let i = 0; i < fn; i++) {
      const s = frontier[i];
      const a = (s / n2) | 0, b = s % n2;
      for (const m of moves) {
        const ns = t1[a * 18 + m] * n2 + t2[b * 18 + m];
        if (dist[ns] === 255) { dist[ns] = d; next[nn++] = ns; }
      }
    }
    const tmp = frontier; frontier = next; next = tmp; fn = nn;
  }
  return dist;
}
function bfsSingle(n, t, moves) {
  const dist = new Uint8Array(n).fill(255);
  dist[0] = 0;
  let frontier = new Int32Array(n), next = new Int32Array(n);
  frontier[0] = 0;
  let fn = 1, d = 0;
  while (fn) {
    d++;
    let nn = 0;
    for (let i = 0; i < fn; i++) {
      const s = frontier[i];
      for (const m of moves) {
        const ns = t[s * 18 + m];
        if (dist[ns] === 255) { dist[ns] = d; next[nn++] = ns; }
      }
    }
    const tmp = frontier; frontier = next; next = tmp; fn = nn;
  }
  return dist;
}
function h1(tw, fl, sl) {
  const a = TS_P[tw * 495 + sl], b = FS_P[fl * 495 + sl], c = TF_P[tw * 2048 + fl];
  return Math.max(a, b, c);
}
function h2(cp, ud, sp) { const a = CP_P[cp * 24 + sp], b = UD_P[ud * 24 + sp]; return a > b ? a : b; }
function mitmSlot(k) {
  let h = (Math.imul(k % 4294967296, 2654435761) ^ Math.imul((k / 4294967296) | 0, 40503)) & (MITM_CAP - 1);
  while (MITM_KEY[h] !== -1 && MITM_KEY[h] !== k) h = (h + 1) & (MITM_CAP - 1);
  return h;
}
function mitmGet(k) { const h = mitmSlot(k); return MITM_KEY[h] === k ? MITM_VAL[h] : -1; }
function mitmSolve(cp, ud, sp) {
  let v = mitmGet((cp * 40320 + ud) * 24 + sp);
  if (v < 0) return null;
  const out = [];
  let a = cp, b = ud, c = sp;
  while (v >= 32) {
    const m = v % 32;
    out.push(m);
    a = CORN_M[a * 18 + m]; b = UDEDGE_M[b * 18 + m]; c = SLICEP_M[c * 18 + m];
    v = mitmGet((a * 40320 + b) * 24 + c);
  }
  return out;
}
function axisOk(m, prevFace, prevPrevFace) {
  if (prevFace < 0) return true;
  const f = (m / 3) | 0;
  if (f === prevFace) return false;
  if (f % 3 === prevFace % 3 && prevPrevFace >= 0 && prevPrevFace % 3 === f % 3) return false;
  return true;
}
function p2Slot(k1, k2) {
  let h = (Math.imul(k1, 2654435761) ^ Math.imul(k2 + 1, 40503)) & (P2_CAP - 1);
  while (P2_KEY1[h] !== -1 && (P2_KEY1[h] !== k1 || P2_KEY2[h] !== k2)) h = (h + 1) & (P2_CAP - 1);
  return h;
}
function p2Get(cp, ud, sp) {
  const k1 = cp * 40320 + ud;
  const h = p2Slot(k1, sp);
  return P2_KEY1[h] === k1 && P2_KEY2[h] === sp ? P2_VAL[h] : undefined;
}
function p2Set(cp, ud, sp, v) {
  const k1 = cp * 40320 + ud;
  const h = p2Slot(k1, sp);
  if (P2_KEY1[h] === -1) {
    if (P2_SIZE >= P2_SIZE_CAP) return;
    P2_KEY1[h] = k1; P2_KEY2[h] = sp; P2_SIZE++;
  }
  P2_VAL[h] = v;
}
function p2ExactSolve(cp, ud, sp) {
  let v = p2Get(cp, ud, sp);
  if (v === undefined || v < 0) return null;
  const out = [];
  let a = cp, b = ud, c = sp;
  while (v >= 32) {
    const m = v % 32;
    out.push(m);
    a = CORN_M[a * 18 + m]; b = UDEDGE_M[b * 18 + m]; c = SLICEP_M[c * 18 + m];
    v = p2Get(a, b, c);
    if (v === undefined || v < 0) { const t = mitmSolve(a, b, c); if (!t) return null; return out.concat(t); }
  }
  return out;
}
function phase2DFS(cp, ud, sp, depth, bound, prevFace, prevPrevFace, path, limit) {
  if (nodes >= limit) { p2Cut = true; return null; }
  nodes++;
  if (cp === 0 && ud === 0 && sp === 0) return path.slice();
  const rem = bound - depth;
  const ex = p2Get(cp, ud, sp);
  if (ex !== undefined && ex >= 0) {
    const d = (ex / 32) | 0;
    if (d > rem) return null;
    const tail = p2ExactSolve(cp, ud, sp);
    return tail && tail.length <= rem ? path.concat(tail) : null;
  }
  let lb = h2(cp, ud, sp);
  if (ex !== undefined && -ex > lb) lb = -ex;
  if (lb > rem) return null;
  if (lb <= MITM_DEPTH) {
    const tail = mitmSolve(cp, ud, sp);
    if (tail) return tail.length <= rem ? path.concat(tail) : null;
  }
  const K = P2K[depth];
  let nk = 0;
  for (const m of G1MOVES) {
    if (!axisOk(m, prevFace, prevPrevFace)) continue;
    const ncp = CORN_M[cp * 18 + m], nud = UDEDGE_M[ud * 18 + m], nsp = SLICEP_M[sp * 18 + m];
    const hh = h2(ncp, nud, nsp);
    if (depth + 1 + hh > bound) continue;
    K[nk * 5] = hh; K[nk * 5 + 1] = m; K[nk * 5 + 2] = ncp; K[nk * 5 + 3] = nud; K[nk * 5 + 4] = nsp;
    nk++;
  }
  for (let i = 1; i < nk; i++) {
    const h0 = K[i * 5], m0 = K[i * 5 + 1], a0 = K[i * 5 + 2], b0 = K[i * 5 + 3], c0 = K[i * 5 + 4];
    let j = i - 1;
    while (j >= 0 && K[j * 5] > h0) { K[(j + 1) * 5] = K[j * 5]; K[(j + 1) * 5 + 1] = K[j * 5 + 1]; K[(j + 1) * 5 + 2] = K[j * 5 + 2]; K[(j + 1) * 5 + 3] = K[j * 5 + 3]; K[(j + 1) * 5 + 4] = K[j * 5 + 4]; j--; }
    K[(j + 1) * 5] = h0; K[(j + 1) * 5 + 1] = m0; K[(j + 1) * 5 + 2] = a0; K[(j + 1) * 5 + 3] = b0; K[(j + 1) * 5 + 4] = c0;
  }
  for (let i = 0; i < nk; i++) {
    const m = K[i * 5 + 1];
    path.push(m);
    const r = phase2DFS(K[i * 5 + 2], K[i * 5 + 3], K[i * 5 + 4], depth + 1, bound, (m / 3) | 0, prevFace, path, limit);
    path.pop();
    if (r) {
      const tailLen = r.length - depth;
      if (tailLen === lb) p2Set(cp, ud, sp, tailLen * 32 + m);
      return r;
    }
    if (p2Cut) return null;
  }
  {
    const cur = p2Get(cp, ud, sp);
    if (cur === undefined || (cur < 0 && rem + 1 > -cur)) p2Set(cp, ud, sp, -(rem + 1));
  }
  return null;
}
function phase2Solve(cp, ud, sp, maxLen, cap) {
  const B = Math.min(maxLen, 20);
  let lb = h2(cp, ud, sp);
  const ex = p2Get(cp, ud, sp);
  if (ex !== undefined && ex >= 0) { const t = p2ExactSolve(cp, ud, sp); return t && t.length <= B ? t : null; }
  if (ex !== undefined && -ex > lb) lb = -ex;
  if (lb > B) return null;
  if (lb <= MITM_DEPTH) { const t = mitmSolve(cp, ud, sp); if (t) return t.length <= B ? t : null; }
  const limit = nodes + cap;
  for (let b = lb; b <= B; b++) {
    p2Cut = false;
    const r = phase2DFS(cp, ud, sp, 0, b, -1, -1, [], limit);
    if (r) return r;
    if (p2Cut) return null;
  }
  return null;
}
function searchVariant(variant, boundLen, budget, p2cap) {
  const cube = variant.cube;
  const S = { cube, best: null, bestLen: boundLen, limit: nodes + budget, cut: false, truncated: false, endpoints: 0, p2calls: 0, d1done: -1 };
  const tw0 = twistOf(cube), fl0 = flipOf(cube), sl0 = sliceOf(cube);
  const h0 = h1(tw0, fl0, sl0);
  const path = [];
  let collect = [];
  let seenEndpoints = new Set();
  const EA0 = epdbCoordFromEp(EPDB_A, cube.ep, cube.eo), EB0 = epdbCoordFromEp(EPDB_B, cube.ep, cube.eo);
  function dfs(tw, fl, sl, ea, eb, depth, d1, prevFace, prevPrevFace) {
    if (nodes >= S.limit) { S.cut = true; return; }
    nodes++;
    const h = h1(tw, fl, sl);
    if (depth + h > d1) return;
    if (depth + Math.max(h, CP18_P[CP_STACK[depth]], EPDB_A.dist[ea], EPDB_B.dist[eb]) >= S.bestLen) return;
    if (depth === d1) {
      if (h === 0) {
        if (collect.length >= COLLECT_CAP) { S.truncated = true; return; }
        const ep = EP_STACK[depth];
        const cp = CP_STACK[depth];
        const ud = permRankArr(ep, 0, 8, 0), sp = permRankArr(ep, 8, 4, 8);
        const ekey = (cp * 40320 + ud) * 24 + sp;
        if (seenEndpoints.has(ekey)) return;
        seenEndpoints.add(ekey);
        collect.push({ lb: h2(cp, ud, sp), cp, ud, sp, path: path.slice() });
        S.endpoints++;
      }
      return;
    }
    const K = P1K[depth];
    let nk = 0;
    for (let m = 0; m < 18; m++) {
      if (!axisOk(m, prevFace, prevPrevFace)) continue;
      const ntw = TWIST_M[tw * 18 + m], nfl = FLIP_M[fl * 18 + m], nsl = SLICE_M[sl * 18 + m];
      const hh = h1(ntw, nfl, nsl);
      if (depth + 1 + hh > d1) continue;
      const nea = epdbStep(EPDB_A, ea, m), neb = epdbStep(EPDB_B, eb, m);
      if (depth + 1 + Math.max(hh, EPDB_A.dist[nea], EPDB_B.dist[neb]) >= S.bestLen) continue;
      K[nk * 7] = hh; K[nk * 7 + 1] = m; K[nk * 7 + 2] = ntw; K[nk * 7 + 3] = nfl; K[nk * 7 + 4] = nsl; K[nk * 7 + 5] = nea; K[nk * 7 + 6] = neb;
      nk++;
    }
    for (let i = 1; i < nk; i++) {
      const h0v = K[i * 7], m0 = K[i * 7 + 1], a0 = K[i * 7 + 2], b0 = K[i * 7 + 3], c0 = K[i * 7 + 4], d0 = K[i * 7 + 5], e0 = K[i * 7 + 6];
      let j = i - 1;
      while (j >= 0 && K[j * 7] > h0v) { for (let q = 0; q < 7; q++) K[(j + 1) * 7 + q] = K[j * 7 + q]; j--; }
      K[(j + 1) * 7] = h0v; K[(j + 1) * 7 + 1] = m0; K[(j + 1) * 7 + 2] = a0; K[(j + 1) * 7 + 3] = b0; K[(j + 1) * 7 + 4] = c0; K[(j + 1) * 7 + 5] = d0; K[(j + 1) * 7 + 6] = e0;
    }
    const epCur = EP_STACK[depth], epNext = EP_STACK[depth + 1];
    for (let i = 0; i < nk; i++) {
      const m = K[i * 7 + 1];
      const mp = MOVES[m].ep;
      for (let k = 0; k < 12; k++) epNext[k] = epCur[mp[k]];
      CP_STACK[depth + 1] = CORN_M[CP_STACK[depth] * 18 + m];
      path.push(m);
      dfs(K[i * 7 + 2], K[i * 7 + 3], K[i * 7 + 4], K[i * 7 + 5], K[i * 7 + 6], depth + 1, d1, (m / 3) | 0, prevFace);
      path.pop();
      if (S.cut) return;
    }
  }
  let exhausted = false;
  let d1 = variant.d1next ?? h0;
  for (; d1 < S.bestLen; d1++) {
    if (d1 >= S.bestLen) { exhausted = true; break; }
    S.cut = false;
    collect = [];
    seenEndpoints = new Set();
    for (let k = 0; k < 12; k++) EP_STACK[0][k] = cube.ep[k];
    CP_STACK[0] = permRankArr(cube.cp, 0, 8, 0);
    dfs(tw0, fl0, sl0, EA0, EB0, 0, d1, -1, -1);
    if (S.cut) break;
    S.d1done = d1;
    collect.sort((x, y) => x.lb - y.lb);
    for (const e of collect) {
      if (d1 + e.lb >= S.bestLen) continue;
      if (nodes >= S.limit) { S.cut = true; break; }
      S.p2calls++;
      const sol2 = phase2Solve(e.cp, e.ud, e.sp, S.bestLen - 1 - d1, Math.min(p2cap, S.limit - nodes));
      if (!sol2) continue;
      const total = simplify(e.path.concat(sol2));
      if (total.length < S.bestLen && verify(S.cube, total)) { S.best = total; S.bestLen = total.length; }
    }
    if (S.cut) break;
    variant.d1next = d1 + 1;
    if (S.truncated) { variant.d1next = d1; break; }
  }
  if (!S.cut && !S.truncated && d1 >= S.bestLen) exhausted = true;
  if (exhausted) variant.d1next = 99;
  return { best: S.best, bestLen: S.bestLen, exhausted, endpoints: S.endpoints, p2calls: S.p2calls, d1done: S.d1done };
}
function firstSolution(cube, budget) {
  const limit = nodes + budget;
  const tw0 = twistOf(cube), fl0 = flipOf(cube), sl0 = sliceOf(cube);
  const path = [];
  let found = null;
  function dfs(tw, fl, sl, depth, d1, prevFace, prevPrevFace) {
    if (found || nodes >= limit) return;
    nodes++;
    const h = h1(tw, fl, sl);
    if (depth + h > d1) return;
    if (depth === d1) {
      if (h !== 0) return;
      let c = cube;
      for (const m of path) c = applyT(c, MOVES[m]);
      const cp = permRankArr(c.cp, 0, 8, 0), ud = permRankArr(c.ep, 0, 8, 0), sp = permRankArr(c.ep, 8, 4, 8);
      const sol2 = phase2Solve(cp, ud, sp, 20, Math.min(4000000, limit - nodes));
      if (sol2) { const t = simplify(path.concat(sol2)); if (verify(cube, t)) found = t; }
      return;
    }
    for (let m = 0; m < 18; m++) {
      if (!axisOk(m, prevFace, prevPrevFace)) continue;
      const ntw = TWIST_M[tw * 18 + m], nfl = FLIP_M[fl * 18 + m], nsl = SLICE_M[sl * 18 + m];
      if (depth + 1 + h1(ntw, nfl, nsl) > d1) continue;
      path.push(m);
      dfs(ntw, nfl, nsl, depth + 1, d1, (m / 3) | 0, prevFace);
      path.pop();
      if (found) return;
    }
  }
  for (let d1 = h1(tw0, fl0, sl0); d1 <= 12 && !found; d1++) dfs(tw0, fl0, sl0, 0, d1, -1, -1);
  return found;
}
function epdbRankPos(p) {
  let rank = 0;
  for (let i = 0; i < 5; i++) {
    let d = p[i];
    for (let j = 0; j < i; j++) if (p[j] < p[i]) d--;
    rank += d * EPDB_W[i];
  }
  return rank;
}
function epdbUnrankPos(rank) {
  const avail = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
  const p = new Array(5);
  for (let i = 0; i < 5; i++) {
    const d = (rank / EPDB_W[i]) | 0;
    rank -= d * EPDB_W[i];
    p[i] = avail.splice(d, 1)[0];
  }
  return p;
}
function buildEPDB(tracked) {
  const rankOfPack = new Int32Array(248832).fill(-1);
  const posOfRank = new Int8Array(95040 * 5);
  for (let r = 0; r < 95040; r++) {
    const p = epdbUnrankPos(r);
    let pack = 0;
    for (let i = 4; i >= 0; i--) { posOfRank[r * 5 + i] = p[i]; pack = pack * 12 + p[i]; }
    rankOfPack[pack] = r;
  }
  const posTrans = new Int32Array(95040 * 18);
  const flipMask = new Uint8Array(95040 * 18);
  const invEp = MOVES.map((t) => { const inv = new Array(12); for (let i = 0; i < 12; i++) inv[t.ep[i]] = i; return inv; });
  for (let r = 0; r < 95040; r++) {
    for (let m = 0; m < 18; m++) {
      let pack = 0, mask = 0;
      for (let i = 4; i >= 0; i--) {
        const np = invEp[m][posOfRank[r * 5 + i]];
        pack = pack * 12 + np;
        if (MOVES[m].eo[np]) mask |= 1 << i;
      }
      posTrans[r * 18 + m] = rankOfPack[pack];
      flipMask[r * 18 + m] = mask;
    }
  }
  const dist = new Uint8Array(95040 * 32).fill(255);
  const start = epdbRankPos(tracked) * 32;
  dist[start] = 0;
  let frontier = new Int32Array(95040 * 32), next = new Int32Array(95040 * 32);
  frontier[0] = start;
  let fn = 1, d = 0;
  while (fn) {
    d++;
    let nn = 0;
    for (let i = 0; i < fn; i++) {
      const st = frontier[i];
      const pr = (st / 32) | 0, ori = st % 32;
      const base = pr * 18;
      for (let m = 0; m < 18; m++) {
        const ns = posTrans[base + m] * 32 + (ori ^ flipMask[base + m]);
        if (dist[ns] === 255) { dist[ns] = d; next[nn++] = ns; }
      }
    }
    const tmp = frontier; frontier = next; next = tmp; fn = nn;
  }
  return { tracked, dist, posTrans, flipMask };
}
function epdbStep(pdb, coord, m) {
  const base = ((coord / 32) | 0) * 18 + m;
  return pdb.posTrans[base] * 32 + ((coord % 32) ^ pdb.flipMask[base]);
}
function epdbCoordFromEp(pdb, ep, eo) {
  const posOf = new Array(12);
  for (let i = 0; i < 12; i++) posOf[ep[i]] = i;
  let ori = 0;
  const p = new Array(5);
  for (let i = 0; i < 5; i++) { p[i] = posOf[pdb.tracked[i]]; if (eo[p[i]]) ori |= 1 << i; }
  return epdbRankPos(p) * 32 + ori;
}
function initFallback() {
  if (fallbackReady) return;
  fallbackReady = true;
  SLICE_SOLVED = sliceOf(solvedCube());
  TWIST_M = buildMoveTable(2187, twistOf, (i) => {
    const c = solvedCube(); let v = i, s = 0;
    for (let k = 0; k < 7; k++) { c.co[k] = v % 3; s += c.co[k]; v = (v / 3) | 0; }
    c.co[7] = (3 - (s % 3)) % 3; return c;
  }, ALL18);
  FLIP_M = buildMoveTable(2048, flipOf, (i) => {
    const c = solvedCube(); let s = 0;
    for (let k = 0; k < 11; k++) { c.eo[k] = (i >> k) & 1; s += c.eo[k]; }
    c.eo[11] = s % 2; return c;
  }, ALL18);
  SLICE_M = buildMoveTable(495, sliceOf, (i) => {
    const c = solvedCube(); const pos = unrankSlice(i); const used = new Set(pos);
    let s = 8, u = 0;
    for (let p = 0; p < 12; p++) c.ep[p] = used.has(p) ? s++ : u++;
    return c;
  }, ALL18);
  CORN_M = buildPermTable(40320, 8, (i) => unperm(i, 8), (m) => MOVES[m].cp, ALL18);
  UDEDGE_M = buildPermTable(40320, 8, (i) => unperm(i, 8), (m) => MOVES[m].ep.slice(0, 8), G1MOVES);
  SLICEP_M = buildPermTable(24, 4, (i) => unperm(i, 4), (m) => MOVES[m].ep.slice(8, 12).map((x) => x - 8), G1MOVES);
  TS_P = bfsPair(2187, TWIST_M, 495, SLICE_M, ALL18, 0, SLICE_SOLVED);
  FS_P = bfsPair(2048, FLIP_M, 495, SLICE_M, ALL18, 0, SLICE_SOLVED);
  TF_P = bfsPair(2187, TWIST_M, 2048, FLIP_M, ALL18, 0, 0);
  CP_P = bfsPair(40320, CORN_M, 24, SLICEP_M, G1MOVES, 0, 0);
  UD_P = bfsPair(40320, UDEDGE_M, 24, SLICEP_M, G1MOVES, 0, 0);
  CP18_P = bfsSingle(40320, CORN_M, ALL18);
  MITM_KEY = new Float64Array(MITM_CAP).fill(-1);
  MITM_VAL = new Int32Array(MITM_CAP);
  MITM_KEY[mitmSlot(0)] = 0; MITM_SIZE = 1;
  let frontier = [0];
  for (let d = 1; d <= MITM_DEPTH; d++) {
    const next = [];
    for (const k of frontier) {
      const sp = k % 24, tmp = (k - sp) / 24, ud = tmp % 40320, cp = (tmp - ud) / 40320;
      for (const m of G1MOVES) {
        const nk = (CORN_M[cp * 18 + m] * 40320 + UDEDGE_M[ud * 18 + m]) * 24 + SLICEP_M[sp * 18 + m];
        const h = mitmSlot(nk);
        if (MITM_KEY[h] === -1) { MITM_KEY[h] = nk; MITM_VAL[h] = d * 32 + invMove(m); MITM_SIZE++; next.push(nk); }
      }
    }
    frontier = next;
  }
  P2_KEY1 = new Int32Array(P2_CAP).fill(-1);
  P2_KEY2 = new Uint8Array(P2_CAP);
  P2_VAL = new Int32Array(P2_CAP);
  P2_SIZE = 0;
  P2K = [];
  for (let d = 0; d < 32; d++) P2K.push(new Int32Array(10 * 5));
  P1K = [];
  for (let d = 0; d < 24; d++) P1K.push(new Int32Array(18 * 7));
  EP_STACK = [];
  for (let d = 0; d < 24; d++) EP_STACK.push(new Int8Array(12));
  CP_STACK = new Int32Array(24);
  EPDB_A = buildEPDB([0, 1, 2, 3, 4]);
  EPDB_B = buildEPDB([5, 6, 7, 8, 9]);
}
function buildVariantsFallback(facelets, orig) {
  const vars = [];
  for (let axis = 0; axis < 3; axis++) {
    const cubeA = axis === 0 ? orig : fromFacelets(variantFacelets(facelets, axis));
    if (!cubeA) continue;
    vars.push({ axis, inverse: false, cube: cubeA, exhausted: false });
    vars.push({ axis, inverse: true, cube: invertCube(cubeA), exhausted: false });
  }
  return vars;
}
function tryVariant(st, v, budget, p2cap) {
  const before = nodes;
  const r = searchVariant(v, st.bestLen, budget, p2cap);
  st.nodes += nodes - before;
  if (r.exhausted) v.exhausted = true;
  if (r.best) {
    const cand = convertSolution(r.best, v, st.orig);
    if (cand && cand.length < st.bestLen) { st.best = cand; st.bestLen = cand.length; }
  }
  return nodes - before;
}
function solveFallback(items, t0) {
  initFallback();
  const states = items.map(({ id, facelets }) => {
    const orig = fromFacelets(facelets);
    const st = { id, facelets, orig, best: null, bestLen: 99, lb: 0, variants: [], nodes: 0 };
    if (orig) {
      if (isSolved(orig)) { st.best = []; st.bestLen = 0; }
      else {
        st.variants = buildVariantsFallback(facelets, orig);
        st.lb = Math.max(...st.variants.map((v) => Math.max(h1(twistOf(v.cube), flipOf(v.cube), sliceOf(v.cube)), EPDB_A.dist[epdbCoordFromEp(EPDB_A, v.cube.ep, v.cube.eo)], EPDB_B.dist[epdbCoordFromEp(EPDB_B, v.cube.ep, v.cube.eo)])));
      }
    }
    return st;
  });
  for (const st of states) {
    if (st.bestLen < 99) continue;
    for (const v of st.variants) {
      tryVariant(st, v, FB_PASS1, 300000);
      if (st.best && st.bestLen <= 18) break;
    }
    if (!st.best) {
      for (const v of st.variants) {
        const before = nodes;
        const sol = firstSolution(v.cube, 2000000);
        st.nodes += nodes - before;
        if (sol) { const cand = convertSolution(sol, v, st.orig); if (cand) { st.best = cand; st.bestLen = cand.length; break; } }
      }
    }
  }
  writeAll(states);
  let pool = FB_POOL;
  while (pool > 0) {
    const open = states.filter((st) => st.variants.length && st.bestLen > st.lb && st.nodes < FB_CAP && st.variants.some((v) => !v.exhausted));
    if (!open.length) break;
    open.sort((a, b) => (b.bestLen - b.lb) - (a.bestLen - a.lb) || (a.id < b.id ? -1 : 1));
    let progressed = false;
    for (const st of open) {
      if (pool <= 0) break;
      let slice = Math.min(FB_SLICE, pool, FB_CAP - st.nodes);
      const vs = st.variants.filter((v) => !v.exhausted);
      const per = Math.max(1, Math.floor(slice / vs.length));
      for (const v of vs) {
        if (slice <= 0) break;
        const used = tryVariant(st, v, Math.min(per, slice), 900000);
        slice -= used; pool -= used;
        if (used > 0) progressed = true;
      }
    }
    if (!progressed) break;
  }
  writeAll(states);
  const cpu = process.cpuUsage(t0);
  for (const st of states) console.error(`${st.id} moves=${st.bestLen} lb=${st.lb} nodes=${st.nodes}`);
  console.error(`totalNodes=${nodes} userMs=${Math.round(cpu.user / 1000)} sysMs=${Math.round(cpu.system / 1000)} maxrssMB=${maxrssMB()} poolLeft=${pool}`);
}
// ---- Entry point -----------------------------------------------------------------
const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
function writeAll(states) {
  for (const st of states) {
    mkdirSync(join(OUTPUT_DIR, st.id), { recursive: true });
    writeFileSync(join(OUTPUT_DIR, st.id, 'solution.txt'), st.best ? st.best.map(moveName).join(' ') + '\n' : '\n');
  }
}
const t0 = process.cpuUsage();
const items = readdirSync(INPUT_DIR).sort().map((id) => ({ id, facelets: readFileSync(join(INPUT_DIR, id, 'cube.txt'), 'utf8').trim() }));
const wasm = loadWasm();
if (wasm) {
  try {
    solveWasm(wasm, items, t0);
  } catch {
    solveFallback(items, t0);
  }
} else {
  solveFallback(items, t0);
}
