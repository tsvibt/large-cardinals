// node check.mjs
// A row is a dense array on its initial domain. In a filled table e comes last.
const range = n => Array.from({length: n}, (_, i) => i);
const check = (ok, ...why) => {
  if (!ok) throw Error(JSON.stringify(why));
};

// Direct test of (1), with equality of domains.
function law(rows) {
  const n = rows.length;
  for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) {
    const s = rows[i][j];
    for (let k = 0; k < n; k++) {
      const v = rows[j][k], w = rows[i][k];
      const lhs = v === undefined ? undefined : rows[i][v];
      const rhs = s === undefined || w === undefined ? w : rows[s][w];
      if (lhs !== rhs) return false;
    }
  }
  return true;
}

function fill(rows) {
  const n = rows.length;
  return [...rows.map(row => range(n + 1).map(i => row[i] ?? n)), range(n + 1)];
}

function ld(T) {
  const e = T.length - 1;
  for (let i = 0; i <= e; i++) for (let j = 0; j <= e; j++) {
    for (let k = 0; k <= e; k++) {
      if (T[i][T[j][k]] !== T[T[i][j]][T[i][k]]) return false;
    }
  }
  return true;
}

function operations(T) {
  const e = T.length - 1, P = range(e + 1);
  const le = (x, y) => T[x][T[x][T[x][y]]] === e;
  const lt = (x, y) => le(x, y) && !le(y, x);
  const tie = (x, y) => le(x, y) && le(y, x);
  const root = x => T[x][x] === e;
  return {e, P, le, lt, tie, root};
}

// Test the original definition on the specified subalgebra and marked labels.
function checkF(T, carrier, marks) {
  const {e, le, lt, tie} = operations(T);
  const has = new Set(carrier);
  check(has.has(e), "unit missing");
  for (const x of carrier) {
    check(T[e][x] === x && T[x][e] === e && le(x, x), "unit/reflexivity", x);
    for (const y of carrier) {
      check(has.has(T[x][y]) && (le(x, y) || le(y, x)), "closure/order", x, y);
      for (const z of carrier) {
        check(!le(x, y) || !le(y, z) || le(x, z), "transitivity", x, y, z);
        check(T[x][T[y][z]] === T[T[x][y]][T[x][z]], "LD", x, y, z);
      }
    }
  }
  marks.forEach((m, i) => {
    check(has.has(m) && lt(m, e) && (!i || lt(marks[i - 1], m)), "mark", m);
  });
  for (const a of marks) for (const b of marks) if (lt(a, b)) {
    for (const c of marks) if (lt(b, c)) {
      const choices = carrier.filter(x =>
        tie(x, a) && tie(T[x][x], b) && tie(T[x][T[x][x]], c));
      check(choices.length, "triple", a, b, c);
      for (const d of marks) if (lt(c, d)) {
        check(choices.some(x => carrier.every(y => !lt(y, c) || lt(T[x][y], d))),
          "full domain", a, b, c, d);
      }
    }
  }
}

function reverse(rows, marks) {
  const n = rows.length;
  const typed = (i, c, d) => rows[i].length === c && rows[i].every(y => y < d);
  check(rows.every(row => row.length <= n && row.every(y =>
    Number.isInteger(y) && 0 <= y && y < n)), "array shape");
  check(law(rows), "partial law");
  marks.forEach((m, j) => {
    check(0 <= m && m < n && typed(m, m, m) && (!j || marks[j - 1] < m), "mark", m);
  });

  const T = fill(rows);
  const {P, e, le, lt, tie} = operations(T);
  const S = P.filter(x => P.some(r => T[r][x] === e && le(x, r)));
  for (const x of S) for (const y of P) {
    check(S.includes(T[y][x]), "ambient closure", y, x);
    const inclusion = P.every(t => T[t][x] !== e || T[t][y] === e);
    check(le(x, y) === inclusion, "equation (9)", x, y);
  }
  for (const m of marks) {
    check(S.includes(m) && S.every(y => le(m, y) === (m <= y)), "boundary", m);
  }
  const hits = [];
  for (const a of marks) for (const b of marks) if (a < b) {
    for (const c of marks) for (const d of marks) if (b < c && c < d) {
      const choices = range(n).filter(i => a < i && i < b && typed(i, c, d)
        && rows[i][a] === b && rows[i][b] === c);
      check(choices.length, "missing witness", a, b, c, d);
      for (const i of choices) {
        check(S.includes(i) && tie(i, a) && tie(T[i][i], b) && tie(T[i][T[i][i]], c),
          "trajectory", a, b, c, d, i);
        check(S.every(y => !lt(y, c) || lt(T[i][y], d)), "unmarked input", i);
      }
      hits.push({quad: [a,b,c,d], choices});
    }
  }
  checkF(T, S, marks.slice(0, -1));
  return {retainedLabels: S.length, hits};
}

function exhaustive(n) {
  const options = [[]];
  for (let k = 0; k < n; k++) {
    const previous = options.filter(row => row.length === k);
    for (const row of previous) for (const y of range(n)) options.push([...row, y]);
  }
  let lists = 0, valid = 0, proper = 0;
  function visit(rows) {
    if (rows.length < n) {
      for (const row of options) visit([...rows, row]);
      return;
    }
    lists++;
    const ok = law(rows);
    check(ok === ld(fill(rows)), "filling the blanks", rows);
    if (!ok) return;
    valid++;
    const marks = range(n).filter(m => rows[m].length === m && rows[m].every(y => y < m));
    // For n <= 3 the quadruple condition is vacuous, so all these marks can be used.
    const {retainedLabels} = reverse(rows, marks);
    if (retainedLabels < n + 1) proper++;
  }
  visit([]);
  console.log(JSON.stringify({n, lists, valid, proper}));
}

for (let n = 0; n <= 3; n++) exhaustive(n);
const example = [
  [], [4,4,4,4], [6,6,6,6], [4,5,4,5,6,6],
  [0,0,0,0], [0,2,0,2,6,6], [0,1,0,1,4,4], [0,1,2,3,4,5,6]
];
console.log(JSON.stringify({example: reverse(example, [0,4,6,7])}));

// Forward test. Compute exactly the equivalence closure in section 1.2,
// then explicitly check compatibility with multiplication on both sides.
function forward(T, marks) {
  const {P, e, root, tie, lt} = operations(T);
  checkF(T, P, marks);
  const parent = [...P];
  const find = x => parent[x] === x ? x : find(parent[x]);
  const join = (x, y) => { parent[find(x)] = find(y); };
  const roots = P.filter(root);
  for (const r of roots) for (const t of roots) if (tie(r, t)) {
    join(r, t);
    for (const y of P) join(T[r][y], T[t][y]);
  }
  const eq = (x, y) => find(x) === find(y);
  for (const x of P) for (const y of P) if (eq(x, y)) {
    check(tie(x, y), "changed levels", x, y);
    for (const z of P) {
      check(eq(T[x][z], T[y][z]) && eq(T[z][x], T[z][y]), "congruence", x, y, z);
    }
  }

  const ordered = P.filter(x => x !== e && find(x) === x).sort((x, y) => {
    if (lt(x, y)) return -1;
    if (lt(y, x)) return 1;
    return Number(root(y)) - Number(root(x)) || y - x;
  });
  const index = x => ordered.indexOf(find(x));
  for (const x of ordered) {
    check(ordered.filter(y => root(y) && tie(x, y)).length === 1, "canonical root", x);
  }
  const rows = ordered.map(x => {
    const full = ordered.map(y => index(T[x][y]));
    const row = full.filter(t => t >= 0);
    check(row.every((v, j) => full[j] === v), "noninitial domain", x);
    return row;
  });
  const marked = marks.map(m => ordered.findIndex(y => tie(y, m)));
  const result = reverse(rows, marked);
  console.log(JSON.stringify({labels: P.length, rows: rows.length, marked, result}));
}

// Original 31-label witness: remove 1 from the Laver table modulo 32.
// Use representatives 31,30,28,16 of valuation levels 0,1,2,4.
const A = range(32).map(() => Array(32).fill(0));
A[0] = range(32);
for (let i = 31; i > 0; i--) {
  A[i][1] = (i + 1) % 32;
  for (let j = 1; j < 31; j++) A[i][j + 1] = A[A[i][j]][A[i][1]];
}
const labels = [...range(32).slice(2), 0];
const T = labels.map(x => labels.map(y => labels.indexOf(A[x][y])));
const marks = [31,30,28,16].map(x => labels.indexOf(x));
forward(T, marks);

// Give every ordinary label two copies to make root identification nontrivial.
// The added unit row acts identically. Every other product uses the first copy.
const oldUnit = T.length - 1, newUnit = 2 * oldUnit;
const forget = i => Math.floor(i / 2);
const doubled = range(newUnit + 1).map(i => range(newUnit + 1).map(j =>
  i === newUnit ? j : 2 * T[forget(i)][forget(j)]));
forward(doubled, marks.map(i => 2 * i + 1));

// More stringent case for section 1.2. Nonunit products inherit the
// left factor's copy number, so tied roots can have different rows.
// This exercises the (ry,ty) generators of the congruence.
const colored = range(newUnit + 1).map(i => range(newUnit + 1).map(j => {
  if (i === newUnit) return j;
  const v = T[forget(i)][forget(j)];
  return v === oldUnit ? newUnit : 2 * v + (i % 2);
}));
check(range(oldUnit).some(i => T[i][i] === oldUnit &&
  colored[2*i].some((v, j) => v !== colored[2*i + 1][j])), "no distinct tied root rows");
forward(colored, marks.map(i => 2 * i + 1));
