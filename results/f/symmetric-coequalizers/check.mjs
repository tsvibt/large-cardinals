// Run with node check.mjs. No dependencies.
// Examples in the note. All mathematical tests are finite exhaustive loops
// on these examples only. Label 0 is the identity of the composition monoid.

function check(ok, ...context) {
  if (!ok) throw new Error(JSON.stringify(context));
}

const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);

function laverTable(size) {
  const table = Array.from({ length: size }, () => Array(size).fill(0));
  for (let j = 0; j < size; j++) table[0][j] = j;
  for (let i = size - 1; i > 0; i--) {
    table[i][1] = (i + 1) % size;
    for (let j = 1; j < size - 1; j++) {
      table[i][j + 1] = table[table[i][j]][table[i][1]];
    }
  }
  return table;
}

function test(size, omit = []) {
  const table = laverTable(size);
  const M = table[0].filter(x => !omit.includes(x));
  const star = (x, y) => table[x][y];
  const le = (x, y) => star(x, star(x, star(x, y))) === 0;
  const lt = (x, y) => !le(y, x);

  for (const x of M) {
    check(star(0, x) === x && star(x, 0) === 0 && le(x, x), "unit or reflexivity", x);
    for (const y of M) {
      check(M.includes(star(x, y)) && (le(x, y) || le(y, x)), "closure or order", x, y);
      for (const z of M) {
        check(!le(x, y) || !le(y, z) || le(x, z), "transitivity", x, y, z);
        check(star(x, star(y, z)) === star(star(x, y), star(x, z)), "LD", x, y, z);
      }
    }
  }

  // These examples already have exactly one root per level.
  const objects = M.filter(x => star(x, x) === 0)
    .sort((x, y) => Number(lt(y, x)) - Number(lt(x, y)));
  const level = Array(size);
  for (const x of M) {
    const roots = objects.filter(i => le(i, x) && le(x, i));
    check(roots.length === 1, "root", x);
    level[x] = roots[0];
  }

  // Evaluate a two-letter word by (11), guarding against cycles.
  function reduce(x, y) {
    const seen = new Set();
    while (x !== 0 && y !== 0) {
      const key = x * size + y;
      check(!seen.has(key), "cycle", x, y);
      seen.add(key);
      [x, y] = [star(x, y), x];
    }
    return x || y;
  }
  const product = table.map(() => []);
  for (const x of M) for (const y of M) product[x][y] = reduce(x, y);
  const mul = (x, y) => product[x][y];
  for (const x of M) for (const y of M) {
    check(mul(star(x, y), x) === mul(x, y), "application", x, y);
    for (const z of M) {
      check(mul(x, mul(y, z)) === mul(mul(x, y), z), "associativity", x, y, z);
      check(star(mul(x, y), z) === star(x, star(y, z)), "composition", x, y, z);
      check(star(x, mul(y, z)) === mul(star(x, y), star(x, z)), "action", x, y, z);
    }
  }

  // Typed arrows and transport as in section 4.
  const arrows = table.map(() => []);
  for (const X of objects) for (const Y of objects) {
    arrows[X][Y] = M.filter(f => mul(Y, f) === f && mul(f, X) === f);
  }
  const hom = (X, Y) => arrows[X][Y];
  const push = (Y, f, u) => mul(Y, star(f, u));
  let arrowCount = 0;
  function isEpi(Y, f) {
    for (const Z of objects) {
      const post = hom(Y, Z);
      if (new Set(post.map(g => mul(g, f))).size !== post.length) return false;
    }
    return true;
  }
  for (const X of objects) {
    check(hom(X, X).includes(X), "identity", X);
    for (const u of hom(X, X)) check(push(X, X, u) === u, "identity transport", X, u);
    for (const Y of objects) {
      const epis = hom(X, Y).filter(f => isEpi(Y, f));
      check(same(epis, le(Y, X) ? [Y] : []), "epis", X, Y, epis);
      if (le(Y, X)) check(hom(Y, X).includes(Y) && mul(Y, Y) === Y, "section", X, Y);
      for (const f of hom(X, Y)) {
        arrowCount++;
        check(push(Y, f, X) === Y, "unital transport", X, Y, f);
        for (const u of hom(X, X)) {
          const v = push(Y, f, u);
          check(hom(Y, Y).includes(v) && mul(v, f) === mul(f, u), "transport", X, Y, f, u);
          for (const w of hom(X, X)) {
            check(push(Y, f, mul(u, w)) === mul(v, push(Y, f, w)), "homomorphism", f, u, w);
          }
          for (const Z of objects) for (const g of hom(Y, Z)) {
            check(hom(X, Z).includes(mul(g, f)), "typed composition", f, g);
            check(push(Z, g, v) === push(Z, mul(g, f), u), "functor", f, g, u);
          }
        }
      }
    }
  }

  // Test universal properties by trying actual factorizations through
  // the quotient arrow (label I). Do not use formulas (5), (6) or (15).
  function factors(I, Z, h) {
    return hom(I, Z).filter(k => mul(k, I) === h);
  }
  function coeq(X, f, g) {
    const choices = objects.filter(I => {
      if (!le(I, X) || mul(I, f) !== mul(I, g)) return false;
      for (const Z of objects) for (const h of hom(X, Z)) {
        if (mul(h, f) === mul(h, g) && factors(I, Z, h).length !== 1) return false;
      }
      return true;
    });
    check(choices.length === 1, "coequalizer", X, f, g, choices);
    return choices[0];
  }
  function coim(X, f) {
    const I = objects.find(J => le(J, X) && factors(J, X, f).length > 0);
    check(I !== undefined, "coimage", X, f);
    return I;
  }

  const triple = x => [level[x], level[star(x, x)], level[star(x, star(x, x))]];
  const increasing = seq => seq.every((x, i) => i === 0 || lt(seq[i - 1], x));
  function full(x, [a, b, c, d]) {
    return same(triple(x), [a, b, c]) && M.every(y => !lt(y, c) || lt(star(x, y), d));
  }

  // Allow d = top in this local comparison. Only the F marks must avoid top.
  const fromTable = new Set();
  for (const t of M) for (const d of objects) {
    const quad = [...triple(t), d];
    if (increasing(quad) && full(t, quad)) {
      check(hom(d, d).includes(mul(d, t)), "typed restriction", d, t);
      fromTable.add(quad.join());
    }
  }
  const fromCategory = new Set();
  const examples = [];
  let endoCount = 0;
  for (const d of objects) for (const x of hom(d, d)) {
    endoCount++;
    const powers = [d];
    for (let i = 1; i <= 4; i++) powers.push(mul(x, powers[i - 1]));
    check(powers[3] === powers[4], "stability", d, x);
    const q = [0, 1, 2, 3].map(i => coeq(d, powers[i], powers[i + 1]));
    const reversed = [3, 2, 1, 0].map(i => coim(d, powers[i]));
    if (increasing(q)) {
      examples.push({ d, x, powers, q, reversed });
      if (same(q, reversed)) {
        fromCategory.add(q.join());
        // Lift into every larger corner as in section 2. Both the
        // projection and the section have label d. Recompute the
        // preorder and levels from that corner's own transport.
        for (const T of objects.filter(T => le(d, T))) {
          const end = hom(T, T);
          const apply = (f, u) => push(T, f, u);
          const below = (f, u) => apply(f, apply(f, apply(f, u))) === T;
          const g = mul(d, mul(x, d));
          check(end.includes(g), "typed lift", T, d, x);
          for (const u of end) for (const v of end) {
            check(below(u, v) === le(u, v), "corner order", T, u, v);
          }
          const b = apply(g, g);
          const c = apply(g, b);
          check(same([level[g], level[b], level[c], d], q), "lift trajectory", T, d, x);
          for (const y of end) {
            if (!below(c, y)) check(!below(d, apply(g, y)), "lift domain", T, d, x, y);
          }
        }
      }
    }
    for (const t of M) {
      const quad = [...triple(t), d];
      if (increasing(quad) && full(t, quad) && mul(d, t) === x) {
        check(same(quad, q) && same(quad, reversed), "restriction", d, t, x);
      }
    }
  }
  check(same([...fromTable].sort(), [...fromCategory].sort()), "quadruple sets");
  if (size === 32) {
    // The four ordinary marks are the valuation levels 0, 1, 2, 4.
    const marks = [1, 2, 4, 16].map(n => objects.find(i => i !== 0 && (i & -i) === n));
    check(increasing(marks) && lt(marks[3], 0), "marks", marks);
    for (let i = 0; i < 4; i++) {
      const wanted = marks.filter((_, j) => i !== j);
      check(M.some(t => same(triple(t), wanted)), "triple", wanted);
    }
    check(full(17, marks) && fromCategory.has(marks.join()), "four marks", marks);
  }
  console.log(JSON.stringify({ labels: M.length, objects, arrowCount, endoCount,
    quadruples: [...fromCategory], examples }, null, 2));
}

test(8);
test(16);
test(32, [1]);
