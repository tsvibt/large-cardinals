// Run with node check.mjs. Finite regression tests for the proof.
function check(ok, why) {
  if (!ok) throw new Error(why);
}
const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
function laver(n) {
  const N = 2 ** n, A = Array.from({length:N}, (_,i) => i), T = [A];
  for (let i = N-1; i >= 1; --i) {
    T[i] = [0];
    for (let j = 0; j < N-1; ++j) T[i][j+1] = T[T[i][j]][(i+1) % N];
  }
  return {A, m:(x,y) => T[x][y]};
}
function generated(m,seeds) {
  const H = new Set(seeds);
  for (const x of H) for (const y of H) {
    H.add(m(x,y));
    H.add(m(y,x));
  }
  return [...H];
}
function ld(A,m) {
  const index = new Map(A.map((v,i) => [v,i]));
  const T = A.map(x => A.map(y => {
    const k = index.get(m(x,y));
    check(k !== undefined, "closure");
    return k;
  }));
  for (const row of T) for (let j = 0; j < A.length; ++j) {
    const left = T[j], right = T[row[j]];
    for (let k = 0; k < A.length; ++k)
      if (row[left[k]] !== right[row[k]]) throw new Error("left distributivity");
  }
}

// The distinguished element is 0 throughout. No identity assumption here.
function inspect({A,m}) {
  ld(A,m);
  const s = x => m(x,x), C = A.filter(i => s(i) === 0);
  C.sort((a,b) => a === b ? 0 : m(a,b) === 0 ? -1 : 1);
  for (const [i,a] of C.entries()) for (const [j,b] of C.entries())
    check((m(a,b) === 0) === (i <= j), "root order");
  function good(x,[a,b,c,d]) {
    const t = m(x,C[C.indexOf(c)-1]);
    return m(a,x) === 0 && m(x,a) === b && m(x,b) === c &&
           C.includes(t) && C.indexOf(t) < C.indexOf(d);
  }
  // Count each four-set of roots with its diagonal multiplicities.
  const w = C.map(t => A.filter(x => s(x) === t).length);
  let success = 0;
  for (let i = 0; i < C.length; ++i)
    for (let j = i+1; j < C.length; ++j)
      for (let k = j+1; k < C.length; ++k)
        for (let l = k+1; l < C.length; ++l)
          if (A.some(x => good(x,[C[i],C[j],C[k],C[l]])))
            success += 24*w[i]*w[j]*w[k]*w[l];
  return {C,good,s,success};
}

const base = laver(7), ex = inspect(base);
check(same(ex.C,[127,126,124,120,112,96,64,0]), "root chain");
const result = [125,10,8,0].map(ex.s);
check(same(result,[126,124,112,0]) && ex.good(2,result), "example");
check(base.m(2,120) === 64 && ex.success === 2923776, "count");
console.log("Example:",ex.success,"successful draws out of",base.A.length ** 4);

// A small subalgebra in which the original row really needs clipping.
const m = laver(9).m, A = generated(m,[0,16,8,24,56,96]);
const plain = inspect({A,m});
const draws = [8,24,56,96], Q = draws.map(plain.s);
check(A.length === 64 && same(Q,[496,480,448,384]), "second example");
const [a,b,c,d] = Q, x = 16, t = m(x,c), z = m(t,x);
check(plain.good(x,Q) && t === 256 && z === 272, "original row");
check(plain.good(z,Q) && m(z,c) === 0, "clipped row");
for (const i of plain.C.slice(0,plain.C.indexOf(c)))
  check(m(x,i) === m(z,i), "changed lower image");

function copies(labels,count) {
  const B = A.slice(), projection = new Map(A.map(y => [y,y]));
  let next = 512;
  for (const y of labels) for (let i = 0; i < count; ++i) {
    B.push(next);
    projection.set(next++,y);
  }
  // Precompute to keep exhaustive enumeration of triples inexpensive.
  const T = [];
  for (const u of B) {
    T[u] = [];
    for (const v of B)
      T[u][v] = u === 0 ? v : m(projection.get(u),projection.get(v));
  }
  return {A:B,m:(u,v) => T[u][v]};
}
const enlarged = copies(draws,A.length), enlargedTest = inspect(enlarged);
check(same(enlargedTest.C,plain.C) && enlargedTest.good(x,Q), "changed roots");
check(enlargedTest.success >= 24 * A.length ** 4, "lost favorable draws");
console.log("Copying:",A.length,"to",enlarged.A.length,"labels, same roots.");

// Let the distinguished row act on three extra copies by a 2-cycle with a tail.
// J is neither injective nor idempotent. All old products stay unchanged.
const ext = copies([8],3), J = y => ({512:513,513:512,514:512}[y] ?? y);
const nonunit = (u,v) => u === 0 ? J(v) : ext.m(u,v);
const test = inspect({A: ext.A,m:nonunit});
check(same(test.C,plain.C) && test.good(x,Q), "nonunit example");
check(J(J(512)) !== J(512) && J(513) === J(514), "trivial J");
const rep = y => y >= 512 ? 512 : y;
const B = [...new Set(ext.A.map(rep))];
const norm = (u,v) => rep(nonunit(u,v));
for (const u of ext.A) for (const v of ext.A)
  check(norm(u,v) === norm(rep(u),rep(v)), "orbit congruence");
const normalized = inspect({A:B,m:norm});
check(same(normalized.C,plain.C) && normalized.good(x,Q), "normalization");
check(B.every(y => norm(0,y) === y), "left unit");
console.log("Normalization:",ext.A.length,"to",B.length,"labels.");

// Reconstruct the comparison and all lower images.
const sq = normalized.s, S = B.filter(y => sq(sq(sq(y))) === 0);
const {C} = inspect({A:S,m:norm});
const r = new Map();
for (const y of S) {
  const G = new Set(generated(norm,[y]));
  r.set(y,C.find(i => G.has(i)));
}
const rank = y => C.indexOf(r.get(y));
check(same(C,plain.C) && S.includes(z) && !S.includes(x), "short part");
for (const u of S) for (const v of S) {
  const cut = norm(u,norm(u,norm(u,v)));
  check((cut === 0) === (rank(u) <= rank(v)), "comparison (9)");
  check(r.get(norm(u,v)) === norm(u,r.get(v)), "action (10)");
}
check(r.get(z) === a && r.get(sq(z)) === b && r.get(sq(sq(z))) === c, "triple");
const lower = S.filter(y => rank(y) < rank(c));
check(lower.every(y => rank(norm(z,y)) < rank(d)), "full domain");
console.log("Clipping:",x,"to",z,"with",S.length,"short labels and",lower.length,"lower inputs.");

// Check (5) in a table with two genuinely different roots at each proper level.
// Double the nonzero labels of A_5 minus 1, copying the left tag on each
// nonzero product of a proper row. The identity preserves its right argument.
{
  const table = laver(5), base = table.A.slice(2);
  const D = [0,...base,...base.map(y => y+32)];
  const op = (u,v) => {
    if (u === 0) return v;
    const product = table.m(u%32,v%32);
    return product === 0 ? 0 : product + (u >= 32 ? 32 : 0);
  };
  const cut = (u,v) => op(u,op(u,op(u,v)));
  ld(D,op);
  // The valuation of the untagged residue gives the original levels.
  const level = u => u === 0 ? 5 : Math.log2((u%32) & -(u%32));
  for (const u of D) for (const v of D)
    check((cut(u,v) === 0) === (level(u) <= level(v)), "input preorder");
  const roots = D.filter(y => op(y,y) === 0);
  const parent = new Map(D.map(y => [y,y]));
  const find = u => parent.get(u) === u ? u : find(parent.get(u));
  function join(u,v) { parent.set(find(u),find(v)); }
  for (const u of roots) for (const v of roots) if (level(u) === level(v)) {
    join(u,v);
    for (const y of D) join(op(u,y),op(v,y));
  }
  const E = [...new Set(D.map(find))], prod = (u,v) => find(op(u,v));
  for (const u of D) for (const v of D) {
    check(prod(u,v) === prod(find(u),find(v)), "congruence (5)");
    check(level(u) === level(find(u)), "levels preserved");
  }
  const {C} = inspect({A:E,m:prod});
  check(E.length === 45 && same(C.map(level),[0,1,2,3,4,5]), "canonical roots");
  console.log("Root quotient:",D.length,"to",E.length,"labels,",C.length,"roots.");
}
