// Run with node triples.mjs. No dependencies.
// Ignore both interval tests and the cube condition. Only check for all
// increasing triples on five valuation levels in the classical tables.
function check(ok) { if (!ok) throw new Error("assertion failed"); }

function search(n) {
  const N = 2**n;
  const val = i => i === 0 ? n : 31 - Math.clz32(i & -i);
  const rows = new Array(N);
  function product(x,y) {
    if (x === 0) return y;
    const row = rows[x];
    return row[(y - 1) & (row.length - 1)];
  }
  // Store one period, starting in column 1. Entry 0 ends the period.
  for (let x = N - 1; x >= 1; --x) {
    const first = (x + 1) % N;
    let z = first;
    const row = [first];
    while (z !== 0) {
      check(z > x);
      z = product(z, first);
      row.push(z);
    }
    check((row.length & (row.length - 1)) === 0);
    rows[x] = row;
  }

  const key = (a,b,c) => (a*n + b)*n + c;
  const triples = new Set();
  for (let x = 1; x < N; ++x) {
    const a = val(x);
    const b = val(product(x, 2**a));
    if (b === n) continue;
    const c = val(product(x, 2**b));
    if (c < n) triples.add(key(a,b,c));
  }
  // Independent recursion check on the small tables, including invariance
  // of output valuation under changes to the input of the same valuation.
  if (n <= 9) {
    for (let x = 1; x < N; ++x) {
      for (let y = 1; y < N; ++y) {
        check(val(product(x,y)) === val(product(x, 2**val(y))));
        check(product(x,(y+1)%N) === product(product(x,y),(x+1)%N));
      }
    }
  }

  const counts = [0,0,0,0,0,0];
  function visit(marks) {
    const k = marks.length - 1, last = marks[k];
    for (let j = 1; j < k; ++j) {
      for (let i = 0; i < j; ++i) {
        if (!triples.has(key(marks[i],marks[j],last))) return;
      }
    }
    ++counts[k+1];
    if (k === 4) return;
    for (let next = last+1; next < n; ++next) visit([...marks, next]);
  }
  for (let start = 0; start < n; ++start) visit([start]);
  check(counts[3] === triples.size);
  return counts;
}

for (let n = 1; n <= 18; ++n) {
  const counts = search(n);
  console.log({n, triples:counts[3], fours:counts[4], fives:counts[5]});
  check(counts[5] === 0);
}
