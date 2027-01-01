// Exhaustive two-round timing check. Run with node check-swap.mjs.
// Words are little-endian. A sees j opponent bits, B sees j+1.
function policies(rounds, first) {
  const offset = first ? 0 : 1;
  const width = (1 << rounds) - 1;
  const count = 1 << (width << offset);
  return Array.from({ length: count }, (_, code) =>
    Array.from({ length: 1 << rounds }, (_, w) => {
      let output = 0;
      for (let j = 0; j < rounds; j++) {
        const mask = (1 << (j + offset)) - 1;
        const index = mask - offset + (w & mask);
        output |= ((code >> index) & 1) << j;
      }
      return output;
    }));
}

const bits2 = [0, 1, 2, 3];
const bits3 = [0, 1, 2, 3, 4, 5, 6, 7];
const first = policies(2, true);
const second = policies(2, false);
const shiftedFirst = policies(3, true);
let checked = 0;

for (let code = 0; code < 65536; code++) {
  const payoff = (x, y) => (code >> (4 * x + y)) & 1;
  const swapped = (x, y) => !payoff(y, x >> 1);
  const a = first.some(r => bits2.every(y => payoff(r[y], y)));
  const b = second.some(r => bits2.every(x => !payoff(x, r[x])));
  if (a === b) throw Error("original determinacy " + code);
  let winsFirst = false, winsSecond = false;
  // x has a dummy initial bit. The final y reply is irrelevant.
  for (const r of shiftedFirst) {
    if (!bits2.every(y => swapped(r[y], y))) continue;
    if (!b || !bits2.every(x => !payoff(x, r[x] >> 1)))
      throw Error("drop initial bit " + code);
    winsFirst = true;
    checked++;
  }
  for (const r of second) {
    if (!bits3.every(x => !swapped(x, r[x & 3]))) continue;
    if (!a || !bits2.every(y => payoff(r[(y << 1) & 3], y)))
      throw Error("pad initial bit " + code);
    winsSecond = true;
    checked++;
  }
  if (winsFirst !== b || winsSecond !== a) throw Error("swap " + code);
}
if (checked !== 583680) throw Error("unexpected count " + checked);
console.log("65536 payoffs and " + checked + " winning policy instances checked");
