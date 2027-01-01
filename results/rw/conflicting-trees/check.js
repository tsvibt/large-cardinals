// Run as node check.js. No dependencies. Throws on any failed check.
function check(ok) { if (!ok) throw Error("check failed") }
function words(q, d) {
  let w=[[]]
  for (let i=0;i<d;i++) w=w.flatMap(x=>Array.from({length:q},(_,j)=>x.concat(j)))
  return w
}
function meet(x,y) {
  return x.every((a,j)=>a<0||y[j]<0||a===y[j])
}
const q=6, big=words(q,4)
const patterns=['00**','*10*','1*1*','011*','100*']
// In the first three cells the fourth coordinate, too, is fixed.
// The star among the first three is the one free coordinate.
function classify(x) {
  const i=patterns.findIndex(s=>x.every((a,j)=>s[j]==='*'||Number(s[j])===a%2))
  check(i>=0)
  return x.map((a,j)=>j===patterns[i].indexOf('*')?-1:a)
}
const cells=[...new Map(big.map(x=>[String(classify(x)),classify(x)])).values()]
check(cells.length===q**3)
check(cells.every(a=>a.filter(x=>x<0).length===1))
for (let i=0;i<cells.length;i++) for(let j=0;j<i;j++) check(!meet(cells[i],cells[j]))
for(let j=0;j<4;j++) check(cells.some(c=>c[j]<0))
function recover(x,C) {
  const z=[-1,-1,-1,-1]
  let probes=0,passes=0
  while(true){
    const alive=C.filter(c=>meet(z,c))
    check(alive.length)
    if(alive.some(c=>c.every((a,j)=>a<0||a===z[j])))return [probes,passes]
    const block=[]
    for(const c of alive) if(block.every(b=>meet(b,c)))block.push(c)
    const needed = j=>block.some(b=>b[j]>=0)
    for(let j=0;j<4;j++)if(z[j]<0&&needed(j)){z[j]=x[j];probes++}
    passes++
    check(passes<=3)
    for(const c of alive.filter(c=>meet(c,z)))
      check(c.filter((a,j)=>a>=0&&z[j]<0).length<=3-passes)
  }
}
function test(C,mult){
  const runs=big.map(x=>{
    check(C.filter(c=>meet(x,c)).length===mult)
    return recover(x,C)
  })
  return [C.length,runs.length,Math.max(...runs.map(a=>a[0])),Math.max(...runs.map(a=>a[1]))]
}
const extra=words(q,2).map(x=>x.concat(-1,-1))
console.log("cells, assignments, max probes, max passes", test(cells,1),test(cells.concat(extra),2))
// All 4-colorings for n=1, d=1, k=2. Digits 0,1,2,3 in low-bit order.
// A tree fixes the root pair R and one child pair P at x in R.
// Only t=1 can work. For each R, incompatibility forces a common x.
const pairs=words(4,2).filter(([a,b])=>a<b)
const odd=([a,b])=>a%2===b%2
let counts=new Map()
for(const c of words(4,4)){
  function good(R,x,P){return odd(R)&&odd(P)&&c[x]===c[x^2]}
  const canWin=pairs.some(R=>R.every(x=>pairs.some(P=>good(R,x,P))))
  let maxBad=0
  for(const R of pairs){
    let largest=0
    const bad=R.flatMap(x=>pairs.filter(P=>!good(R,x,P)).map(P=>[x,P]))
    // A pairwise conflicting subfamily in this root block fixes a single x.
    for (const x of R) largest=Math.max(largest,bad.filter(([y])=>y===x).length)
    maxBad+=largest
  }
  check(canWin===(maxBad<36))
  counts.set(maxBad,1+(counts.get(maxBad)||0))
}
console.log("maximum bad family size -> number of colorings", [...counts])
