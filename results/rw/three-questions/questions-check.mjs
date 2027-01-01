// node questions-check.mjs
// Finite local checks of the reductions. No enumeration of game strategies.
function assert(ok) { if (!ok) throw Error("check failed") }
function prescriptions(depth,min=0) {
  if (!depth) return [{q:3}]
  const out=[]
  for (let q=min;q<=3;++q) {
    const sub=prescriptions(depth-1,q)
    for (const l of sub) for (const r of sub) out.push({q,l,r})
  }
  return out
}
function realize(node,bits="") {
  const {q,l,r}=node
  if (!l) return [bits]
  const leaves=[...realize(l,bits+"0".repeat(l.q-q)),
                ...realize(r,bits+"1".repeat(r.q-q))]
  for (let i=0;i<3;++i)
    assert(leaves.every(w=>w[i]===leaves[0][i])===(i<q))
  return leaves
}
const trees=prescriptions(3)
for (const t of trees) realize(t,"0".repeat(t.q))
let cells=0,seed=1225
function rand(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed}
// For width 2 use reproducible samples, inspecting all 2^10 completions.
for(let trial=0;trial<256;++trial) {
  const color=Array.from({length:16},()=>rand()>>>30)
  for(let first=0;first<32;++first) {
    const h=new Set([0,1,2,3].map(t=>color[((first&3)<<2)|t])).size
    function f(t) {
      let y=(t^(t>>1))&1
      for(let i=1;i<h;++i)y^=(t>>(1+i))&1
      return y
    }
    for(let i=0;i<5;++i) {
      for(let t=0;t<32;++t)
        assert((f(t)!==f(t^(1<<i)))===(i<h+1))
    }
    ++cells
  }
}
let jumps=0
function clock(B,i,t) {
  if(t===1)return 4
  if(t<B||t<i)return 3
  return (i%2?3:2)-Number(t>=B+i)
}
for(let B=2;B<=128;B+=2) {
  for(let t=2;t<=384;++t)for(let i=1;i<=256;++i) {
    if(t%2===0&&i%2===0) assert(clock(B,i,t)%2||clock(B,i-1,t)%2)
    if(t%2&&t>=B&&i%2) {
      if(i<=B) assert(clock(B,i,t)%2===0||(i>1&&clock(B,i-1,t)%2===0))
      else assert(clock(B,B,t)%2===0||t>=2*B)
    }
    ++jumps
  }
}
let budgets=0
for(let k=1;k<=10000;++k) {
  const L=10*(k+1)**2+1,A=2+Math.ceil(Math.log2(L-1))
  assert(A+5*k+2+k*(k-1)/2<=L-5)
  assert(2*k+10<=L-5)
  assert(BigInt(L-5)*BigInt(L+1)<=BigInt(L)**2n-4n*BigInt(L))
  ++budgets
}
console.log({profiles:trees.length,cells,jumps,budgets})
