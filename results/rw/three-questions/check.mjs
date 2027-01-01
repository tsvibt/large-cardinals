// Run with node check.mjs. No dependencies.
// Exhaustive small checks of the reductions, not of the unbounded sentence.
const check = (ok) => { if (!ok) throw new Error("failed assertion") }
const pop = (x) => { let n = 0; while (x) { x &= x - 1; ++n } return n }
const bit = (i) => 1 << (i - 1)                  // positions start at 1
const through = (i) => (1 << i) - 1
const range = (i,j) => through(j) & ~through(i) // (i,j]
const list = (n) => Array.from({length:n},(_,i) => i+1)

// Actual leaf colorings on two tracks at height three. First track supplies
// every possible causal row of one word. Second track sets b at its first 1.
// Tree children are numbered 0..3 by the two new bits.
function paletteChecks() {
  let leaves = 0
  for (let table=0; table<1<<14; ++table) {
    function visit(t,u,v,palette) {
      if (t===3) {
        ++leaves
        check(palette.length===1)
        return 1<<palette[0]
      }
      let union = 0
      for (let j=0; j<4; ++j) {
        const a = 2*u+(j>>1), b = 2*v+(j&1), s = t+1
        let count = 3
        for (let h=1; h<=s; ++h) {
          const prefix = a>>(s-h)
          const hit = (table>>((1<<h)-2+prefix))&1
          if (count===2 && hit) count = 1
          if (count===3 && ((b>>(s-h))&1)) count = 2
        }
        if (s===3) count=1
        check(count<=palette.length)
        const child = list(count).map(i=>palette[(j+i-1)%palette.length])
        const seen = visit(s,a,b,child)
        check(pop(seen)===count)
        union |= seen
      }
      check(union===palette.reduce((a,c)=>a|(1<<c),0))
      return union
    }
    check(visit(0,0,0,[0,1,2])===7)
  }
  return leaves
}

// Test every terminal candidate set with at least two levels and all rows
// on the logical time scale. In a valid history these sets only shrink.
function inverseChecks() {
  let cases=0
  for (let N=2; N<=10; ++N) {
    const n=N>>1
    for (let S=1; S<=through(N); ++S) {
      if (pop(S)<2) continue
      const t=list(N).find(i=>S&bit(i))
      for (let b=1; b<=N; ++b) {
        check((S&bit(b))!==S) // singleton cannot be even on two levels
        if (b<=t && !(S&bit(b))) check(t>=b+1)
      }
      for (let row=0; row<1<<n; ++row) {
        for (let b=1; b<=N; ++b) {
          const hit=list(n).find(h=>2*h>b && (row&bit(h)))
          const even=range(b-1,hit===undefined ? N-1 : 2*hit-1)
          if ((S&even)===S) { // quiet
            check(b<=t && (b>>1)<=(t>>1))
            check(!(row&range(b>>1,t>>1)))
          }
          if (!(S&even) && !(b%2) && b<=t) { // previously live, b=2p
            check(hit!==undefined && (b>>1)<hit && 2*hit<=t)
            check(row&range(b>>1,hit))
          }
          ++cases
        }
      }
    }
  }
  return cases
}

// Pigeonhole proof with two old results. Exhaust every nonincreasing
// possible-color count on ten inspected columns, including leaf size one.
function forwardChecks() {
  let cases=0
  const masks=[]
  for (let a=0; a<=9; ++a) for (let b=a; b<=9; ++b) {
    const sizes=list(10).map(i=>i<=a ? 3 : i<=b ? 2 : 1)
    for (const parity of [0,1]) {
      let stable=0, correct=0
      for (const i of list(5)) {
        const u=sizes[2*i-2], v=sizes[2*i-1]
        if (u===v) stable |= bit(i)
        if (u%2===parity && v%2===parity) correct |= bit(i)
      }
      check(pop(stable)>=3)
      // Within a stable pair, a successful inspection requires this parity.
      masks.push({stable,correct})
    }
  }
  for (const x of masks) for (const y of masks) {
    ++cases
    check(x.stable & y.stable)
    if (x.stable===x.correct && y.stable===y.correct)
      check(x.correct & y.correct)
  }
  return cases
}

// The one-switch alternative: an early and a late test, sampled on two
// consecutive disjoint intervals (l,u], (u,v].
function switchChecks() {
  let cases=0
  for (let N=3; N<=9; ++N) for (let row=0; row<1<<N; ++row)
    for (let l=0; l<N-1; ++l) for (let u=l+1; u<N; ++u)
      for (let v=u+1; v<=N; ++v) for (let b=0; b<=N; ++b) {
        const left=range(l,u), right=range(u,v), early=through(b)
        const h=list(N).find(i=>i>b && (row&bit(i)))
        const late=h ? range(h-1,N) : 0
        if (b<=u) {
          check(!(early&right))
          if ((late&left) && (late&right)) check(row&range(b,u))
        }
        if (!((early|late)&(left|right))) {
          check(b<=l && !(row&range(b,v)))
        }
        ++cases
      }
  return cases
}
console.log({leaves:paletteChecks(),inverse:inverseChecks(),forward:forwardChecks(),switches:switchChecks()})
