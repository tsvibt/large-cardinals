// Run with node matrix-check.mjs. These are checks of finite proof steps.
function check(value) {
  if (!value) throw new Error("check failed")
}
const seq = n => Array.from({length:n},(_,i)=>i)
const pop = x => { let m=0; while (x) { x&=x-1; ++m } return m }
function lcp(x,y) {
  check(x!==y)
  return 31-Math.clz32((x^y)&-(x^y)) // low bit first
}
function parities(xs) {
  const seen=new Set()
  xs.forEach((x,i)=>xs.slice(i+1).forEach(y=>seen.add(lcp(x,y)%2)))
  return seen
}
function projected(xs,shift) {
  // Length four to length three. For the shift retain the
  // smaller first bit available and delete it.
  const initial=Math.min(...xs.map(x=>x&1))
  return [...new Set(shift ? xs.filter(x=>(x&1)===initial).map(x=>x>>1)
                           : xs.map(x=>x&7))]
}
function offers() {
  const H=[[],[]]
  let families=0, crossings=0, excess=0
  for (let code=0;code<65536;++code) {
    const count=pop(code)
    if(count!==4 && count!==5) continue
    const xs=seq(16).filter(i=>code&(1<<i)), ps=parities(xs)
    if(count===5) { ++excess; check(ps.size===2); continue }
    ++families
    if(ps.size===2) continue
    const p=[...ps][0]
    H[p].push(xs)
    for (let shift=0;shift<2;++shift) {
      const out=projected(xs,shift), goal=p^shift
      check(out.length===(goal?2:4))
      check(parities(out).size===1 && parities(out).has(goal))
    }
  }
  for (const p of [0,1]) for (const x of H[p]) for (const y of H[p]) {
    ++crossings
    const a=projected(x,0), b=projected(y,1)
    check(a.filter(z=>b.includes(z)).length===1)
  }
  return {families,excess,homogeneous:H.map(h=>h.length),crossings}
}

// All decreasing palette-size profiles of length N-1 ending at 1.
// Check that the three delays give legitimate node sizes, disagree
// across opposite claims at EVEN t, and recover THREE levels at ODD t.
function threeDelays() {
  let profiles=0, tested=0
  for (let N=2;N<=80;N+=2) {
    const guard=t=>t===1?4:t===N?1:t===2?3:t===3?2:1
    for(let t=1;t<=N;++t) check((guard(t)%2===t%2)===(t>=5 && t%2===1))
    for(let i=0;i<=N-2;++i) for(let j=i;j<=N-2;++j) {
      ++profiles
      const h=t=>t<=i?3:t<=j?2:1
      const sizes=(t,delay,shift)=>{
        if(t===1) return 4
        if(t===N) return 1
        const level=Math.max(1,t-(t%2?delay:2))
        check(level>=1 && level<=N-1 && level+shift<=t)
        return h(level)+shift
      }
      for (let t=2;t<=N;++t) {
        ++tested
        for(let a=1;a<=3;++a) for(let shift=0;shift<=1;++shift)
          check(sizes(t,a,shift)<=sizes(t-1,a,shift))
        if(t%2===0 && t<N) {
          for(let a=1;a<=3;++a) for(let b=1;b<=3;++b)
            check(sizes(t,a,0)+1===sizes(t,b,1))
        }
        if(t>=5 && t%2===1) for(let shift=0;shift<=1;++shift)
          for(let a=1;a<=3;++a) check(sizes(t,a,shift)===h(t-a)+shift)
      }
    }
  }
  return {profiles,tested}
}
function budgets() {
  let cases=0
  for(let d=1;d<=200;++d) for(let r=1;r<=200;++r) {
    ++cases
    const K=d+r+8
    check((K-d)+r*(d+1)+4*K<=K*K)
  }
  return cases
}
console.log({offers:offers(),delays:threeDelays(),budgets:budgets()})
