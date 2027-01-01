// Run with node uniform-check.mjs. No dependencies.
const check = b => { if (!b) throw Error("failed assertion") }
const seq = n => Array.from({length:n},(_,i)=>i)
const bit = (x,j) => (x>>j)&1

// Every subset of the 16 words of length four. First bit least significant.
function offers() {
  let total=0
  for (let p of [0,1]) for (let set=1;set<(1<<16);++set) {
    const xs=seq(16).filter(x=>bit(set,x))
    function fits(y) {
      return xs.every(x=>{
        if (x===y) return true
        let a=x^y, h=0
        while (!(a&1)) { a>>=1; ++h }
        return h%2===p
      })
    }
    if (!xs.every(fits) || seq(16).some(y=>!bit(set,y)&&fits(y))) continue
    ++total
    check(xs.length===4)
    for (const x of xs) for(let j=1;j<=4;++j) {
      const branch=xs.some(y=>((x^y)&((1<<j)-1))===(1<<(j-1)))
      check(branch===(j%2!==p))
    }
  }
  return total
}

// At global Even, the A-claim exposes a B strategy, while the B-claim
// exposes an A strategy. Check all even-bit policies on five physical bits.
function crossing() {
  let total=0
  for(let a=0;a<64;++a) for(let b=0;b<64;++b) for(let dummy of [0,1]) {
    const reply=(s,x,y)=>[bit(s,x),bit(s,2+2*x+y)]
    const x1=bit(b,dummy), y1=bit(a,x1)
    const x2=reply(b,dummy,y1)[1], y2=reply(a,x1,x2)[1]
    const A=[x1,reply(a,x1,x2)[0],x2,reply(a,x1,x2)[1],0]
    const B=[dummy,reply(b,dummy,y1)[0],y1,reply(b,dummy,y1)[1],y2]
    check(A.slice(0,4).join("")===B.slice(1).join(""))
    ++total
  }
  return total
}

// Strategy addresses start at 1. Recompute every prefix from the
// stated number of bits, for all tables and free bits through depth 4.
function decodeTest() {
  let count=0
  for(let n=1;n<=4;++n) {
    const len=(1<<n)-1
    for(let code=0;code<(1<<len);++code)
      for(let bits=0;bits<(1<<(n>>1));++bits) {
        let u=0
        for (let i=1;i<=n;++i) {
          const a=(1<<(i-1))+u
          check(a<=(1<<i)-1)
          const digit=i%2?bit(code,a-1):bit(bits,i/2-1)
          u=2*u+digit
          const cropped=code&((1<<((1<<i)-1))-1)
          let v=0
          for (let h=1;h<=i;++h)
            v=2*v+(h%2 ? bit(cropped,(1<<(h-1))+v-1) : bit(bits,h/2-1))
          check(u===v)
          ++count
        }
      }
  }
  return count
}

// Check monotonicity, complementary counts, and the two cut inequalities
// on every small row, marker, selector and interior physical level.
function markers() {
  let count=0
  for(let N=5;N<=18;++N) {
    const n=N>>1, m=n-1
    for(let r=0;r<(1<<m);++r) for(let b=0;b<=n;++b) {
      const first=seq(m).find(i=>i+2>b && bit(r,i))
      for(const early of [false,true]) {
        let oldA=3,oldB=3
        for(let t=2;t<N;++t) {
          const j=t>>1
          const test=early ? j<=b : first!==undefined && first+2<=j
          const A=early ? (test?3:2) : (test?1:2)
          const B=early ? (test?2:1) : (test?2:3)
          check(A<=oldA && B<=oldB && (A%2)!==(B%2))
          check(Boolean(A%2)===test)
          oldA=A; oldB=B
          if(j>b && A%2) check(!early && first!==undefined && first+2<=j)
          if(j>b && !early && B%2)
            for(let i=1;i<=m;++i) if(b<i+1 && i+1<=j) check(!bit(r,i-1))
          ++count
        }
      }
    }
  }
  return count
}
console.log({offers:offers(),crossings:crossing(),decodes:decodeTest(),markers:markers()})
