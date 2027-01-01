// Run with node check.js. No dependencies.
"use strict";
function assert(x) {if (!x) throw Error("check failed")}
function enumerate(n) {
  const e=n, id=Array.from({length:n+1},(_,i)=>i), rows=[];
  function grow(r) {
    rows.push([...r,...Array(n+1-r.length).fill(e)]);
    if(r.length<n)for(let i=0;i<n;i++)grow([...r,i]);
  }
  grow([]);
  let list=Array(n+1).fill(null);
  list[e]=id;
  let ld=0,cubic=0,checks=0;
  function valid(i,j) {
    const a=list[i],b=list[j],c=list[a[j]],p=new Map();
    for(let x=0;x<=n;x++){
      const v=a[b[x]],u=a[x];
      if(c){if(c[u]!==v)return false}
      else if((u===e&&v!==e)||(p.has(u)&&p.get(u)!==v))return false;
      else p.set(u,v);
    }
    // The as yet unfilled row must extend this partial prescription.
    if(!c&&Math.min(...[...p.keys()].filter(l=>p.get(l)===e))<
       Math.max(...[...p.keys()].filter(l=>p.get(l)!==e)))return false;
    return true;
  }
  function dfs(d) {
    if(d===n) {
      ld++;
      let total=true;
      for(let i=0;i<=n;i++) {
        const a=list[i],D=x=>list[x][x];
        assert(a[a[a[i]]]===D(D(D(i))));
        if(a[a[a[i]]]!==e){total=false;continue}
        assert(list.some((b,t)=>b[t]===e&&id.every(x=>a[a[a[x]]]===b[x])));
        checks++;
      }
      if(total)cubic++;
      return;
    }
    for(const r of rows) {
      list[d]=r;
      let ok=true;
      for(let i=0;i<=d&&ok;i++) for(let j=0;j<=d;j++)
        if(!valid(i,j)){ok=false;break}
      if(ok)dfs(d+1);
    }
    list[d]=null;
  }
  dfs(0);
  return {n,ld,cubic,checks};
}
for (const n of [3,4]) console.log(enumerate(n));
function checkTable(rows,selected){
  const n=rows.length,e=n,X=Array.from({length:n+1},(_,i)=>i);
  const op=(x,y)=>x===e?y:(rows[x][y]??e),D=x=>op(x,x);
  for(const x of X) {
    assert(D(D(D(x)))===e);
    for(const y of X) for(const z of X)
      assert(op(x,op(y,z))===op(op(x,y),op(x,z)));
  }
  const S=selected.map(i=>rows[i]), lengths=[...new Set(S.map(w=>w.length))];
  for(const w of S)for(const b of lengths) if(w.length<b)assert(w.every(y=>y<b));
  for(const a of lengths)for(const b of lengths)for(const c of lengths)
    if(a<b&&b<c)assert(S.some(w=>w.length===c&&w[a]===b&&w[b]===c));
  console.log({n,lengths});
}
const rows=[[],[4,4,4,4],[6,6,6,6],[4,5,4,5,6,6],[0,0,0,0],[0,2,0,2,6,6],[0,1,0,1,4,4],[0,1,2,3,4,5,6]];
checkTable(rows,[0,4,3]);
// Prefix recursion on all binary prefix sets with both letters through height 3.
function shapes(h) {
  if (!h) return [[],['']];
  const sub=shapes(h-1), out=[[]];
  for (const x of sub) for (const y of sub)
    out.push(["", ...x.map(s=>"0"+s), ...y.map(s=>"1"+s)]);
  return out;
}
let total=0,pass=0;
for (const a of shapes(2).slice(1)) for (const b of shapes(2).slice(1)) {
  const W=new Set(["",...a.map(s=>"0"+s),...b.map(s=>"1"+s)]);
  const mul=(x,y)=>{
    if(!x||!y)return y;
    if(y.length===1)return W.has(x+y)?x+y:"";
    return mul(mul(x,y.slice(0,-1)),mul(x,y.slice(-1)));
  };
  let edge=true,ld=true;
  for(const x of W)for(const y of W) {
    for(const g of "01") if(!W.has(y+g)&&mul(mul(x,y),mul(x,g))) edge=false;
    for(const z of W)if(mul(x,mul(y,z))!==mul(mul(x,y),mul(x,z)))ld=false;
  }
  assert(edge===ld);
  total++; if(edge)pass++;
}
console.log({total,pass});

// Standalone check for the preliminary RW note.
let profiles=0;
for(let s=1;s<=16;s++) for(let code=0;code<2**s;code++){
  const all=(1<<s)-1,left=b=>(2<<b)-1,right=b=>all^((1<<b)-1);
  const sets=Array.from({length:s},(_,b)=>((code>>b)&1)?left(b):right(b));
  if(!sets.some(x=>sets.some(y=>(x|y)===all))) throw Error("Odd escaped");
  for(let b=0;b<s;b++) if((left(b)&right(b))!==(1<<b)) throw Error("Even escaped");
  profiles++;
}
console.log({profiles});
