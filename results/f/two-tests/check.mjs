// Run with node check.mjs. No dependencies.
function check(ok) { if (!ok) throw new Error("assertion failed"); }
const n=7, N=2**n;
const A=Array.from({length:N},()=>new Array(N).fill(0));
for(let j=0;j<N;j++) A[0][j]=j;
for(let i=N-1;i>0;i--){
  A[i][1]=(i+1)%N;
  for(let j=2;j<N;j++) A[i][j]=A[A[i][j-1]][(i+1)%N];
}
const val=i=>i===0?n:31-Math.clz32(i&-i);
function generate(gens){
  const seen=new Set([0,...gens]);
  for(const i of seen) for(const j of seen) {
    seen.add(A[i][j]); seen.add(A[j][i]);
  }
  return [...seen].sort((x,y)=>x-y);
}
const H=generate([2,3]);
function act(x,i){
  const w=H.find(y=>val(y)===i); check(w!==undefined);
  return val(A[x][w]);
}
function isRow(x,a,b,c){ return val(x)===a&&act(x,a)===b&&act(x,b)===c; }
const list=[0,1,2,4,6], below=(X,c)=>[...new Set(X.map(val).filter(i=>i<c))].sort((x,y)=>x-y);
for(const x of H){
  check(A[0][x]===x&&A[x][0]===0);
  for (const y of H) {
    check(H.includes(A[x][y]));
    check((A[x][A[x][A[x][y]]]===0)===(val(x)<=val(y)));
    check(val(A[x][y])===act(x,val(y)));
    for(const z of H) check(A[x][A[y][z]]===A[A[x][y]][A[x][z]]);
  }
}
const roots=list.map(i=>H.find(x=>val(x)===i&&A[x][x]===0));
check(roots.every(x=>x!==undefined));
for(const x of [3,2]){
  const sub=generate([x,...roots]), levels=below(sub,4);
  check(isRow(x,x===3?0:1,2,4));
  check(levels.every(i=>act(x,i)<6));
  console.log({x,levels,action:[0,1,2,3].map(i=>act(x,i))});
}
const pool=H.filter(y=>isRow(y,1,2,4));
check(H.length===54&&pool.length===4&&pool.every(y=>act(y,3)>=6));
check(H.filter(x=>isRow(x,0,2,4)).every(x=>act(x,1)===3));
console.log({size:H.length,roots,pool,poolAt3:pool.map(y=>act(y,3)),jointLevels:below(H,4)});
check(isRow(3,0,2,4)&&act(3,act(3,1))<6&&act(3,3)<6);
