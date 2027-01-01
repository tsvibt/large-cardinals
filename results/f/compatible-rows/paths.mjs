// Run with node paths.mjs. All indices use valuation levels.
function check(ok) { if (!ok) throw new Error("failed check"); }
function table(n) {
  const N=2**n, top=n;
  const A=Array.from({length:N},()=>new Uint16Array(N));
  for(let j=0;j<N;j++) A[0][j]=j;
  for(let i=N-1;i>0;i--){
    A[i][1]=(i+1)%N;
    for(let j=2;j<N;j++) A[i][j]=A[A[i][j-1]][(i+1)%N];
  }
  const val=i=>i===0?n:31-Math.clz32(i&-i);
  const action=A.map(row=>Array.from({length:n+1},(_,i)=>val(row[i===n?0:1<<i])));
  const root=i=>i===n?0:N-(1<<i);
  for(let i=0;i<=n;i++)check(val(root(i))===i&&A[root(i)][root(i)]===0);
  for(let x=0;x<N;x++)for(let y=0;y<N;y++)check(val(A[x][y])===action[x][val(y)]);
  const rows=[];
  for(let x=1;x<N;x++){
    const a=val(x), b=action[x][a], f=action[x][b];
    if(f===n||action[x][f]!==n)continue;
    for(let s=f+1;s<=n;s++){
      const g=A[root(s)][x];
      check(A[root(s)][g]===g);
      rows.push({g,a,b,f,s});
    }
  }
  function closure(gens) {
    const H=new Set([0,...gens]);
    for(const i of H) for(const j of H){
      H.add(A[i][j]); H.add(A[j][i]);
    }
    return H;
  }
  function probes(G,c){
    return Array.from(new Set([c,...G.flatMap(({a,b,f,s})=>[a,b,f,s])])).sort((x,y)=>x-y);
  }
  function paths(G,c,B){
    const start=root(c), seen=new Map([[start,[]]]);
    let best=-1, record=[], first=-1;
    for(const [u,path] of seen){
      for(const i of B) {
        const t=action[u][i];
        if(t<c && t>best) {
          best=t; record=[path,i,t];
          if(path.length<=1)first=t;
        }
      }
      for(const {g,b,s} of G){
        if(action[u][b]===n || action[u][s]!==n)continue;
        const next=A[u][g];
        if(!seen.has(next))seen.set(next,[...path,g]);
      }
    }
    return {first,best,record};
  }
  return {rows,probes,paths,closure,action,root,val,A,top};
}

function testFamily(T,G,c) {
  const {probes,paths,closure,root,val}=T;
  const B=probes(G,c);
  const H=closure([...B.map(root),...G.map(x=>x.g)]);
  const m=Math.max(...Array.from(H,val).filter(i=>i<c));
  const result=paths(G,c,B);
  check(m===result.best);
  return {B,size:H.size,...result};
}

// Exhaust pairs of different descriptors in the size-128 table.
{
  const T=table(7), rows=Array.from(new Map(T.rows.map(z=>[z.g+":"+z.s,z])).values());
  let count=0;
  for(let i=0;i<rows.length;i++)for(let j=0;j<i;j++){
    for(const c of new Set([rows[i].f, rows[j].f])){
      testFamily(T,[rows[i],rows[j]],c);
      ++count;
    }
  }
  console.log({descriptors:rows.length,count});
}

// Partial family, no assumption that all triples are present.
{
  const T=table(12);
  const {A,action,rows,root,val,closure}=T;
  const G=[rows.find(x=>x.g===2063&&x.s===11),rows.find(x=>x.g===4067&&x.s===5)];
  const [g,h]=G.map(x=>x.g);
  const result=testFamily(T,G,8);
  const H=closure([...result.B.map(root),g,h]);
  check(H.size===49);
  for(const x of H) {
    check(A[0][x]===x&&A[x][0]===0);
    for(const y of H){
      check(H.has(A[x][y]));
      check((A[x][A[x][A[x][y]]]===0)===(val(x)<=val(y)));
      for(const z of H)check(A[x][A[y][z]]===A[A[x][y]][A[x][z]]);
    }
  }
  for(const {g:x,f,s} of G){
    const m=testFamily(T,G,f).first;
    check(action[x][m]<s);
  }
  check(result.first===6&&result.best===7&&action[g][7]===12);
  check(action[A[A[root(8)][g]][h]][5]===7);
  console.log({G,result,product:A[g][h],actions:[g,h,A[g][h]].map(x=>action[x])});
}
