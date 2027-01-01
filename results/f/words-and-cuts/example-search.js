// Exploratory search for a four-length illustration using subalgebras
// of standard Laver tables. Run with node example-search.js [maxExponent].
// The run n=5,...,18 in V8 did not find an example. This is a restricted
// search, not an exclusion of examples in any of those tables. We keep
// just one candidate per orbit type and period, try ambient valuation
// levels, and limit the size of the closure. A hit is a candidate only.
// The final exponents can be slow. Use 12 for a quicker test.
"use strict";
function search(n){
 const N=2**n,val=x=>x?31-Math.clz32(x&-x):n;

 const A=Array(N), op=(i,j)=>i?A[i][j%A[i].length]:j;

 const cand=[];

 for(let i=N-1;i>0;i--){
   let w=[0],x=(i+1)%N;

   while(x){w.push(x);
x=op(x,(i+1)%N)}
   A[i]=w;

   let a=val(i),b=val(op(i,i)),c=val(op(i,op(i,i)));

   if(c<n&&op(i,op(i,op(i,i)))===0)cand.push([a,b,c,i,Math.log2(w.length)]);

 }
 const M={};

 for(let [a,b,c,i,l] of cand){let key=[a,b,c];
if(!M[key])M[key]=[];
if(!M[key].some(t=>t[1]===l))M[key].push([i,l]);
}
 function closure(W){let S=new Set([0,...W]);
let l=-1;
while(l<S.size){l=S.size;
for(let x of S)for(let y of S)S.add(op(x,y));
if(S.size>1500)return null}return [...S];
}
 for(let a=0;a<n;a++)
for(let b=a+1;b<n;b++)
for(let c=b+1;c<n;c++)
for(let d=c+1;d<n;d++)
{
   let Q=[[a,b,c],[a,b,d],[a,c,d],[b,c,d]].map(key=>M[key]?.filter(([i,l])=>l>key[1]));

   if(Q.some(w=>!w||w.length===0))continue;

   for(let p of Q[0])for(let q of Q[1])for(let r of Q[2])for(let s of Q[3]){
    let t=[p,q,r,s];
let S=closure(t.map(e=>e[0]));
 if(!S)continue;

    if(t.some(([i,l],j)=>S.some(x=>val(x)<(j?d:c)&&(val(x)>=l||(!j&&val(op(i,x))>=d)))))continue;

    if(!S.every(x=>op(x,op(x,op(x,x)))===0))continue;

    const order=S.filter(Boolean).sort((r,t)=>val(r)-val(t)||t-r);

    const rows=order.map(i=>order.map(j=>op(i,j)).filter(Boolean).map(u=>order.indexOf(u)));
let chosen=[order.find(x=>val(x)===a),order.find(x=>val(x)===b),...t.map(p=>p[0])].map(i=>order.indexOf(i));
return {n,marks:[a,b,c,d],t,count:S.length,order,rows,chosen}
   }
 }
 return {n,num:cand.length}
}
for(let n=5;n<=Number(process.argv[2]||12);n++){
  const a=search(n);
  console.log(a);
  if(a.rows)break;
}
