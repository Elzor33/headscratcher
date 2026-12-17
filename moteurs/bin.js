// Bascule engine: binary grid with balance, no-triple, =/≠ links
function binSolve(n,giv,links,limit,budget){// giv: Int8Array(-1 empty,0,1); links: [{a,b,eq}]
 const N=n*n,g=Int8Array.from(giv),h=n/2,L=Array.from({length:N},()=>[]);for(const l of links){L[l.a].push(l);L[l.b].push(l)}
 const sols=[];let nodes=0,ab=false;
 function okAt(c){const r=(c/n)|0,q=c%n,v=g[c];
  // triples
  for(const[d,lim,pos]of[[1,n,q],[n,n,r]]){for(let s=-2;s<=0;s++){const p0=pos+s;if(p0<0||p0+2>=lim)continue;const a=c+s*d;if(g[a]===v&&g[a+d]===v&&g[a+2*d]===v)return false}}
  // counts
  let r0=0,r1=0,c0=0,c1=0;for(let i=0;i<n;i++){const x=g[r*n+i];if(x===0)r0++;else if(x===1)r1++;const y=g[i*n+q];if(y===0)c0++;else if(y===1)c1++}
  if(r0>h||r1>h||c0>h||c1>h)return false;
  for(const l of L[c]){const o=l.a===c?l.b:l.a;if(g[o]>=0&&((g[o]===v)!==l.eq))return false}
  return true}
 function dfs(c){if(ab)return;if(++nodes>budget){ab=true;return}
  while(c<N&&g[c]>=0)c++;if(c===N){sols.push(Array.from(g));return}
  for(const v of [0,1]){g[c]=v;if(okAt(c))dfs(c+1);g[c]=-1;if(sols.length>=limit||ab)return}}
 for(let c=0;c<N;c++)if(g[c]>=0&&!okAt(c))return{sols:[],ab:false};
 dfs(0);return{sols,ab}}
function binFull(n){const N=n*n;for(;;){const g=new Int8Array(N).fill(-1);// random fill via randomized solver
  const order=[];let ok=false;
  (function rec(c){if(ok)return;if(c===N){ok=true;return}for(const v of Math.random()<.5?[0,1]:[1,0]){g[c]=v;const t=binSolve(n,g,[],1,4000);if(t.sols.length){rec(c+1);if(ok)return}g[c]=-1}})(0);
  if(ok)return Array.from(g)}}
const BLV={facile:{n:6,extra:3,lk:.25,adv:false},moyen:{n:6,extra:0,lk:.3,adv:false},difficile:{n:6,extra:0,lk:.35,adv:true},expert:{n:8,extra:0,lk:.3,adv:true}};
function binGenerate(level){const D=BLV[level],n=D.n,N=n*n,sol=binFull(n);
 const edges=[];for(let c=0;c<N;c++){if(c%n<n-1)edges.push([c,c+1]);if(c+n<N)edges.push([c,c+n])}
 const links=edges.filter(()=>Math.random()<D.lk).map(([a,b])=>({a,b,eq:sol[a]===sol[b]}));
 const giv=Int8Array.from(sol);let L=links.slice();
 const items=[...Array(N).keys()].map(c=>({t:'c',c})).concat(L.map(l=>({t:'l',l}))).sort(()=>Math.random()-.5);
 for(const it of items){let ok;
  if(it.t==='c'){giv[it.c]=-1;ok=binHuman(n,giv,L,D.adv).done;if(!ok)giv[it.c]=sol[it.c]}
  else{const L2=L.filter(x=>x!==it.l);ok=binHuman(n,giv,L2,D.adv).done;if(ok)L=L2}}
 const empty=[];for(let c=0;c<N;c++)if(giv[c]<0)empty.push(c);empty.sort(()=>Math.random()-.5);
 for(let k=0;k<D.extra&&k<empty.length;k++)giv[empty[k]]=sol[empty[k]];
 return{n,sol,giv:Array.from(giv),links:L,t4:binHuman(n,giv,L,D.adv).t4}}
// ---- human-style solver: only sound single-step deductions ----
const SYMN=['disque','losange'];
function binLines(n){const L=[];for(let i=0;i<n;i++){L.push({c:[...Array(n)].map((_,j)=>i*n+j),name:'Ligne '+(i+1)});L.push({c:[...Array(n)].map((_,j)=>j*n+i),name:'Colonne '+(i+1)})}return L}
function binStep(n,v,links,adv){const lines=binLines(n),h=n/2;
 // T1 pairs and gaps
 for(const ln of lines){const c=ln.c;for(let j=0;j<n;j++){
  if(j+1<n&&v[c[j]]>=0&&v[c[j]]===v[c[j+1]]){const s=SYMN[v[c[j]]]+'s';
   if(j+2<n&&v[c[j+2]]<0)return{c:c[j+2],val:1-v[c[j]],why:`${ln.name} : deux ${s} côte à côte, la case suivante prend l'autre symbole.`};
   if(j-1>=0&&v[c[j-1]]<0)return{c:c[j-1],val:1-v[c[j]],why:`${ln.name} : deux ${s} côte à côte, la case précédente prend l'autre symbole.`}}
  if(j+2<n&&v[c[j]]>=0&&v[c[j]]===v[c[j+2]]&&v[c[j+1]]<0)return{c:c[j+1],val:1-v[c[j]],why:`${ln.name} : une case vide entre deux ${SYMN[v[c[j]]]}s, elle prend l'autre symbole.`}}}
 // T2 links
 for(const l of links){for(const[a,b]of[[l.a,l.b],[l.b,l.a]])if(v[a]>=0&&v[b]<0)return{c:b,val:l.eq?v[a]:1-v[a],why:`Lien ${l.eq?'=':'≠'} : cette case ${l.eq?'reprend le même symbole que':'prend le symbole opposé à'} sa voisine.`}}
 // T3 balance
 for(const ln of lines){for(const s of[0,1]){const k=ln.c.filter(x=>v[x]===s).length;if(k===h){const e=ln.c.find(x=>v[x]<0);if(e!=null)return{c:e,val:1-s,why:`${ln.name} : elle a déjà ses ${h} ${SYMN[s]}s, le reste est en ${SYMN[1-s]}s.`}}}}
 if(!adv)return null;
 // T4 line enumeration (+ links inside the line)
 for(const ln of lines){const c=ln.c,E=c.filter(x=>v[x]<0);if(!E.length)continue;const inL=links.filter(l=>c.includes(l.a)&&c.includes(l.b));
  let and=null;const t=c.map(x=>v[x]);
  for(let m=0;m<(1<<E.length);m++){E.forEach((x,i)=>t[c.indexOf(x)]=(m>>i)&1);
   if(t.filter(x=>x===0).length!==h)continue;let ok=true;for(let j=0;j+2<n&&ok;j++)if(t[j]===t[j+1]&&t[j]===t[j+2])ok=false;
   for(const l of inL)if((t[c.indexOf(l.a)]===t[c.indexOf(l.b)])!==l.eq)ok=false;if(!ok)continue;
   if(!and)and=t.slice();else for(let j=0;j<n;j++)if(and[j]!==t[j])and[j]=-2}
  if(and)for(const x of E){const j=c.indexOf(x);if(and[j]>=0)return{c:x,val:and[j],why:`${ln.name} : en essayant les façons de compléter cette ligne, cette case vaut toujours ${SYMN[and[j]]}.`}}}
 return null}
function binHuman(n,giv,links,adv){const v=Array.from(giv);let steps=0,t4=0;for(;;){const s=binStep(n,v,links,adv);if(!s)break;if(s.why.includes('en essayant'))t4++;v[s.c]=s.val;steps++}return{done:v.every(x=>x>=0),v,t4}}

if(typeof module!=='undefined')module.exports={binGenerate,binSolve,binHuman,binStep};
function binPick(level,k){let b=null;for(let i=0;i<(k||4);i++){const g=binGenerate(level);if(!b||(level==='facile'||level==='moyen'?g.giv.filter(x=>x>=0).length>b.giv.filter(x=>x>=0).length:g.t4>b.t4))b=g}return b}
if(typeof module!=='undefined')module.exports.binPick=binPick;
