// Ariane engine: random Hamiltonian path + uniqueness solver
function rnd(a){return Math.floor(Math.random()*a)}
function nbrs(n){const N=n*n,a=[];for(let c=0;c<N;c++){const r=(c/n)|0,q=c%n,l=[];if(r>0)l.push(c-n);if(r<n-1)l.push(c+n);if(q>0)l.push(c-1);if(q<n-1)l.push(c+1);a.push(l)}return a}
function hamPath(n,NB){const p=[];for(let r=0;r<n;r++)for(let q=0;q<n;q++)p.push(r*n+(r%2?n-1-q:q));
 const N=n*n,pos=new Int32Array(N);let it=N*N*4;
 while(it--){if(Math.random()<.5)p.reverse();for(let i=0;i<N;i++)pos[p[i]]=i;
  const e=p[N-1],l=NB[e],m=l[rnd(l.length)];const i=pos[m];if(i===N-2)continue;
  let a=i+1,b=N-1;while(a<b){const t=p[a];p[a]=p[b];p[b]=t;a++;b--}}
 if(Math.random()<.5)p.reverse();return p}
function solve(n,NB,clue,K,limit,budget){const N=n*n,vis=new Uint8Array(N),path=[];let start=-1,end=-1;
 for(let c=0;c<N;c++){if(clue[c]===1)start=c;if(clue[c]===K)end=c}
 const sols=[];let nodes=0,aborted=false;const st=new Int32Array(N);
 function ok(h){// connectivity + degree
  for(let c=0;c<N;c++){if(vis[c])continue;let d=0;for(const x of NB[c])if(!vis[x]||x===h)d++;if(d<(c===end?1:2))return false}
  let cnt=0,sp=0,seen=new Uint8Array(N);for(const x of NB[h])if(!vis[x]&&!seen[x]){seen[x]=1;st[sp++]=x}
  while(sp){const c=st[--sp];cnt++;for(const x of NB[c])if(!vis[x]&&!seen[x]){seen[x]=1;st[sp++]=x}}
  return cnt===N-path.length}
 function dfs(h,nk){if(aborted)return;if(++nodes>budget){aborted=true;return}
  if(path.length===N){if(h===end&&nk>K)sols.push(path.slice());return}
  if(h===end)return;if(!ok(h))return;
  for(const x of NB[h]){if(vis[x])continue;const k=clue[x];if(k&&k!==nk)continue;
   vis[x]=1;path.push(x);dfs(x,k?nk+1:nk);path.pop();vis[x]=0;if(sols.length>=limit||aborted)return}}
 vis[start]=1;path.push(start);dfs(start,2);return{sols,aborted,nodes}}
const DIFF={facile:{n:5,extra:4,w:0,tr:false},moyen:{n:6,extra:1,w:.06,tr:false},difficile:{n:7,extra:0,w:.1,tr:true},expert:{n:8,extra:0,w:.12,tr:true}};
function nbW(n,walls){const NB=nbrs(n),k=new Set(walls.map(([a,b])=>a<b?a+','+b:b+','+a));return NB.map((l,c)=>l.filter(x=>!k.has(c<x?c+','+x:x+','+c)))}
function generate(level){const D=DIFF[level],n=D.n,N=n*n,NB0=nbrs(n);
 for(let attempt=0;attempt<30;attempt++){
 const p=hamPath(n,NB0),idx=new Set([0,N-1]),pos=new Int32Array(N);p.forEach((c,i)=>pos[c]=i);
 const walls=[];for(let c=0;c<N;c++)for(const x of NB0[c])if(x>c&&Math.abs(pos[c]-pos[x])!==1&&Math.random()<D.w)walls.push([c,x]);
 const NB=nbW(n,walls);
 for(let k=0;k<Math.max(2,n-3);k++)idx.add(1+rnd(N-2));
 const mk=()=>{const cl=new Int8Array(N),s=[...idx].sort((a,b)=>a-b);s.forEach((i,j)=>cl[p[i]]=j+1);return[cl,s.length]};
 let unique=false;for(let g=0;g<N;g++){const[cl,K]=mk();const r=solve(n,NB,cl,K,2,200000);
  if(!r.aborted&&r.sols.length===1){unique=true;break}
  if(r.aborted||r.sols.length<2){idx.add(1+rnd(N-2));continue}
  const alt=r.sols[0].every((c,i)=>c===p[i])?r.sols[1]:r.sols[0];
  const pa=new Int32Array(N);alt.forEach((c,i)=>pa[c]=i);const cand=[];
  for(let i=1;i<N-1;i++){if(idx.has(i))continue;for(let j=1;j<N-1;j++){if(j===i)continue;if((j<i)!==(pa[p[j]]<pa[p[i]])){cand.push(i);break}}}
  idx.add(cand.length?cand[rnd(cand.length)]:1+rnd(N-2))}
 if(!unique)continue;
 const hum=()=>{const[cl,K]=mk();return aHuman(n,NB,cl,K,D.tr).done};
 let g2=0;while(!hum()&&g2++<N)idx.add(1+rnd(N-2));if(!hum())continue;
 {const mids=[...idx].filter(i=>i&&i<N-1).sort(()=>Math.random()-.5);
  for(const i of mids){idx.delete(i);if(!hum())idx.add(i)}}
 for(let k=0;k<D.extra;k++){const i=1+rnd(N-2);if(idx.has(i))continue;idx.add(i);if(!hum())idx.delete(i)}
 const[cl,K]=mk();return{n,path:p,clue:Array.from(cl),K,walls}}
 throw new Error('gen failed')}
if(typeof module!=='undefined'){var aHuman=require('/home/user/casse/ahum.js').aHuman;module.exports={generate,solve,nbrs,nbW}}
