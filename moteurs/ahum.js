// Ariane human solver: edge logic (degree, no loop, clue order) + optional one-step trial
function aEdges(n,NB){const E=[],at=Array.from({length:n*n},()=>[]);for(let c=0;c<n*n;c++)for(const x of NB[c])if(x>c){at[c].push(E.length);at[x].push(E.length);E.push([c,x])}return{E,at}}
function aProp(n,G,st,clue,K){// st: Int8Array edges; returns false on contradiction
 const N=n*n,{E,at}=G,req=c=>(clue[c]===1||clue[c]===K)?1:2;
 for(let guard=0;guard<500;guard++){let ch=false;
  for(let c=0;c<N;c++){let on=0,un=0;for(const e of at[c]){if(st[e]===1)on++;else if(st[e]===0)un++}const r=req(c);
   if(on>r||on+un<r)return false;if(un&&on===r){for(const e of at[c])if(st[e]===0)st[e]=-1;ch=true}else if(un&&on+un===r){for(const e of at[c])if(st[e]===0)st[e]=1;ch=true}}
  // chains
  const comp=new Int32Array(N).fill(-1),chains=[];
  for(let c=0;c<N;c++){if(comp[c]>=0)continue;const cells=[];const q=[c];comp[c]=chains.length;while(q.length){const x=q.pop();cells.push(x);for(const e of at[x])if(st[e]===1){const y=E[e][0]===x?E[e][1]:E[e][0];if(comp[y]<0){comp[y]=chains.length;q.push(y)}}}
   let ends=cells.filter(x=>at[x].filter(e=>st[e]===1).length<=1);if(cells.length>1&&ends.length===0)return false;
   // order clues along chain
   let seq=[];if(cells.length===1)seq=clue[c]?[clue[c]]:[];else{let prev=-1,x=ends[0];for(let k=0;k<cells.length;k++){if(clue[x])seq.push(clue[x]);let nx=-1;for(const e of at[x])if(st[e]===1){const y=E[e][0]===x?E[e][1]:E[e][0];if(y!==prev){nx=y;break}}prev=x;x=nx;if(x<0)break}}
   if(seq.length>1){const d=seq[1]-seq[0];if(Math.abs(d)!==1)return false;for(let k=1;k<seq.length;k++)if(seq[k]-seq[k-1]!==d)return false}
   const hasS=seq.includes(1),hasE=seq.includes(K);if(hasS&&hasE&&cells.length<N)return false;
   chains.push({cells,ends,seq,hasS,hasE})}
  for(let e=0;e<E.length;e++){if(st[e]!==0)continue;const[a,b]=E[e],A=chains[comp[a]],B=chains[comp[b]];
   if(comp[a]===comp[b]){st[e]=-1;ch=true;continue}
   // merged seq check
   const sa=A.seq,sb=B.seq;if(sa.length&&sb.length){// endpoint clue order: join a-end of A with b-end of B
    const ord=(S,end,cells)=>{if(cells.length===1)return S;return end===cells.ends?S:S};
    const mn=[Math.min(...sa),Math.max(...sa)],mb=[Math.min(...sb),Math.max(...sb)];
    if(!(mn[1]+1===mb[0]||mb[1]+1===mn[0])){st[e]=-1;ch=true;continue}}
   if((A.hasS||B.hasS)&&(A.hasE||B.hasE)&&A.cells.length+B.cells.length<N){st[e]=-1;ch=true;continue}}
  if(!ch)return true}
 return true}
function aHuman(n,NB,clue,K,trial){const G=aEdges(n,NB),st=new Int8Array(G.E.length);let trials=0;
 if(!aProp(n,G,st,clue,K))return{done:false};
 for(;;){if(!st.includes(0))break;if(!trial)break;let prog=false;
  for(let e=0;e<st.length&&!prog;e++){if(st[e])continue;for(const v of[1,-1]){const t=Int8Array.from(st);t[e]=v;if(!aProp(n,G,t,clue,K)){st[e]=-v;trials++;if(!aProp(n,G,st,clue,K))return{done:false};prog=true;break}}}
  if(!prog)break}
 return{done:!st.includes(0),trials}}
if(typeof module!=='undefined')module.exports={aHuman,aEdges,aProp};
