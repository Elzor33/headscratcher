/* CSS:
.rvc{position:relative;background:var(--cell);display:grid;place-items:center;margin:2px;border-radius:9px;transition:background .12s}
.rvc i{display:none}
.rvc.a{background:var(--thread)}.rvc.b{background:var(--sym2)}
.rvc.jt{margin-top:0;border-top-left-radius:0;border-top-right-radius:0}.rvc.jb{margin-bottom:0;border-bottom-left-radius:0;border-bottom-right-radius:0}
.rvc.jl{margin-left:0;border-top-left-radius:0;border-bottom-left-radius:0}.rvc.jr{margin-right:0;border-top-right-radius:0;border-bottom-right-radius:0}
.rvc b{width:64%;height:64%;border-radius:50%;display:grid;place-items:center;background:rgba(255,255,255,.28);color:#fff;font:700 calc(var(--s)*.32)/1 Unbounded,sans-serif}
.rvc.ok b{background:#fff;color:var(--node)}
.rvc.err{box-shadow:inset 0 0 0 3px var(--node);animation:shake .35s}
.rvc.cur{outline:3px solid var(--node);outline-offset:-3px}
.won .rvc{animation:wave .7s ease-out both;animation-delay:calc(var(--i)*12ms)}
*/
// Recto Verso (id recto) : zones à deux couleurs.
// ---------- Recto Verso : moteur (zones à deux couleurs) ----------
// v[c] : -1 vide, 0 corail, 1 cobalt. clue[c] : taille (0 = pas de nombre). ccol[c] : couleur du nombre.
const RV_COL=['corail','cobalt'];
const RVL={facile:{n:5,max:6,lvl:1,single:2},moyen:{n:6,max:8,lvl:2,single:2},difficile:{n:7,max:9,lvl:3,single:2,min3:1},expert:{n:8,max:10,lvl:3,single:3,min3:2}};
function rvNb(n){const a=[];for(let c=0;c<n*n;c++){const r=(c/n)|0,q=c%n,l=[];if(r>0)l.push(c-n);if(r<n-1)l.push(c+n);if(q>0)l.push(c-1);if(q<n-1)l.push(c+1);a.push(l)}return a}
function rvGroups(NB,v,clue){const N=v.length,id=new Int16Array(N).fill(-1),G=[],st=[];
 for(let s=0;s<N;s++){if(v[s]<0||id[s]>=0)continue;const g={col:v[s],cells:[],clues:[],open:false,i:G.length};id[s]=g.i;st.push(s);
  while(st.length){const c=st.pop();g.cells.push(c);if(clue[c])g.clues.push(c);for(const x of NB[c]){if(v[x]<0)g.open=true;else if(v[x]===g.col&&id[x]<0){id[x]=g.i;st.push(x)}}}
  g.size=g.cells.length;g.k=g.clues.length?clue[g.clues[0]]:0;G.push(g)}
 return{id,G}}
// contradiction on a (partial) colouring ; lvl 1 = local checks, lvl 2 = + reach
function rvCheck(NB,v,clue,lvl){const{id,G}=rvGroups(NB,v,clue);
 for(const g of G){if(g.clues.length>1)return{t:'merge',g};if(g.k&&g.size>g.k)return{t:'over',g};
  if(!g.open){if(!g.k)return{t:'noclue',g};if(g.size<g.k)return{t:'short',g}}}
 if(lvl<2)return null;
 const N=v.length;
 // forbidden cells for colour X : unknown cells touching a clued group of colour X (other than q)
 const touch=(x,col,q)=>{for(const y of NB[x])if(v[y]===col&&id[y]>=0&&id[y]!==q.i&&G[id[y]].k)return true;return false};
 const allowed=(x,q)=>v[x]<0?!touch(x,q.col,q):(v[x]===q.col&&id[x]!==q.i&&!G[id[x]].k);
 const dist=new Map();
 for(const q of G){if(!q.k)continue;
  let reach=0;const seen=new Uint8Array(N);for(const c of q.cells)seen[c]=1;
  const st=[...q.cells];while(st.length){const c=st.pop();for(const x of NB[c]){if(seen[x]||!allowed(x,q))continue;seen[x]=1;reach++;st.push(x)}}
  if(q.size<q.k&&q.size+reach<q.k)return{t:'reach',g:q};
  const D=new Int16Array(N).fill(9999);for(const c of q.cells)D[c]=0;
  // use bucket queue
  let b0=q.cells.slice(),b1=[],cur=0;
  while(b0.length||b1.length){if(!b0.length){b0=b1;b1=[];cur++}const c=b0.pop();if(D[c]<cur)continue;
   for(const x of NB[c]){if(!allowed(x,q))continue;const w=v[x]<0?1:0,nd=cur+w;if(nd<D[x]){D[x]=nd;(w?b1:b0).push(x)}}}
  dist.set(q.i,D)}
 for(const u of G){if(u.k)continue;let ok=false;
  for(const q of G){if(!q.k||q.col!==u.col||q.size>=q.k)continue;const D=dist.get(q.i);let m=9999;for(const c of u.cells)m=Math.min(m,D[c]);if(q.size+m+u.size<=q.k){ok=true;break}}
  if(!ok)return{t:'orphan',g:u}}
 return null}
// one scan : list of forced cells (or contradiction)
function rvScan(NB,v,clue,lvl,first){const out=[];
 for(let c=0;c<v.length;c++){if(v[c]>=0)continue;const bad=[null,null];
  for(const X of[0,1]){v[c]=X;bad[X]=rvCheck(NB,v,clue,1)||(lvl>=2?rvCheck(NB,v,clue,2):null);v[c]=-1}
  if(bad[0]&&bad[1])return{contra:true,c};
  if(bad[0]||bad[1]){const X=bad[0]?0:1;out.push({c,val:1-X,X,r:bad[X],lvl:bad[X].t==='reach'||bad[X].t==='orphan'?2:1});if(first)return{out}}}
 return{out}}
function rvPropagate(NB,v,clue){// apply lvl<=2 deductions until stuck ; returns contradiction reason or null
 for(;;){let r0=rvCheck(NB,v,clue,1);if(r0)return r0;let s=rvScan(NB,v,clue,1,false);if(s.contra)return{t:'both',c:s.c};
  if(s.out.length){for(const d of s.out)v[d.c]=d.val;continue}
  r0=rvCheck(NB,v,clue,2);if(r0)return r0;s=rvScan(NB,v,clue,2,true);if(s.contra)return{t:'both',c:s.c};if(!s.out.length)return null;
  for(const d of s.out)v[d.c]=d.val}}
function rvStep(NB,v,clue,maxLvl){// next human deduction, simplest first
 const s1=rvScan(NB,v,clue,1,true);if(s1.out&&s1.out.length)return s1.out[0];
 if(maxLvl<2)return null;
 const s2=rvScan(NB,v,clue,2,true);if(s2.out&&s2.out.length)return s2.out[0];
 if(maxLvl<3)return null;
 for(let c=0;c<v.length;c++){if(v[c]>=0||NB[c].every(y=>v[y]<0))continue;for(const X of[0,1]){const w=v.slice();w[c]=X;const r=rvPropagate(NB,w,clue);if(r)return{c,val:1-X,X,r,lvl:3}}}
 return null}
function rvHuman(n,clue,ccol,maxLvl){const NB=rvNb(n),v=clue.map((k,c)=>k?ccol[c]:-1),cnt=[0,0,0,0];
 for(;;){if(v.every(x=>x>=0))break;const s=rvStep(NB,v,clue,maxLvl);if(!s)break;v[s.c]=s.val;cnt[s.lvl]++}
 return{done:v.every(x=>x>=0)&&!rvCheck(NB,v,clue,1),v,cnt}}
function rvWhy(s,clue){const X=RV_COL[s.X],Y=RV_COL[s.val],r=s.r,g=r.g,k=g&&g.k,gc=g?RV_COL[g.col]:'';
 const tail=` Cette case est donc ${Y}.`;
 switch(r.t){
  case'merge':return`En ${X}, cette case relierait deux nombres ${X} dans une même zone.`+tail;
  case'over':return`En ${X}, la zone du ${k} dépasserait ${k} cases.`+tail;
  case'short':return`En ${X}, la zone ${gc} du ${k} serait enfermée avec ${g.size} case${g.size>1?'s':''} au lieu de ${k}.`+tail;
  case'noclue':return`En ${X}, une zone ${gc} sans nombre serait enfermée, ce qui est interdit.`+tail;
  case'reach':return`En ${X}, la zone ${gc} du ${k} n’aurait plus assez de place pour atteindre ${k} cases.`+tail;
  case'orphan':return`En ${X}, une zone ${gc} sans nombre ne pourrait plus rejoindre aucun nombre ${gc} assez grand pour l’accueillir.`+tail;
  case'both':return`Essai : si cette case était ${X}, les déductions simples qui suivent mènent à une case qui ne peut être ni corail ni cobalt.`+tail;}
 return`Essai : si cette case était ${X}, les déductions simples qui suivent mènent à une impasse (${rvWhy({X:s.X,val:s.val,r:Object.assign({},r)},clue).split('.')[0].replace(/^En \w+, /,'')}).`+tail}
// ---- génération ----
function rvComps(NB,v){const N=v.length,id=new Int16Array(N).fill(-1),C=[];for(let s=0;s<N;s++){if(id[s]>=0)continue;const cs=[s];id[s]=C.length;for(let i=0;i<cs.length;i++)for(const x of NB[cs[i]])if(id[x]<0&&v[x]===v[s]){id[x]=C.length;cs.push(x)}C.push(cs)}return{id,C}}
function rvColoring(n,max,single){const NB=rvNb(n),N=n*n;
 for(let tries=0;tries<200;tries++){let v=Array.from({length:N},()=>Math.random()<.5?0:1);
  for(let it=0;it<2;it++)v=v.map((x,c)=>{let s=x;for(const y of NB[c])s+=v[y];const m=(NB[c].length+1)/2;return s>m?1:s<m?0:x});
  for(let it=0;it<600;it++){const{id,C}=rvComps(NB,v);const big=C.filter(c=>c.length>max);
   if(big.length){const cs=big[Math.floor(Math.random()*big.length)];const c=cs[Math.floor(Math.random()*cs.length)];v[c]^=1;continue}
   const ones=C.filter(c=>c.length===1);if(ones.length>single){const c=ones[Math.floor(Math.random()*ones.length)][0];v[c]^=1;continue}
   if(C.length<N/(max*.6)){const cs=C.reduce((a,b)=>a.length>b.length?a:b);v[cs[Math.floor(Math.random()*cs.length)]]^=1;continue}
   return{v,C}}}
 return null}
function rvBuild(level){const D=RVL[level],n=D.n,N=n*n;
 for(let a=0;a<400;a++){const col=rvColoring(n,D.max,D.single);if(!col)continue;const{v,C}=col;
  for(let p=0;p<12;p++){const clue=new Array(N).fill(0),ccol=new Array(N).fill(0);
   for(const cs of C){const c=cs[Math.floor(Math.random()*cs.length)];clue[c]=cs.length;ccol[c]=v[c]}
   const h=rvHuman(n,clue,ccol,D.lvl);if(!h.done)continue;
   if(!h.v.every((x,i)=>x===v[i]))throw new Error('solver mismatch');
   if(level==='moyen'&&!h.cnt[2])continue;
   if(D.min3&&h.cnt[3]<D.min3)continue;
   return{n,sol:v,clue,ccol,cnt:h.cnt}}}
 return null}
function rvGenerate(level,cands){let best=null;const k=cands||1;
 for(let i=0;i<k;i++){const p=rvBuild(level);if(!p)continue;p.score=p.cnt[2]+4*p.cnt[3];if(!best||(level==='facile'?p.score<best.score:p.score>best.score))best=p}
 return best}

const STOCK_RECTO={"facile":[{"n":5,"s":"1101000010011011010000100","c":[[0,2],[3,2],[4,2],[7,5],[13,5],[14,1],[15,1],[16,3],[17,4]],"sc":[0,16,0,0]},{"n":5,"s":"0111001110100011011011000","c":[[0,2],[1,6],[9,2],[13,4],[14,1],[18,2],[20,4],[24,4]],"sc":[0,17,0,0]},{"n":5,"s":"1110000100110110010000101","c":[[0,4],[4,4],[5,2],[10,2],[12,1],[14,2],[18,3],[20,4],[22,2],[24,1]],"sc":[0,15,0,0]},{"n":5,"s":"0010010111010110110000100","c":[[3,2],[5,1],[6,3],[8,6],[12,1],[15,4],[18,4],[22,4]],"sc":[0,17,0,0]},{"n":5,"s":"0010010010101100101101010","c":[[2,1],[4,4],[5,2],[7,5],[16,2],[18,6],[20,2],[22,2],[24,1]],"sc":[0,16,0,0]},{"n":5,"s":"0001001010110111010000110","c":[[2,6],[3,4],[4,2],[6,4],[20,3],[22,3],[24,3]],"sc":[0,18,0,0]},{"n":5,"s":"0001110110001001101011011","c":[[5,1],[8,5],[11,6],[16,4],[18,3],[19,4],[22,2]],"sc":[0,18,0,0]},{"n":5,"s":"1100000110010101000100111","c":[[0,2],[2,5],[5,3],[8,3],[11,1],[12,6],[15,1],[24,4]],"sc":[0,17,0,0]},{"n":5,"s":"0011101010110100100111011","c":[[0,3],[7,5],[13,5],[14,2],[15,1],[21,6],[23,3]],"sc":[0,18,0,0]},{"n":5,"s":"1110101001001101010000101","c":[[6,4],[7,3],[9,2],[10,6],[12,4],[15,1],[19,4],[24,1]],"sc":[0,17,0,0]},{"n":5,"s":"1011011010110011011100001","c":[[1,1],[3,3],[9,2],[10,6],[12,3],[14,5],[23,5]],"sc":[0,18,0,0]},{"n":5,"s":"1001101101010000101000111","c":[[0,1],[2,2],[3,3],[7,4],[12,6],[15,5],[18,4]],"sc":[0,18,0,0]},{"n":5,"s":"1001101100001000010111011","c":[[0,1],[2,2],[4,2],[5,5],[7,4],[18,5],[19,3],[21,2],[22,1]],"sc":[0,16,0,0]},{"n":5,"s":"0011101001100011101000110","c":[[5,3],[6,1],[7,6],[9,5],[15,3],[20,2],[22,3],[24,2]],"sc":[0,17,0,0]},{"n":5,"s":"1111000011011000101011010","c":[[3,6],[4,1],[12,5],[14,4],[15,5],[17,2],[23,2]],"sc":[0,18,0,0]},{"n":5,"s":"1011110000010110011000010","c":[[2,3],[5,2],[8,6],[11,1],[13,5],[20,6],[24,2]],"sc":[0,18,0,0]},{"n":5,"s":"1010110101110000011100011","c":[[4,2],[5,4],[6,2],[7,2],[12,5],[17,5],[21,5]],"sc":[0,18,0,0]},{"n":5,"s":"0001001100110110001111001","c":[[2,4],[3,1],[6,4],[9,3],[14,5],[20,2],[23,6]],"sc":[0,18,0,0]},{"n":5,"s":"0111110010101000111001100","c":[[0,1],[3,5],[5,2],[7,3],[9,6],[18,6],[20,2]],"sc":[0,18,0,0]},{"n":5,"s":"1110011000001111101101000","c":[[1,5],[7,5],[10,2],[17,4],[18,5],[20,1],[21,3]],"sc":[0,18,0,0]},{"n":5,"s":"0011110010100110110000110","c":[[4,6],[7,6],[9,1],[10,2],[15,3],[16,4],[19,3]],"sc":[0,18,0,0]},{"n":5,"s":"1100110111100101010010011","c":[[0,6],[2,2],[6,6],[8,5],[17,1],[18,3],[24,2]],"sc":[0,18,0,0]},{"n":5,"s":"0101111101110000010011111","c":[[0,1],[2,1],[3,3],[11,6],[16,2],[18,6],[23,6]],"sc":[0,18,0,0]},{"n":5,"s":"0100001111100011011010110","c":[[4,3],[5,2],[7,6],[13,5],[19,2],[20,3],[22,4]],"sc":[0,18,0,0]},{"n":5,"s":"0010101011110000011000111","c":[[0,3],[2,1],[3,1],[4,3],[6,3],[15,4],[18,5],[19,5]],"sc":[0,17,0,0]},{"n":5,"s":"1111000101110011100000111","c":[[1,5],[4,1],[6,2],[14,2],[15,4],[18,6],[20,2],[24,3]],"sc":[0,17,0,0]},{"n":5,"s":"1011011000101100000111011","c":[[1,1],[2,2],[4,5],[10,4],[12,2],[17,6],[20,2],[24,3]],"sc":[0,17,0,0]},{"n":5,"s":"1101011010000111011011001","c":[[1,4],[3,6],[4,2],[10,6],[19,1],[20,3],[22,2],[24,1]],"sc":[0,17,0,0]},{"n":5,"s":"0010001111001001101011100","c":[[1,5],[2,6],[3,2],[14,5],[17,1],[18,1],[21,5]],"sc":[0,18,0,0]},{"n":5,"s":"0110000010101100111000001","c":[[0,5],[1,2],[4,5],[10,1],[13,6],[20,5],[24,1]],"sc":[0,18,0,0]}],"moyen":[{"n":6,"s":"011010011010100001100111111011101000","c":[[2,4],[4,2],[6,2],[11,2],[12,7],[20,8],[29,6],[31,1],[35,4]],"sc":[0,24,3,0]},{"n":6,"s":"000001011110010010100100011101000111","c":[[5,1],[6,7],[15,4],[16,6],[18,1],[22,5],[24,4],[29,8]],"sc":[0,26,2,0]},{"n":6,"s":"100000011101010011100111110011110100","c":[[0,1],[1,6],[7,4],[12,2],[14,7],[17,8],[30,5],[33,1],[35,2]],"sc":[0,24,3,0]},{"n":6,"s":"001100001001111001000111110010011100","c":[[3,6],[6,4],[9,6],[11,6],[18,5],[24,5],[30,1],[35,3]],"sc":[0,25,3,0]},{"n":6,"s":"000100111101001101100011111101010000","c":[[2,3],[10,4],[14,7],[18,6],[21,5],[28,5],[29,5],[30,1]],"sc":[0,24,4,0]},{"n":6,"s":"011100100010110011101110000001110111","c":[[0,1],[3,3],[4,3],[6,4],[14,5],[21,6],[23,1],[24,7],[31,2],[35,4]],"sc":[0,23,3,0]},{"n":6,"s":"001100101001101110010110011000001111","c":[[3,8],[6,2],[10,4],[11,1],[13,4],[20,1],[23,5],[31,4],[35,7]],"sc":[0,24,3,0]},{"n":6,"s":"101000101001101011010100100111110000","c":[[3,6],[6,3],[7,3],[8,3],[11,3],[18,1],[19,1],[23,2],[27,4],[31,3],[32,7]],"sc":[0,21,4,0]},{"n":6,"s":"011001011101001011101001101010100110","c":[[0,8],[7,8],[10,3],[11,5],[15,4],[28,3],[30,3],[35,2]],"sc":[0,24,4,0]},{"n":6,"s":"111000001011000100000110111010100111","c":[[1,4],[5,4],[7,8],[11,2],[22,7],[25,4],[27,1],[29,4],[32,2]],"sc":[0,24,3,0]},{"n":6,"s":"000010110110001000110111001111000001","c":[[0,5],[6,2],[10,3],[13,2],[14,1],[16,5],[19,2],[20,1],[21,8],[34,7]],"sc":[0,24,2,0]},{"n":6,"s":"000110110100001101001001101011001010","c":[[2,4],[3,8],[7,2],[23,5],[24,1],[27,8],[30,7],[35,1]],"sc":[0,24,4,0]},{"n":6,"s":"011011011010010110100010000100111000","c":[[7,5],[9,2],[10,6],[12,3],[18,1],[23,8],[24,7],[27,1],[30,3]],"sc":[0,25,2,0]},{"n":6,"s":"111101001011010000010101001110001110","c":[[4,1],[8,5],[11,3],[14,7],[19,2],[23,1],[24,8],[29,2],[33,7]],"sc":[0,26,1,0]},{"n":6,"s":"001000001100101010110011000011101101","c":[[5,6],[9,4],[13,5],[18,3],[22,6],[24,8],[30,1],[32,2],[34,1]],"sc":[0,25,2,0]},{"n":6,"s":"001110010101010101010101111000101011","c":[[3,6],[5,1],[12,5],[20,3],[23,3],[31,1],[32,8],[33,7],[35,2]],"sc":[0,22,5,0]},{"n":6,"s":"100010101111000110101001111011000011","c":[[5,1],[6,2],[8,7],[17,1],[18,5],[19,8],[21,7],[35,5]],"sc":[0,26,2,0]},{"n":6,"s":"110001001101010011111011010010010010","c":[[1,2],[3,4],[6,3],[8,2],[16,8],[20,6],[30,2],[33,7],[35,2]],"sc":[0,25,2,0]},{"n":6,"s":"000011101111101001010010011110010100","c":[[3,6],[6,2],[8,8],[16,4],[23,4],[24,3],[32,1],[33,8]],"sc":[0,23,5,0]},{"n":6,"s":"110111101101100001010110110100111000","c":[[2,1],[3,7],[6,4],[18,1],[20,8],[21,3],[28,6],[32,6]],"sc":[0,23,5,0]},{"n":6,"s":"010000001011001010011100111010000110","c":[[1,1],[2,6],[10,3],[13,6],[19,8],[23,5],[27,1],[30,3],[33,3]],"sc":[0,25,2,0]},{"n":6,"s":"101111100110100101101001001000111101","c":[[2,7],[11,1],[14,8],[18,4],[23,2],[29,7],[33,6],[35,1]],"sc":[0,20,8,0]},{"n":6,"s":"000011001111010100111011000010000111","c":[[5,7],[6,7],[14,1],[16,2],[20,4],[29,1],[32,8],[33,6]],"sc":[0,19,9,0]},{"n":6,"s":"011000011010110100100110101101000100","c":[[1,8],[3,8],[6,2],[10,1],[20,7],[26,6],[29,1],[34,3]],"sc":[0,25,3,0]},{"n":6,"s":"001000110000001110010001110111000111","c":[[0,2],[2,1],[6,2],[10,8],[15,3],[18,3],[22,7],[23,7],[25,3]],"sc":[0,25,2,0]},{"n":6,"s":"111011010000001111001100110010001111","c":[[0,4],[4,2],[8,5],[12,5],[16,6],[22,3],[24,2],[26,2],[31,2],[34,5]],"sc":[0,25,1,0]},{"n":6,"s":"111011111011100001100110011001001111","c":[[2,8],[13,8],[17,5],[21,2],[23,1],[28,2],[31,3],[33,7]],"sc":[0,24,4,0]},{"n":6,"s":"111111101000010101000101111101000100","c":[[1,8],[7,1],[12,5],[13,1],[17,3],[22,8],[32,3],[33,7]],"sc":[0,26,2,0]},{"n":6,"s":"100110111110000001111011000101000111","c":[[0,8],[1,2],[5,2],[12,6],[20,3],[26,6],[27,8],[28,1]],"sc":[0,26,2,0]},{"n":6,"s":"111000110111010100010011001001011100","c":[[2,7],[3,3],[8,8],[10,4],[16,2],[25,5],[26,4],[29,3]],"sc":[0,23,5,0]}],"difficile":[{"n":7,"s":"0100000011110010100101100111110011111010001011111","c":[[2,8],[7,2],[10,6],[15,1],[21,8],[23,7],[27,7],[38,6],[40,3],[43,1]],"sc":[0,31,5,3]},{"n":7,"s":"1101011001101111000000111101010001000110100110010","c":[[0,2],[2,1],[8,2],[9,3],[12,4],[21,5],[25,7],[26,8],[27,1],[31,6],[34,3],[38,4],[47,3]],"sc":[0,32,3,1]},{"n":7,"s":"1000100111010011010100010011101101111101101000000","c":[[0,6],[10,4],[11,2],[16,1],[17,1],[19,7],[20,5],[23,8],[29,3],[32,4],[48,8]],"sc":[0,31,6,1]},{"n":7,"s":"1101100110101010100110010110100110011010000010110","c":[[2,2],[3,3],[6,3],[14,5],[18,4],[21,6],[23,2],[28,3],[38,8],[41,7],[43,2],[44,1],[45,1],[46,2]],"sc":[0,33,1,1]},{"n":7,"s":"0111000111101110100100100100011110000001001100011","c":[[0,1],[2,9],[6,8],[15,1],[19,3],[22,7],[28,9],[40,7],[42,2],[48,2]],"sc":[0,30,5,4]},{"n":7,"s":"1101001110111011001100001000110110111011011110101","c":[[0,6],[4,2],[6,1],[11,6],[28,7],[32,6],[33,8],[34,3],[37,9],[45,1]],"sc":[0,24,12,3]},{"n":7,"s":"0101001010110101100010111100010001100110111001000","c":[[2,2],[11,3],[13,3],[16,9],[27,8],[36,9],[40,4],[42,1],[45,3],[48,7]],"sc":[0,22,15,2]},{"n":7,"s":"1111110001000100010111011001110111001000010110111","c":[[5,7],[6,1],[8,6],[10,6],[27,4],[29,6],[31,6],[34,1],[40,6],[42,2],[47,4]],"sc":[0,32,2,4]},{"n":7,"s":"0000011111001110011010011000100011111011110110001","c":[[4,7],[8,4],[13,5],[16,8],[19,4],[24,4],[38,8],[42,1],[43,5],[45,3]],"sc":[0,25,7,7]},{"n":7,"s":"1101110000010111101001011010001101011000111101111","c":[[0,2],[4,5],[6,1],[9,6],[12,5],[13,1],[22,3],[23,8],[39,6],[42,4],[45,8]],"sc":[0,25,7,6]},{"n":7,"s":"0100000011110000100100001111011001111101000110111","c":[[7,8],[9,6],[13,8],[18,2],[26,7],[29,7],[31,4],[40,2],[42,1],[48,4]],"sc":[0,20,12,7]},{"n":7,"s":"1100101011100101010010100110010000000111111101111","c":[[3,2],[4,1],[7,6],[10,9],[13,3],[19,5],[25,2],[31,9],[42,2],[44,1],[47,9]],"sc":[0,30,7,1]},{"n":7,"s":"0001000111110110101010001010111101001000100111001","c":[[0,3],[15,4],[16,9],[17,1],[19,5],[20,2],[33,3],[39,7],[41,3],[42,2],[45,9],[48,1]],"sc":[0,33,3,1]},{"n":7,"s":"0000010011111100100101100100011010001110111100011","c":[[1,8],[6,1],[8,9],[25,2],[28,2],[31,5],[34,5],[36,9],[44,4],[48,4]],"sc":[0,26,7,6]},{"n":7,"s":"1110101000011001100101101100110100100100010111111","c":[[0,3],[5,1],[6,1],[7,8],[19,4],[21,6],[24,3],[30,2],[34,9],[38,9],[42,3]],"sc":[0,29,7,2]},{"n":7,"s":"0001000001111001000110111100010000110110111111101","c":[[2,8],[6,4],[10,7],[17,3],[23,6],[27,7],[36,1],[41,4],[46,8],[47,1]],"sc":[0,31,3,5]},{"n":7,"s":"1001011101100111010011110110000011010110101110000","c":[[2,3],[3,4],[12,5],[13,4],[16,1],[23,7],[36,6],[39,8],[40,5],[42,6]],"sc":[0,28,9,2]},{"n":7,"s":"0000101111110100010001101010000011001111011000101","c":[[3,4],[4,8],[13,2],[22,2],[25,8],[35,9],[37,8],[40,2],[41,2],[42,1],[45,3]],"sc":[0,24,7,7]},{"n":7,"s":"0101100010011100110110111010000110011101000010100","c":[[6,2],[8,2],[10,3],[13,8],[18,2],[21,8],[24,9],[36,4],[38,2],[43,2],[48,7]],"sc":[0,26,9,3]},{"n":7,"s":"0010100001011001100011100111011011000011100100001","c":[[5,3],[12,3],[14,5],[18,8],[30,8],[34,2],[35,9],[38,9],[43,1],[48,1]],"sc":[0,26,7,6]},{"n":7,"s":"0110111010111110010001001010010011101110000001100","c":[[0,2],[2,3],[3,1],[6,9],[14,2],[18,5],[26,4],[31,7],[35,5],[45,6],[47,5]],"sc":[0,27,10,1]},{"n":7,"s":"1101011000100110110001011011001100111001101111100","c":[[1,2],[5,3],[10,8],[12,9],[14,2],[26,3],[28,8],[38,2],[40,9],[47,3]],"sc":[0,26,9,4]},{"n":7,"s":"1001011100110000010110011001111001100011000001101","c":[[0,2],[1,9],[4,1],[5,2],[12,2],[19,5],[23,9],[32,5],[35,6],[40,3],[46,4],[48,1]],"sc":[0,27,9,1]},{"n":7,"s":"1111100101000100011110001011111001000010010011011","c":[[1,7],[8,7],[10,5],[27,9],[30,3],[32,6],[34,1],[35,5],[44,3],[48,3]],"sc":[0,33,1,5]},{"n":7,"s":"0111000011101101101111000010010101000111000011111","c":[[0,3],[6,4],[15,8],[21,1],[26,7],[29,1],[32,7],[38,9],[41,4],[42,5]],"sc":[0,26,11,2]},{"n":7,"s":"1011101101110000110101100011110111000010000110001","c":[[6,1],[7,2],[11,8],[15,4],[20,4],[22,4],[25,9],[32,7],[43,2],[47,7],[48,1]],"sc":[0,25,6,7]},{"n":7,"s":"0010000001000001011101110011001100000101011010111","c":[[1,5],[9,2],[12,9],[16,1],[18,5],[22,8],[28,5],[34,6],[38,2],[41,5],[42,1]],"sc":[0,31,6,1]},{"n":7,"s":"1100010100001001011100010010001100110110111100100","c":[[7,3],[13,4],[15,1],[16,8],[17,6],[24,5],[30,5],[36,6],[41,3],[42,3],[45,2],[46,1],[48,2]],"sc":[0,31,4,1]},{"n":7,"s":"1111100000110101100010011011010010100101101110110","c":[[2,7],[6,7],[9,9],[13,5],[24,4],[29,1],[33,1],[38,4],[44,4],[47,5],[48,2]],"sc":[0,29,6,3]},{"n":7,"s":"0110000001100000101111100001011001101101000001000","c":[[1,5],[8,5],[13,7],[26,8],[27,6],[36,6],[39,1],[44,5],[45,1],[47,5]],"sc":[0,25,8,6]}],"expert":[{"n":8,"s":"1110011111100110000101100101010110110001100011111010100100110101","c":[[1,6],[4,10],[7,8],[17,5],[23,2],[25,1],[27,4],[42,8],[46,9],[48,3],[50,3],[54,3],[60,1],[61,1]],"sc":[0,42,2,6]},{"n":8,"s":"1110000011000111001110110011001101001110001100000011110110101101","c":[[7,8],[9,5],[15,10],[19,5],[21,3],[24,10],[33,1],[34,2],[44,7],[50,9],[56,1],[59,1],[63,2]],"sc":[0,39,8,4]},{"n":8,"s":"0001101101011001010101011110010101101100001010111100110000101101","c":[[8,7],[9,8],[11,5],[31,5],[32,3],[39,7],[45,1],[46,2],[48,2],[51,8],[55,3],[57,2],[58,1],[61,9],[63,1]],"sc":[0,33,13,3]},{"n":8,"s":"1111100011000101101001100100001001111010100101101001010011100100","c":[[8,8],[14,4],[15,1],[17,1],[18,1],[21,9],[29,10],[32,2],[42,4],[51,7],[54,8],[57,5],[59,4]],"sc":[0,36,11,4]},{"n":8,"s":"0011110101000101100001001110011111011001110111001011010000000100","c":[[1,3],[5,10],[6,4],[9,1],[12,9],[15,2],[16,9],[34,2],[50,9],[58,7],[62,8]],"sc":[0,35,13,5]},{"n":8,"s":"0110011101000100001101000010001011011101110111011000100111110101","c":[[0,6],[2,3],[4,9],[7,5],[14,5],[26,3],[30,1],[39,4],[44,7],[49,5],[56,9],[60,1],[61,1],[62,5]],"sc":[0,32,12,6]},{"n":8,"s":"0010100111101100010111110010010011101000111011000100001100111011","c":[[1,2],[2,5],[5,4],[7,1],[11,2],[18,1],[25,3],[26,8],[29,9],[30,7],[35,9],[45,3],[56,3],[59,3],[62,4]],"sc":[0,34,11,4]},{"n":8,"s":"0010000000010011001011010010010011100110000100110001100000110111","c":[[2,1],[5,7],[11,1],[20,7],[23,3],[25,9],[30,4],[34,5],[40,8],[44,10],[58,5],[60,1],[63,3]],"sc":[0,32,15,4]},{"n":8,"s":"1011001111010101000101100010001001111100101110101001001011001111","c":[[1,1],[2,4],[6,3],[8,3],[13,4],[14,1],[23,6],[24,7],[29,7],[34,10],[45,3],[57,4],[58,5],[61,6]],"sc":[0,45,3,2]},{"n":8,"s":"0011110001010010000010101110110100110111001101110101000011100110","c":[[0,9],[5,5],[6,4],[9,1],[13,3],[22,2],[29,10],[30,1],[34,8],[40,5],[50,1],[55,9],[57,4],[61,2]],"sc":[0,40,7,3]}]};
/* ---------- Recto Verso : zones à deux couleurs ---------- */
G.recto={name:'Recto Verso',rule:"Colore chaque case en corail ou en cobalt : chaque zone contient un seul nombre, égal à sa taille.",
 sizes:{facile:'5×5',moyen:'6×6',difficile:'7×7',expert:'8×8'},
 how:["Tape une case pour la colorer : vide → corail → cobalt → vide. Glisse le doigt pour peindre plusieurs cases de la même couleur.","Une zone, c'est un groupe de cases de même couleur qui se touchent par un côté. Les cases voisines de même couleur fusionnent à l'écran.","Chaque zone contient exactement un nombre, et ce nombre donne son nombre de cases.","Les cases numérotées sont données, avec leur couleur. Un nombre est blanc plein quand sa zone est complète et fermée.","Deux nombres de même couleur ne peuvent donc jamais se retrouver dans la même zone.","Chaque grille a une seule solution et se résout par déduction, sans jamais deviner. L’indice t’explique la déduction suivante."],
 make(l){const d=takeStock('recto',l);if(d){const N=d.n*d.n,clue=new Array(N).fill(0);d.c.forEach(([c,k])=>clue[c]=k);const sol=[...d.s].map(Number);return{n:d.n,sol,clue,ccol:sol.map((x,c)=>clue[c]?x:0),no:d.no,tot:d.tot}}
  const p=rvGenerate(l,1,true);return{n:p.n,sol:p.sol,clue:p.clue,ccol:p.ccol}},
 init:()=>({v:S.pz.clue.map((k,c)=>k?S.pz.ccol[c]:-1),hist:[],cur:-1}),
 NB:[],cells:[],
 mount(){const n=S.pz.n;this.NB=rvNb(n);svg.style.display='none';const lk=$('links');if(lk)lk.innerHTML='';grid.style.gap='0';grid.style.gridTemplateColumns=grid.style.gridTemplateRows=`repeat(${n},minmax(0,1fr))`;
  grid.innerHTML=S.pz.clue.map((k,c)=>`<div class="rvc${k?' k':''}" data-c="${c}" style="--i:${c}"><i></i>${k?`<b>${k}</b>`:''}</div>`).join('');
  this.cells=[...grid.children];board.setAttribute('aria-label','Plateau Recto Verso : tape une case pour la colorer. Flèches et espace au clavier.');this.render()},
 resize(){this.render()},
 render(changed){const n=S.pz.n,v=S.st.v,NB=this.NB;board.style.setProperty('--s',(board.clientWidth||320)/n+'px');
  const{G:GR,id}=rvGroups(NB,v,S.pz.clue),bad=new Set(),done=new Set();let msg='';
  for(const g of GR){if(g.clues.length>1){g.cells.forEach(c=>bad.add(c));msg='Deux nombres se retrouvent dans la même zone.'}
   else if(g.k&&g.size>g.k){g.cells.forEach(c=>bad.add(c));msg=msg||`La zone du ${g.k} dépasse ${g.k} cases.`}
   else if(!g.open&&!g.k){g.cells.forEach(c=>bad.add(c));msg=msg||'Une zone fermée n’a pas de nombre.'}
   else if(!g.open&&g.size<g.k){g.cells.forEach(c=>bad.add(c));msg=msg||`La zone du ${g.k} est fermée avec trop peu de cases.`}
   else if(!g.open&&g.size===g.k)g.clues.forEach(c=>done.add(c))}
  this.cells.forEach((el,c)=>{const x=v[c],q=c%n,r=(c/n)|0,same=d=>x>=0&&v[d]===x;
   el.className='rvc'+(S.pz.clue[c]?' k':'')+(x===0?' a':x===1?' b':'')+(r>0&&same(c-n)?' jt':'')+(q<n-1&&same(c+1)?' jr':'')+(r<n-1&&same(c+n)?' jb':'')+(q>0&&same(c-1)?' jl':'')+(done.has(c)?' ok':'')+(c===S.st.cur?' cur':'');
   el.setAttribute('aria-label',(S.pz.clue[c]?S.pz.clue[c]+', ':'')+(x<0?'vide':RV_COL[x]));if(c===changed)popEl(el)});
  clearTimeout(this.et);say('');if(bad.size)this.et=setTimeout(()=>{if(S.game!=='recto'||S.won)return;this.cells.forEach((el,c)=>el.classList.toggle('err',bad.has(c)));say(msg)},2000)},
 cellAt(e){const r=board.getBoundingClientRect(),n=S.pz.n,q=Math.floor((e.clientX-r.left)/r.width*n),w=Math.floor((e.clientY-r.top)/r.height*n);return q<0||w<0||q>=n||w>=n?-1:w*n+q},
 drag:false,paint:-1,last:-1,
 down(e){const c=this.cellAt(e);if(c<0)return;if(S.pz.clue[c]){fl(this.cells[c]);return}const v=S.st.v;S.st.hist.push(v.slice());
  v[c]=v[c]<0?0:v[c]===0?1:-1;this.paint=v[c];this.last=c;this.drag=true;S.st.cur=-1;board.setPointerCapture(e.pointerId);start();buzz();this.render(c)},
 move(e){if(!this.drag)return;const c=this.cellAt(e);if(c<0||c===this.last)return;this.last=c;if(S.pz.clue[c]||S.st.v[c]===this.paint)return;S.st.v[c]=this.paint;buzz();this.render(c)},
 up(){if(!this.drag)return;this.drag=false;this.check()},
 key(e){const n=S.pz.n,d={ArrowUp:-n,ArrowDown:n,ArrowLeft:-1,ArrowRight:1}[e.key];let c=S.st.cur<0?0:S.st.cur;
  if(d){e.preventDefault();const t=c+d;if(t<0||t>=n*n||(d===1&&t%n===0)||(d===-1&&c%n===0))return;S.st.cur=t;this.render();return}
  if(e.key===' '||e.key==='Enter'){e.preventDefault();if(S.st.cur<0){S.st.cur=0;this.render();return}if(S.pz.clue[c])return;const v=S.st.v;S.st.hist.push(v.slice());v[c]=v[c]<0?0:v[c]===0?1:-1;start();this.render(c);this.check()}},
 check(){const v=S.st.v;if(v.every(x=>x>=0)&&!rvCheck(this.NB,v,S.pz.clue,1))win()},
 undo(){const h=S.st.hist.pop();if(h){S.st.v=h;this.render()}},
 hint(){const v=S.st.v,sol=S.pz.sol;S.st.hist.push(v.slice());const w=v.findIndex((x,i)=>x>=0&&x!==sol[i]);
  if(w>=0){v[w]=-1;this.render(w);fl(this.cells[w]);say('Cette case n’avait pas la bonne couleur : je l’ai vidée. +15 s');return}
  const s=rvStep(this.NB,v.slice(),S.pz.clue,3);
  if(s&&s.val===sol[s.c]){v[s.c]=s.val;this.render(s.c);fl(this.cells[s.c]);say(rvWhy(s)+' +15 s')}
  else{const c=v.findIndex(x=>x<0);if(c>=0){v[c]=sol[c];this.render(c);fl(this.cells[c]);say('Case révélée. +15 s')}}
  this.check()},
 verify(){const w=[];S.st.v.forEach((x,i)=>{if(x>=0&&x!==S.pz.sol[i])w.push(i)});w.forEach(c=>fl(this.cells[c]));
  const e=S.st.v.filter(x=>x<0).length;return w.length?`${w.length} case${w.length>1?'s':''} de la mauvaise couleur (marquée${w.length>1?'s':''}).`:e?`Aucune erreur pour l’instant, encore ${e} case${e>1?'s':''} à colorer.`:'Aucune erreur.'}};
