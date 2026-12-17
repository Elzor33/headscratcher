/* CSS:
.pr{position:absolute;border-radius:10px;box-shadow:inset 0 0 0 2px color-mix(in srgb,var(--node) 30%,transparent);pointer-events:none;transition:background .15s}
.pr.bad{background:repeating-linear-gradient(45deg,transparent 0 6px,color-mix(in srgb,var(--thread) 20%,transparent) 6px 12px);box-shadow:inset 0 0 0 2px var(--thread)}
.pr.prev{background:color-mix(in srgb,var(--node) 10%,transparent);box-shadow:inset 0 0 0 3px var(--node)}
.pr.pop{animation:pop .2s ease-out}
.pk{position:absolute;display:grid;place-items:center;pointer-events:none}
.pk span{display:flex;align-items:center;justify-content:center;gap:.18em;min-width:62%;height:56%;padding:0 .35em;border-radius:999px;background:var(--node);color:var(--nodeink);font:700 min(calc(var(--s,40px)*.34),21px)/1 Unbounded,sans-serif}
.pk.so span{background:var(--thread);color:#fff;min-width:56%}
.pg{display:inline-block;flex:none;border:.12em solid currentColor;border-radius:.1em}
.pg.c{width:.62em;height:.62em}.pg.h{width:.42em;height:.85em}.pg.l{width:.85em;height:.42em}
.pk.so .pg{border-width:.14em}.pk.so .pg.c{width:.8em;height:.8em}.pk.so .pg.h{width:.5em;height:1em}.pk.so .pg.l{width:1em;height:.5em}
.won .pr{animation:wave .7s ease-out both;animation-delay:calc(var(--i)*40ms)}
*/
// Parcelles (id: parcelles) : découpage en rectangles, indices de taille et de forme.
// Moteur testable sous node : /mnt/project-files/casse-tetes/parcelles-engine.js (mêmes fonctions + parCount).
// Vérifié : chaque grille du stock et du générateur est résolue en entier par parSolve (règles humaines :
// rectangle seul possible, case qui n'a qu'un indice possible, cases communes à tous les rectangles d'un indice,
// + en difficile/expert essai d'un coup sans propagation) ; un dénombrement exhaustif (parCount) confirme 1 solution.
// Parcelles engine: rectangle partition (Shikaku-like) with area + shape clues,
// generated so that a step-by-step "human" solver finishes it without guessing.
// Shape tags: 'c' carré (w=h), 'h' haut (h>w), 'l' large (w>h). area 0 = not shown.
const PAR_SH={c:'carré',h:'haut',l:'large'};
function parRnd(a){return Math.floor(Math.random()*a)}
function parShape(w,h){return w===h?'c':h>w?'h':'l'}
// random partition into rectangles, reading-order greedy
function parPartition(n,maxA,p1){const N=n*n,own=new Int16Array(N).fill(-1),rects=[];
 for(let c=0;c<N;c++){if(own[c]>=0)continue;const r=(c/n)|0,q=c%n,opts=[];
  for(let h=1;r+h<=n;h++)for(let w=1;q+w<=n&&w*h<=maxA;w++){let ok=true;
   for(let y=r;y<r+h&&ok;y++)for(let x=q;x<q+w;x++)if(own[y*n+x]>=0){ok=false;break}
   if(ok&&w*h>1)opts.push({w,h})}
  let pick;
  if(!opts.length||Math.random()<p1)pick={w:1,h:1};else{
   const ws=opts.map(o=>{const A=o.w*o.h;return A<=2?1:A<=6?3:2});let t=Math.random()*ws.reduce((s,x)=>s+x,0),i=0;while((t-=ws[i])>0)i++;pick=opts[i]}
  const id=rects.length;rects.push({r,q,w:pick.w,h:pick.h});for(let y=r;y<r+pick.h;y++)for(let x=q;x<q+pick.w;x++)own[y*n+x]=id}
 return{rects,own}}
// all rectangles of a given clue compatible with its info, containing no other clue
function parCands(n,clues,k,cellClue){const C=clues[k],cr=(C.c/n)|0,cq=C.c%n,out=[];
 for(let h=1;h<=n;h++)for(let w=1;w<=n;w++){const A=w*h;if(C.a&&A!==C.a)continue;if(C.s&&parShape(w,h)!==C.s)continue;
  for(let r=Math.max(0,cr-h+1);r<=cr&&r+h<=n;r++)for(let q=Math.max(0,cq-w+1);q<=cq&&q+w<=n;q++){let ok=true;
   for(let y=r;y<r+h&&ok;y++)for(let x=q;x<q+w;x++){const o=cellClue[y*n+x];if(o>=0&&o!==k){ok=false;break}}
   if(ok)out.push({r,q,w,h})}}
 return out}
function parCells(n,R){const a=[];for(let y=R.r;y<R.r+R.h;y++)for(let x=R.q;x<R.q+R.w;x++)a.push(y*n+x);return a}
// Human solver. lvl 1: single candidate, forced cell, common cells. lvl 2: + one-move trial.
// Returns {solved, steps:[{k,R,why}], rects(by clue), used:{rule:count}}
function parSolve(n,clues,lvl,start){const N=n*n,K=clues.length,cellClue=new Int16Array(N).fill(-1);clues.forEach((C,k)=>cellClue[C.c]=k);
 let cand=clues.map((_,k)=>parCands(n,clues,k,cellClue).map(R=>({...R,cells:parCells(n,R)})));
 const fixed=new Array(K).fill(null),own=new Int16Array(N).fill(-1),steps=[],used={};
 let since=new Set();const note=(r)=>{used[r]=(used[r]||0)+1;since.add(r)};
 function fix(k,R,why){fixed[k]=R;for(const c of R.cells)own[c]=k;cand[k]=[R];note(why);steps.push({k,R:{r:R.r,q:R.q,w:R.w,h:R.h},why,via:[...since]});since=new Set();
  for(let j=0;j<K;j++)if(j!==k&&!fixed[j])cand[j]=cand[j].filter(S=>S.cells.every(c=>own[c]<0))}
 if(start)for(const[k,R]of start){const m=cand[k].find(S=>S.r===R.r&&S.q===R.q&&S.w===R.w&&S.h===R.h);if(m)fix(k,m,'donné')}
 function cover(){// cell -> list of clues that can still cover it
  const cv=Array.from({length:N},()=>new Set());for(let k=0;k<K;k++)for(const R of cand[k])for(const c of R.cells)cv[c].add(k);return cv}
 function contradiction(cd,ow){for(let k=0;k<K;k++)if(!cd[k].length)return true;
  const ok=new Uint8Array(N);for(let k=0;k<K;k++)for(const R of cd[k])for(const c of R.cells)ok[c]=1;for(let c=0;c<N;c++)if(ow[c]<0&&!ok[c])return true;return false}
 let guard=0;
 while(fixed.some(x=>!x)&&guard++<500){let prog=false;
  // R1 single candidate
  for(let k=0;k<K;k++)if(!fixed[k]&&cand[k].length===1){fix(k,cand[k][0],'seul');prog=true;break}
  if(prog)continue;
  if(contradiction(cand,own))return{solved:false,steps,fixed,used,broken:true};
  // R2 cell reachable by a single clue
  const cv=cover();
  for(let c=0;c<N&&!prog;c++){if(own[c]>=0||cv[c].size!==1)continue;const k=[...cv[c]][0],before=cand[k].length;
   cand[k]=cand[k].filter(R=>R.cells.includes(c));if(cand[k].length<before){note('case');prog=true;
    if(cand[k].length===1){fix(k,cand[k][0],'case');}}}
  if(prog)continue;
  // R3 cells common to all candidates of a clue are taken
  for(let k=0;k<K&&!prog;k++){if(fixed[k])continue;const cnt=new Map();for(const R of cand[k])for(const c of R.cells)cnt.set(c,(cnt.get(c)||0)+1);
   const core=[...cnt].filter(([c,v])=>v===cand[k].length).map(([c])=>c);
   for(let j=0;j<K;j++){if(j===k||fixed[j])continue;const b=cand[j].length;cand[j]=cand[j].filter(R=>!R.cells.some(c=>core.includes(c)));if(cand[j].length<b){prog=true;note('commun')}}}
  if(prog)continue;
  if(lvl<2)break;
  // R4 one-move trial: a candidate that leaves some clue or cell without option is impossible
  for(let k=0;k<K&&!prog;k++){if(fixed[k])continue;for(const R of cand[k]){const set=new Set(R.cells);
    const cd=cand.map((L,j)=>j===k?[R]:fixed[j]?L:L.filter(S=>!S.cells.some(c=>set.has(c))));const ow=own.slice();for(const c of R.cells)ow[c]=k;
    if(contradiction(cd,ow)){cand[k]=cand[k].filter(S=>S!==R);prog=true;note('essai');break}}}
  if(!prog)break}
 const solved=fixed.every(x=>x);return{solved,steps,fixed:fixed.map(R=>R&&{r:R.r,q:R.q,w:R.w,h:R.h}),used}}
const PAR_LV={facile:{n:5,maxA:6,p1:.04,lvl:1,keepShape:1,shapeOnly:0},
 moyen:{n:6,maxA:8,p1:.03,lvl:1,keepShape:.35,shapeOnly:0},
 difficile:{n:7,maxA:9,p1:.02,lvl:2,keepShape:0,shapeOnly:.08,needTrial:true},
 expert:{n:8,maxA:10,p1:.02,lvl:2,keepShape:0,shapeOnly:.15,needTrial:true}};
function parGenerate(level){const D=PAR_LV[level],n=D.n;
 for(let att=0;att<400;att++){const{rects}=parPartition(n,D.maxA,D.p1);if(rects.length<3)continue;
  const sol=rects.map(R=>({r:R.r,q:R.q,w:R.w,h:R.h}));
  const clues=rects.map(R=>{const c=(R.r+parRnd(R.h))*n+R.q+parRnd(R.w);return{c,a:R.w*R.h,s:parShape(R.w,R.h)}});
  if(!parSolve(n,clues,D.lvl).solved)continue;
  // 1) some shape-only clues (area hidden), 2) hide shapes while still solvable, 3) give some shapes back on easy levels
  const ks=[...clues.keys()].sort(()=>Math.random()-.5),m=Math.round(D.shapeOnly*clues.length);let so=0;
  for(const k of ks){if(so>=m)break;if(clues[k].a===1)continue;clues[k].a=0;if(parSolve(n,clues,D.lvl).solved)so++;else clues[k].a=sol[k].w*sol[k].h}
  for(const k of ks){const C=clues[k];if(!C.a)continue;C.s='';if(!parSolve(n,clues,D.lvl).solved)C.s=parShape(sol[k].w,sol[k].h)}
  clues.forEach((C,k)=>{if(!C.s&&Math.random()<D.keepShape)C.s=parShape(sol[k].w,sol[k].h)});
  const res=parSolve(n,clues,D.lvl);if(!res.solved)continue;
  if(D.needTrial&&!res.used.essai&&att<300)continue;
  return{n,clues,sol,order:res.steps.map(s=>s.k),why:res.steps.map(s=>s.why),used:res.used}}
 throw new Error('gen failed')}

/* ---------- Parcelles : découpage en rectangles ---------- */
function parDecode(d){return d.k.split(',').map(t=>{const m=/^(\d+)\.(\d+)([chl]?)$/.exec(t);return{c:+m[1],a:+m[2],s:m[3]}})}
function parFull(n,clues,extra){const r=parSolve(n,clues,2);return{n,clues,sol:r.fixed,...extra}}
const PAR_COL=['color-mix(in srgb,var(--thread) 26%,var(--panel))','color-mix(in srgb,var(--sym2) 24%,var(--panel))','color-mix(in srgb,var(--thread) 48%,var(--panel))','color-mix(in srgb,var(--sym2) 46%,var(--panel))','color-mix(in srgb,color-mix(in srgb,var(--thread),var(--sym2)) 32%,var(--panel))'];
const PAR_GLYPH={c:'<i class="pg c"></i>',h:'<i class="pg h"></i>',l:'<i class="pg l"></i>'};
const PAR_SHL={c:'carré',h:'plus haut que large',l:'plus large que haut'};
function parColors(sol){const adj=(A,B)=>A.r<=B.r+B.h&&B.r<=A.r+A.h&&A.q<=B.q+B.w&&B.q<=A.q+A.w,col=[];
 sol.forEach((A,k)=>{const used=new Set();sol.forEach((B,j)=>{if(j<k&&adj(A,B))used.add(col[j])});let c=k%PAR_COL.length;while(used.has(c)&&used.size<PAR_COL.length)c=(c+1)%PAR_COL.length;col[k]=c});return col}
const parSame=(a,b)=>a.r===b.r&&a.q===b.q&&a.w===b.w&&a.h===b.h;
G.parcelles={name:'Parcelles',rule:"Découpe la grille en rectangles : chacun contient un seul indice et en respecte la taille et la forme.",
 sizes:{facile:'5×5',moyen:'6×6',difficile:'7×7',expert:'8×8'},
 how:["Glisse d'un coin à l'autre pour tracer un rectangle. Il remplace ceux qu'il chevauche.","Chaque rectangle contient exactement un indice ; le nombre donne son nombre de cases.","Le pictogramme donne la forme : carré, plus haut que large, ou plus large que haut. Un indice sans nombre ne donne que la forme.","Toute la grille doit être couverte, sans trou.","Tape un rectangle pour l'effacer. « Vérifier » marque les rectangles faux."],
 make(l){const d=typeof takeStock==='function'&&takeStock('parcelles',l);if(d)return parFull(d.n,parDecode(d),{no:d.no,tot:d.tot});const g=parGenerate(l);return{n:g.n,clues:g.clues,sol:g.sol}},
 init:()=>({rs:[],hist:[]}),
 mount(){const n=S.pz.n;svg.style.display='none';grid.style.gap='4px';grid.style.gridTemplateColumns=grid.style.gridTemplateRows=`repeat(${n},minmax(0,1fr))`;
  grid.innerHTML=Array.from({length:n*n},(_,c)=>`<div class="c" data-c="${c}"></div>`).join('');$('links').innerHTML='';
  this.col=parColors(S.pz.sol);board.setAttribute('aria-label','Plateau Parcelles : glisse pour tracer un rectangle autour d’un indice.');this.render()},
 resize(){this.render()},
 geo(){const n=S.pz.n,W=board.clientWidth||320,gp=4,s=(W-(n-1)*gp)/n;return{n,gp,s,box:R=>`left:${R.q*(s+gp)}px;top:${R.r*(s+gp)}px;width:${R.w*s+(R.w-1)*gp}px;height:${R.h*s+(R.h-1)*gp}px`}},
 // status of one player rectangle: ok / reason
 judge(R){const n=S.pz.n,ins=[];S.pz.clues.forEach((C,k)=>{const r=(C.c/n)|0,q=C.c%n;if(r>=R.r&&r<R.r+R.h&&q>=R.q&&q<R.q+R.w)ins.push(k)});
  if(!ins.length)return{ok:false,msg:'Ce rectangle ne contient aucun indice.'};
  if(ins.length>1)return{ok:false,msg:`Ce rectangle contient ${ins.length} indices : un seul par rectangle.`};
  const C=S.pz.clues[ins[0]],A=R.w*R.h;
  if(C.a&&A!==C.a)return{ok:false,k:ins[0],msg:`Ce rectangle fait ${A} case${A>1?'s':''}, l’indice en demande ${C.a}.`};
  if(C.s&&parShape(R.w,R.h)!==C.s)return{ok:false,k:ins[0],msg:`L’indice demande un rectangle ${PAR_SHL[C.s]}.`};
  return{ok:true,k:ins[0]}},
 render(fresh){const{n,box,s}=this.geo();board.style.setProperty('--s',s+'px');const L=$('links'),rs=S.st.rs;
  const cov=new Int16Array(n*n).fill(-1);rs.forEach((R,i)=>{for(let y=R.r;y<R.r+R.h;y++)for(let x=R.q;x<R.q+R.w;x++)cov[y*n+x]=i});
  L.innerHTML=rs.map((R,i)=>{const j=this.judge(R);return `<div class="pr${j.ok?'':' bad'}${fresh===i?' pop':''}" data-i="${i}" style="--i:${i};${box(R)};${j.ok?'background:'+PAR_COL[this.col[j.k]]:''}"></div>`}).join('')
   +(this.pv?`<div class="pr prev" style="${box(this.pv)}"></div>`:'')
   +S.pz.clues.map(C=>{const R={r:(C.c/n)|0,q:C.c%n,w:1,h:1};return `<div class="pk${C.a?'':' so'}" style="${box(R)}"><span>${C.a||''}${C.s&&C.a!==1?PAR_GLYPH[C.s]:''}</span></div>`}).join('');
  this.rEls=[...L.querySelectorAll('.pr:not(.prev)')]},
 cellAt(x,y){const r=board.getBoundingClientRect(),n=S.pz.n,q=Math.floor((x-r.left)/r.width*n),w=Math.floor((y-r.top)/r.height*n);return[Math.max(0,Math.min(n-1,w)),Math.max(0,Math.min(n-1,q))]},
 span(a,b){return{r:Math.min(a[0],b[0]),q:Math.min(a[1],b[1]),w:Math.abs(a[1]-b[1])+1,h:Math.abs(a[0]-b[0])+1}},
 down(e){this.a=this.cellAt(e.clientX,e.clientY);this.b=this.a;this.moved=false;this.pv=this.span(this.a,this.b);board.setPointerCapture?.(e.pointerId);start();this.render()},
 move(e){if(!this.a)return;const b=this.cellAt(e.clientX,e.clientY);if(b[0]===this.b[0]&&b[1]===this.b[1])return;this.b=b;this.moved=true;this.pv=this.span(this.a,b);buzz();this.render()},
 up(){if(!this.a)return;const R=this.pv,rs=S.st.rs;this.a=null;this.pv=null;
  const hit=rs.findIndex(X=>R.r>=X.r&&R.r<X.r+X.h&&R.q>=X.q&&R.q<X.q+X.w);
  if(!this.moved&&hit>=0){S.st.hist.push(rs.map(x=>({...x})));rs.splice(hit,1);say('');this.render();return}
  this.place(R)},
 place(R,silent){const rs=S.st.rs;S.st.hist.push(rs.map(x=>({...x})));
  S.st.rs=rs.filter(X=>X.r+X.h<=R.r||R.r+R.h<=X.r||X.q+X.w<=R.q||R.q+R.w<=X.q);S.st.rs.push(R);
  const j=this.judge(R);if(!silent)say(j.ok?'':j.msg);this.render(S.st.rs.length-1);this.check()},
 check(){const n=S.pz.n,rs=S.st.rs;if(rs.reduce((s,R)=>s+R.w*R.h,0)!==n*n)return;if(rs.every(R=>this.judge(R).ok)&&rs.length===S.pz.clues.length)win()},
 undo(){const h=S.st.hist.pop();if(h){S.st.rs=h;say('');this.render()}},
 verify(){const rs=S.st.rs,n=S.pz.n;this.render();let bad=0;
  rs.forEach((R,i)=>{if(!S.pz.sol.some(X=>parSame(X,R))){bad++;fl(this.rEls[i])}});
  const left=n*n-rs.reduce((s,R)=>s+R.w*R.h,0);
  if(bad)return `${bad} rectangle${bad>1?'s':''} faux (marqué${bad>1?'s':''}).`;
  return rs.length?`Rien de faux pour l’instant${left?` : ${left} case${left>1?'s':''} à couvrir.`:'.'}`:'Aucun rectangle tracé pour l’instant.'},
 hint(){const rs=S.st.rs,sol=S.pz.sol,n=S.pz.n;
  const wrong=rs.findIndex(R=>!sol.some(X=>parSame(X,R)));
  if(wrong>=0){S.st.hist.push(rs.map(x=>({...x})));rs.splice(wrong,1);this.render();say('Ce rectangle ne pouvait pas tenir : il a été retiré. +15 s');return}
  const start=[];sol.forEach((X,k)=>{if(rs.some(R=>parSame(R,X)))start.push([k,X])});
  const r=parSolve(n,S.pz.clues,2,start),st=r.steps.find(s=>s.why!=='donné');if(!st)return;
  const C=S.pz.clues[st.k],lab=C.a?`l’indice ${C.a}`:'l’indice sans nombre',v=st.via;
  const why=v.includes('essai')?`tout autre rectangle pour ${lab} priverait une case ou un autre indice de solution`
   :v.includes('commun')?`les cases déjà forcément prises par les indices voisins ne laissent qu’un rectangle à ${lab}`
   :st.why==='case'||v.includes('case')?`une case voisine ne peut être couverte que par ${lab}`
   :`un seul rectangle de cette taille et de cette forme tient autour de ${lab} sans toucher d’autre indice`;
  this.place({...st.R},true);say('Indice : '+why+'. +15 s')}};
REF.parcelles=[16,20];

const STOCK_PARCELLES={"facile":[{"n":5,"k":"1.4l,24.5h,5.6h,13.6h,22.3l,23.1c"},{"n":5,"k":"20.5h,1.5h,2.5h,3.4c,13.2l,18.4c"},{"n":5,"k":"10.5h,2.4c,18.4h,4.5h,11.4c,23.3l"},{"n":5,"k":"6.4c,8.6l,10.1c,11.4l,18.5l,23.5l"},{"n":5,"k":"10.5h,2.3l,9.5h,11.3h,13.6h,21.1c,23.2l"},{"n":5,"k":"0.1c,2.6h,13.5h,9.3h,5.4h,16.4c,24.2h"},{"n":5,"k":"1.6l,8.3h,4.5h,21.6h,22.3h,18.1c,23.1c"},{"n":5,"k":"10.3h,2.3l,14.4h,12.6h,8.3h,20.2h,23.4l"},{"n":5,"k":"1.6h,7.4h,8.5h,14.4h,15.4c,22.1c,24.1c"},{"n":5,"k":"2.3l,9.6h,7.3l,15.6l,23.4c,21.2l,22.1c"},{"n":5,"k":"6.4c,13.6h,9.5h,11.4c,22.2h,23.2h,20.2l"},{"n":5,"k":"3.5l,6.5l,15.3h,11.3l,19.3h,16.3l,23.3l"},{"n":5,"k":"3.5l,5.4h,6.3l,14.3h,12.6h,13.2h,23.2l"},{"n":5,"k":"1.4l,9.5h,15.3h,16.6h,8.3h,21.3l,23.1c"},{"n":5,"k":"1.6h,2.2h,18.4h,9.4h,22.3h,21.4c,24.2l"},{"n":5,"k":"1.3l,8.6h,10.4c,7.1c,12.2h,20.4c,18.4c,22.1c"},{"n":5,"k":"5.6l,8.3h,9.4h,16.4c,17.3h,23.2h,21.2l,24.1c"},{"n":5,"k":"0.4c,7.3h,3.2l,9.4c,15.3h,21.3h,22.2h,24.4c"},{"n":5,"k":"7.6l,4.2l,8.2h,19.4h,10.3l,20.4c,17.2l,23.2l"},{"n":5,"k":"0.3h,2.3l,4.5h,6.2h,17.3h,13.3h,16.4c,23.2l"},{"n":5,"k":"2.3l,4.2l,6.3l,8.4h,19.3h,11.6l,21.2l,22.1c,24.1c"},{"n":5,"k":"2.3l,3.4h,9.3h,5.2h,16.4h,17.3h,20.2h,24.2h,23.2l"},{"n":5,"k":"5.4c,12.4h,3.3h,9.3h,11.4c,18.1c,24.2h,20.3l,23.1c"},{"n":5,"k":"10.3h,1.3l,9.4h,7.3l,12.4c,13.3h,20.2h,22.2l,24.1c"},{"n":5,"k":"1.4l,9.3h,5.4c,12.4h,13.3h,20.2h,21.2h,24.2h,23.1c"},{"n":5,"k":"6.6h,2.1c,3.3h,9.4h,7.3h,21.4c,18.2h,22.1c,24.1c"},{"n":5,"k":"6.6h,2.3h,8.4c,23.3h,14.2h,15.2h,16.1c,22.2h,21.1c,24.1c"},{"n":5,"k":"5.2h,2.3l,14.3h,8.3l,12.3l,23.3h,15.1c,17.2l,19.2h,20.3l"},{"n":5,"k":"0.3h,1.5h,2.3h,3.2h,14.3h,23.3h,15.2h,17.2h,19.1c,24.1c"},{"n":5,"k":"0.1c,1.2h,8.4c,9.4h,15.4h,11.2l,23.3h,16.1c,22.2h,21.1c,24.1c"}],"moyen":[{"n":6,"k":"9.8,16.4,17.6,12.6,15.1,33.3h,25.6l,28.2h"},{"n":6,"k":"2.8,4.8h,24.3h,20.6l,26.4c,34.4,29.2,30.1c"},{"n":6,"k":"12.4h,13.5,8.3h,9.6h,22.4h,11.5,20.3h,24.2h,28.2,31.1c,35.1c"},{"n":6,"k":"0.6l,4.6,5.4,18.4,13.4h,32.4h,21.3,28.3h,35.2"},{"n":6,"k":"0.6,8.6,11.6,15.4,22.4,23.4h,24.4c,31.2"},{"n":6,"k":"1.6l,13.8,14.8,11.6,28.4,30.2l,33.2"},{"n":6,"k":"12.5,2.5l,14.6,28.5,23.4,21.6l,31.3,33.1,35.1c"},{"n":6,"k":"3.5,35.6,8.3l,21.5h,28.4h,13.4,26.4,24.2l,30.2,34.1c"},{"n":6,"k":"7.6,5.3,11.6l,18.4,25.3,32.4,23.3,28.4c,35.2h,31.1c"},{"n":6,"k":"18.6h,3.3l,16.6,5.4h,8.4,21.4,19.3,20.3h,35.2,33.1"},{"n":6,"k":"7.8,5.2,10.1,29.5h,19.4,21.4c,22.2,25.4c,32.4c,28.2"},{"n":6,"k":"18.4h,9.6,4.4,20.6,27.8,17.3h,24.2,31.2,35.1"},{"n":6,"k":"4.6l,12.6h,9.3,23.4,14.4c,22.2h,24.1,26.6,28.2,30.1c,35.1c"},{"n":6,"k":"0.6h,5.4,8.5,15.3,23.8,24.3h,25.3,27.2,35.2"},{"n":6,"k":"1.4l,10.4,5.3h,6.4c,20.8,18.4c,29.2h,28.2h,31.3,33.1c,35.1c"},{"n":6,"k":"4.6l,6.2l,8.3l,17.4,19.6,21.6,31.6,33.2,35.1c"},{"n":6,"k":"0.4c,8.8,4.4h,11.3h,24.3h,19.3,29.3,27.4,28.2h,31.2l"},{"n":6,"k":"2.3,3.5,4.5,29.5h,13.8,8.1c,14.4,31.2,33.2,35.1c"},{"n":6,"k":"2.4,4.6,5.5h,12.5h,7.4c,9.2h,26.4,27.3h,31.2,35.1"},{"n":6,"k":"0.3,4.4,11.3h,12.4,14.4c,28.6h,19.2,35.3,25.2l,33.4,34.1"},{"n":6,"k":"5.6,12.8,16.2,11.3h,19.2,20.3l,26.5,35.2,30.3,34.2"},{"n":6,"k":"0.6,9.4,22.5,23.5h,26.4,15.2,24.3,25.3h,33.2h,35.2l"},{"n":6,"k":"0.6,9.5,29.5,12.4c,26.3,27.3,22.4,30.2h,25.2h,32.2"},{"n":6,"k":"6.3,19.6,2.4c,4.6,20.4,24.3,22.1c,35.3,26.4c,28.2"},{"n":6,"k":"5.6l,12.6,15.6,16.4c,23.2,26.3,28.2,35.2,32.3,34.2l"},{"n":6,"k":"8.6,9.3,10.8,24.8h,20.2,21.2,26.2,28.2h,35.2h,33.1"},{"n":6,"k":"12.3,7.8l,5.3,14.3l,16.3h,19.3l,27.2,35.3h,30.6,34.2"},{"n":6,"k":"0.8,4.6,23.4,13.6l,21.3,26.6,29.2,33.1"},{"n":6,"k":"12.6,20.6,4.3,10.4c,29.5,24.3,25.2,27.2h,28.3,31.1,33.1"},{"n":6,"k":"6.3,2.3,4.5,5.3h,7.2,9.4h,25.3h,20.3h,24.3,23.3h,34.4l"}],"difficile":[{"n":7,"k":"42.7,16.9,11.6,19.6,27.4,43.8,38.0h,34.3,47.3"},{"n":7,"k":"35.7,3.3,6.3,8.8,13.0l,26.8,24.4,31.4,39.4,43.2,45.4"},{"n":7,"k":"21.0h,8.8,17.6,11.8,13.7,36.4,32.6,42.2,44.3"},{"n":7,"k":"2.4,4.8,13.5,21.4,29.6,9.4,23.4,24.3,47.6,42.2,48.0h,45.1"},{"n":7,"k":"14.0h,9.4,11.9,6.5,22.4c,24.4c,33.3,43.6,42.2,46.4,41.2,47.1"},{"n":7,"k":"8.8,9.6,6.0l,27.6,30.3,31.4,36.6,33.3,39.3,44.1,46.3"},{"n":7,"k":"21.6,8.8,38.6,18.4,13.8,29.4,32.3,33.0l,41.4,45.4"},{"n":7,"k":"1.5,12.4,21.0h,8.4,24.8,20.8,37.6,46.3,42.4,47.2"},{"n":7,"k":"10.8,4.3,19.4,20.0h,30.9,17.4,40.6,36.2,37.2,42.2l,48.4"},{"n":7,"k":"0.5,12.4,9.8,32.4,20.2,29.8l,47.4,27.0h,36.6,39.4"},{"n":7,"k":"0.3,3.4,8.3,13.0l,14.3,31.3,18.3,34.8,29.8,37.4,39.4,48.2"},{"n":7,"k":"21.5,8.6,4.6,19.4,6.3,24.4,27.0h,32.5,36.2,37.4,45.4,46.2"},{"n":7,"k":"1.4,2.4,41.7,16.4,10.0l,15.4,31.3,25.4,28.2,36.2h,40.6h,37.4,43.2"},{"n":7,"k":"0.4,2.6,5.3,20.6,17.6l,25.8,40.3,42.0h,44.6,46.2,48.2"},{"n":7,"k":"2.0l,3.4,6.4,15.3,32.6,33.4,34.3,36.9,45.4,48.2,42.2,44.1,47.1"},{"n":7,"k":"0.3,15.4,9.5,5.6,27.5,19.6,21.2,43.3,33.3,35.2,37.2,38.0c,48.4"},{"n":7,"k":"3.0l,27.8,7.2h,16.6,11.3,21.4,31.7,37.8,39.6"},{"n":7,"k":"3.5,5.4,6.0h,14.4,22.3,17.4,39.5,30.4c,36.3,40.3,34.3,35.2,45.4,46.1"},{"n":7,"k":"14.5,8.4h,16.6,3.4,26.4,27.6,31.4,18.0h,36.2,46.3,47.3,42.2,45.3,48.1"},{"n":7,"k":"3.4,18.3,13.4,7.3,31.5,15.4,23.3,26.5,27.3,39.3,29.4,44.0h,41.2,42.2,46.2"},{"n":7,"k":"0.2,6.5,7.3,17.6,11.3,39.0h,34.8,22.4,31.4,28.3,43.4,47.1,48.1"},{"n":7,"k":"14.6,10.4,5.3,13.3,17.5,21.4,23.1,24.4,39.6,41.0h,37.3,35.2,43.2l,47.2"},{"n":7,"k":"9.6,17.0h,4.5,19.4,20.6,16.3,21.3,42.3,29.3,44.3,40.2,39.2,47.2"},{"n":7,"k":"21.4,2.6,15.6,23.0h,18.5,27.8,35.2,31.4,40.4,42.1,46.3"},{"n":7,"k":"6.7,7.2,9.0l,26.6,21.6,23.6,25.3,40.6,36.4,37.2,45.4"},{"n":7,"k":"7.4,6.5,30.6,10.0h,26.6,13.2,22.6,38.3,41.4,46.3,40.3,35.4,45.1"},{"n":7,"k":"2.0l,12.3,27.5,21.8,23.3,31.8,26.2,37.2,36.4,40.4,46.5"},{"n":7,"k":"1.4,4.4,13.4,14.0l,31.6,19.6,23.6,41.2,42.2,36.2,46.4,43.2,48.1"},{"n":7,"k":"2.5,19.4,13.3,8.3,24.5,11.3,14.3h,29.6,27.1,32.4,48.3,42.4,44.2,46.0l"},{"n":7,"k":"28.5,1.4,17.6,5.3,12.6,29.3,37.4,32.6h,41.0h,35.2,43.4,47.2,48.1"}],"expert":[{"n":8,"k":"2.0l,13.4,6.3,39.5,17.9,59.7,28.3h,38.0h,32.3,49.3,34.4,45.4,55.3,53.3,57.2,61.3"},{"n":8,"k":"48.8,1.6,28.5,5.6,34.0h,19.4,45.8,31.3,52.3,47.2,51.2,53.2,58.0l,62.3"},{"n":8,"k":"56.8,9.4,3.0c,37.7,6.0h,51.8,28.5,41.4,46.1,47.2,54.2,58.2,61.1,63.1"},{"n":8,"k":"9.6,51.7,28.0h,5.0h,54.8,7.5,17.3,25.6,40.4,50.3,44.3,61.3h,55.3,56.2,59.1"},{"n":8,"k":"9.6,10.3,3.2,36.10,22.0h,15.0h,19.6,24.4,26.1,38.4,58.4,56.6,45.6,62.1"},{"n":8,"k":"0.9,11.3,14.6,15.5,28.6,54.6,25.0l,34.4,41.6,51.0c,44.4,63.3,58.6"},{"n":8,"k":"2.8,24.8,10.5,23.5,27.6,22.4,51.8,37.0h,54.3,49.0h,55.2,62.1"},{"n":8,"k":"10.6,3.5,51.6,14.0l,39.5,16.3,25.6h,30.6,42.3l,46.3,56.0l,53.8,59.1"},{"n":8,"k":"16.0h,9.3,10.9,37.5,22.7,39.7,25.6,51.4,44.0h,41.3,45.2,56.4,58.2,52.2,59.1,62.3"},{"n":8,"k":"16.7,2.4,11.6,13.4,6.0h,31.5,25.10,20.0h,53.5,63.3,59.2,58.3,61.1"},{"n":8,"k":"0.2,2.3,20.0h,5.3,33.10,43.6,13.5,31.0h,24.6,52.2,57.2,50.2h,53.3,62.5"},{"n":8,"k":"4.6,6.4,23.5,16.5,11.3,21.4,17.6,27.4,36.0c,38.3,42.0l,44.6,47.3,57.4,59.4,62.1"},{"n":8,"k":"1.3,11.0h,5.8,16.4,42.5,28.8,38.10,40.3,33.4,59.3,56.0h,58.2,53.4,57.1,62.2"},{"n":8,"k":"40.8,2.6,15.5,9.3,12.0h,38.8,34.6,19.2,35.0h,41.4,52.3,45.2,54.3,63.3,58.0l,59.1,61.1"},{"n":8,"k":"2.3,19.0h,7.9,33.8,26.3,31.3,34.3,45.6,47.4,48.6,43.4,59.3,62.0l"},{"n":8,"k":"9.6,4.3,30.8,39.0h,11.6,36.4,32.5,41.5,50.4,43.0h,61.4h,38.2,44.3,55.2,62.2,63.1"},{"n":8,"k":"9.6,27.4,4.4,6.3,23.5,24.4,18.2,21.0h,41.5,42.5,30.3,51.4,45.4,47.0h,56.2,54.2h,61.0l"},{"n":8,"k":"9.6,19.6,4.4,6.1,23.6,30.3,25.0c,50.0h,20.4,21.5,32.2,54.4,57.6,52.4,55.2,61.1"},{"n":8,"k":"8.0h,2.6,28.8,37.5,14.6,41.4,18.4,46.0h,34.4c,61.3,48.6,59.2,62.2"},{"n":8,"k":"16.5,17.8,27.5,4.4,5.0c,7.6,30.6,41.6,52.3,40.1,59.3,45.4,48.2,63.2,58.0l,60.3"},{"n":8,"k":"16.3h,1.6,11.3,20.6,14.4,7.5,24.2,25.2l,43.4,53.0h,42.6,54.3,48.3,55.3,57.0l,61.2"},{"n":8,"k":"16.3,49.8,13.0l,39.5,18.3,22.4,32.5,34.4,35.3,44.4,37.3,46.3,63.3,59.2,58.1,60.0l"},{"n":8,"k":"2.0l,3.0h,21.6,62.8,31.4,24.6,34.8,28.4c,43.2,39.3,49.6,53.4,51.2,56.1,60.2,63.1"},{"n":8,"k":"3.8,16.7,11.3,36.4,14.6,23.0h,17.5,18.0h,51.5,39.3,58.3,44.6,55.2,57.1,61.4,63.1"},{"n":8,"k":"1.8,6.0l,7.3,20.3,21.0h,16.6,19.4,31.5,42.4,35.2,37.3,46.2,48.0h,51.4,62.2,59.2,61.1"},{"n":8,"k":"24.8,3.5,7.0h,26.0h,11.4h,20.6,13.0h,30.4,37.3,32.3,41.2,59.3,46.2,50.4,61.2,56.1,60.1,62.2"},{"n":8,"k":"8.0h,1.5,2.6,11.6,14.4,23.4,21.0h,46.5,24.3,27.4,47.3,57.3,59.6,48.2,50.2,62.2"},{"n":8,"k":"17.8,19.9,6.2,7.0h,21.5,14.3,50.4,27.4,47.4,40.3,33.4,38.3,51.2,44.0h,53.0h,56.1,59.2,62.2"},{"n":8,"k":"8.10,5.0h,14.4,23.0h,16.6,27.3,44.6,37.4,41.0c,58.4,38.3,39.1,51.3,63.3,49.2,57.2,62.2"},{"n":8,"k":"16.4,4.0l,29.4,6.5,23.4,49.5,18.6,28.4,48.4,45.0h,47.3,43.4,54.2,60.2,57.0l,62.2,63.1"}]};
