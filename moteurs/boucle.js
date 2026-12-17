/* CSS:
.oc{background:var(--cell);border-radius:9px;transition:background .15s}
.oc.on{background:var(--tint)}
.oc.blk{background:light-dark(#0e1330,#060a24)}
.oc.err{box-shadow:inset 0 0 0 3px var(--thread)}
.won .oc:not(.blk){animation:wave .7s ease-out both;animation-delay:calc(var(--i)*12ms)}
svg.orb .ow line{stroke:light-dark(#0e1330,#eef1ff);stroke-linecap:round}
svg.orb .oe line{stroke:var(--thread);stroke-linecap:round}
*/
// Orbite (id boucle) : boucle fermée avec murs et cases sombres. Moteur testable sous node : ../boucle-engine.js
// Orbite engine: closed loop through every free cell, with black cells and walls.
// Puzzles are built so that a "human" solver (named rules, no guessing) solves them fully,
// which also proves the solution is unique.
function orbRnd(a){return Math.floor(Math.random()*a)}
function orbShuffle(a){for(let i=a.length-1;i>0;i--){const j=orbRnd(i+1);[a[i],a[j]]=[a[j],a[i]]}return a}

// Geometry: edges between orthogonal neighbours. E[i]=[a,b] with a<b ; CE[c]=edge ids of cell c.
function orbGeom(n){const N=n*n,E=[],CE=Array.from({length:N},()=>[]),key=new Map();
 for(let c=0;c<N;c++){const r=(c/n)|0,q=c%n;
  if(q<n-1){key.set(c*N+c+1,E.length);CE[c].push(E.length);CE[c+1].push(E.length);E.push([c,c+1])}
  if(r<n-1){key.set(c*N+c+n,E.length);CE[c].push(E.length);CE[c+n].push(E.length);E.push([c,c+n])}}
 const eid=(a,b)=>{const x=Math.min(a,b),y=Math.max(a,b);const k=key.get(x*N+y);return k==null?-1:k};
 return{n,N,E,CE,eid}}

// Random loop by growth: start from a 2x2 square, then repeatedly push one side of the loop outward
// (a-b becomes a-c-d-b). Cells never reached become black cells.
function orbLoop(n,preBlack){const N=n*n,blk=new Uint8Array(N);
 for(let k=0;k<preBlack;k++)blk[orbRnd(N)]=1;
 const sq=[];for(let r=0;r<n-1;r++)for(let q=0;q<n-1;q++){const c=r*n+q;if(!blk[c]&&!blk[c+1]&&!blk[c+n]&&!blk[c+n+1])sq.push(c)}
 if(!sq.length)return null;const s=sq[orbRnd(sq.length)];
 let cyc=[s,s+1,s+n+1,s+n];const inL=new Uint8Array(N);cyc.forEach(c=>inL[c]=1);
 const ok=c=>c>=0&&c<N&&!blk[c]&&!inL[c];
 for(;;){const cand=[];const L=cyc.length;
  for(let i=0;i<L;i++){const a=cyc[i],b=cyc[(i+1)%L];
   const offs=Math.abs(a-b)===1?[-n,n]:[-1,1];
   for(const o of offs){if(o===1&&(a%n===n-1||b%n===n-1))continue;if(o===-1&&(a%n===0||b%n===0))continue;
    const c=a+o,d=b+o;if(ok(c)&&ok(d))cand.push([i,c,d])}}
  if(!cand.length)break;const[i,c,d]=cand[orbRnd(cand.length)];cyc.splice(i+1,0,c,d);inL[c]=inL[d]=1}
 const black=[];for(let c=0;c<N;c++)if(!inL[c])black.push(c);
 return{cyc,black}}

const ORB_TEXT={
 mur:'un mur',noir:'une case sombre',pleine:'une voisine déjà complète (deux traits)',bord:'le bord',
 boucle:'un passage qui refermerait une petite boucle',essai:'un passage exclu par l’essai'};

// Solver. st: Int8Array over edges (-1 unknown, 0 out, 1 in). why: reason per edge.
// level: 1 = complete/corridor, 2 = + no premature loop, 3 = + one-move trial.
function orbSolver(G,free,F){const{E,CE,N}=G;
 function deg(st,c){let i=0,u=0;for(const e of CE[c]){if(st[e]===1)i++;else if(st[e]<0)u++}return[i,u]}
 // union-find over in-edges: comp sizes and closed sub-loop detection
 function comps(st){const p=new Int32Array(N).map((_,i)=>i),sz=new Int32Array(N).fill(1),ed=new Int32Array(N);
  const f=x=>{while(p[x]!==x){p[x]=p[p[x]];x=p[x]}return x};let bad=false,closed=false;
  for(let e=0;e<E.length;e++)if(st[e]===1){const a=f(E[e][0]),b=f(E[e][1]);if(a===b){ed[a]++;if(sz[a]<F)bad=true;else closed=true}else{p[a]=b;sz[b]+=sz[a];ed[b]+=ed[a]+1}}
  return{f,sz,bad,closed}}
 function contradiction(st){for(let c=0;c<N;c++){if(!free[c])continue;const[i,u]=deg(st,c);if(i>2||i+u<2)return true}
  if(comps(st).bad)return true;
  // connectivity of free cells through non-out edges
  let s=-1;for(let c=0;c<N;c++)if(free[c]){s=c;break}const seen=new Uint8Array(N),stk=[s];seen[s]=1;let cnt=1;
  while(stk.length){const c=stk.pop();for(const e of CE[c]){if(st[e]===0)continue;const o=E[e][0]===c?E[e][1]:E[e][0];if(!seen[o]&&free[o]){seen[o]=1;cnt++;stk.push(o)}}}
  return cnt<F}
 // One deduction step, in human priority order. Returns {rule,cell,set:[[e,v]],note} or null.
 function step(st,why,level){
  for(let c=0;c<N;c++){if(!free[c])continue;const[i,u]=deg(st,c);
   if(i===2&&u>0)return{rule:'pleine',cell:c,set:CE[c].filter(e=>st[e]<0).map(e=>[e,0])}}
  for(let c=0;c<N;c++){if(!free[c])continue;const[i,u]=deg(st,c);
   if(u>0&&i+u===2)return{rule:'couloir',cell:c,set:CE[c].filter(e=>st[e]<0).map(e=>[e,1])}}
  if(level>=2){const C=comps(st);
   for(let e=0;e<E.length;e++){if(st[e]>=0)continue;const[a,b]=E[e];
    if(C.f(a)===C.f(b)&&C.sz[C.f(a)]<F)return{rule:'boucle',cell:a,cell2:b,set:[[e,0]]}}}
  if(level>=3){for(let e=0;e<E.length;e++){if(st[e]>=0)continue;
    for(const v of[1,0]){const t=Int8Array.from(st);t[e]=v;if(propagate(t,null,2,true)==='x')return{rule:'essai',cell:E[e][0],cell2:E[e][1],tried:v,set:[[e,1-v]]}}}}
  return null}
 function propagate(st,why,level,quick){for(;;){if(quick&&contradiction(st))return'x';
   const s=step(st,why,level);if(!s)return contradiction(st)?'x':'ok';
   for(const[e,v]of s.set){st[e]=v;if(why)why[e]=s.rule}}}
 function init(walls){const st=new Int8Array(E.length).fill(-1),why=new Array(E.length).fill(null);
  for(let e=0;e<E.length;e++){const[a,b]=E[e];if(!free[a]||!free[b]){st[e]=0;why[e]='noir'}else if(walls.has(e)){st[e]=0;why[e]='mur'}}
  return{st,why}}
 function solve(walls,level){const{st,why}=init(walls);const used={pleine:0,couloir:0,boucle:0,essai:0};
  for(let k=0;k<4000;k++){const s=step(st,why,level);if(!s)break;used[s.rule]++;for(const[e,v]of s.set){st[e]=v;why[e]=s.rule}}
  const done=!st.some(x=>x<0)&&!contradiction(st);return{done,st,used}}
 return{deg,step,solve,init,contradiction,comps}}

const ORB_LV={facile:{n:5,level:1,pre:1},moyen:{n:6,level:2,pre:2},difficile:{n:7,level:2,pre:2},expert:{n:8,level:3,pre:3}};
function orbGenerate(lv){const D=ORB_LV[lv],G=orbGeom(D.n),{N,E,eid}=G;
 for(let attempt=0;attempt<60;attempt++){
  const L=orbLoop(D.n,D.pre);if(!L)continue;const F=L.cyc.length;
  const maxBlack=Math.round(N*(D.n<=5?.2:.16));if(L.black.length>maxBlack||L.black.length===0&&D.n%2)continue;
  const free=new Uint8Array(N).fill(1);L.black.forEach(c=>free[c]=0);
  const sol=new Set();for(let i=0;i<F;i++)sol.add(eid(L.cyc[i],L.cyc[(i+1)%F]));
  const walls=new Set();for(let e=0;e<E.length;e++){const[a,b]=E[e];if(free[a]&&free[b]&&!sol.has(e))walls.add(e)}
  const S=orbSolver(G,free,F);
  for(const w of orbShuffle([...walls])){walls.delete(w);if(!S.solve(walls,D.level).done)walls.add(w)}
  const r=S.solve(walls,D.level);if(!r.done)continue;
  // harder levels must actually need their top rule
  if(D.level>=2&&lv!=='moyen'&&!r.used[D.level===3?'essai':'boucle'])continue;
  if(D.level===3&&S.solve(walls,2).done)continue;
  return{n:D.n,black:L.black,walls:[...walls].map(e=>E[e]),loop:L.cyc,level:D.level,used:r.used}}
 throw new Error('orbite: génération impossible')}

// Hint from the player's state: list of in-edges [a,b]. Returns {wrong:[[a,b]...]} or {add:[[a,b]...],cell,cell2,text}.
function orbHint(pz,player){const G=orbGeom(pz.n),{N,E,eid}=G,free=new Uint8Array(N).fill(1);pz.black.forEach(c=>free[c]=0);
 const F=N-pz.black.length,sol=new Set();for(let i=0;i<F;i++)sol.add(eid(pz.loop[i],pz.loop[(i+1)%F]));
 const wrong=player.filter(([a,b])=>!sol.has(eid(a,b)));if(wrong.length)return{wrong};
 const walls=new Set(pz.walls.map(([a,b])=>eid(a,b))),S=orbSolver(G,free,F),{st,why}=S.init(walls);
 for(const[a,b]of player)st[eid(a,b)]=1;
 for(let k=0;k<4000;k++){const s=S.step(st,why,3);if(!s)break;
  for(const[e,v]of s.set){st[e]=v;why[e]=s.rule}
  const adds=s.set.filter(([,v])=>v===1).map(([e])=>E[e]);if(!adds.length)continue;
  let text;
  if(s.rule==='couloir'){const c=s.cell,closed=G.CE[c].filter(e=>st[e]===0).map(e=>why[e]);
   const border=4-G.CE[c].length;const parts=[...new Set(closed.map(w=>ORB_TEXT[w]))];if(border)parts.unshift(ORB_TEXT.bord);
   const list=parts.length>1?parts.slice(0,-1).join(', ')+' et '+parts[parts.length-1]:parts[0];
   text='La case surlignée n’a plus que deux côtés ouverts : les autres sont fermés par '+list+'. La boucle passe donc par les deux.'}
  else text=s.tried===0?'Essai : si la boucle ne passait pas entre ces deux cases, une case se retrouverait sans issue ou une petite boucle se fermerait. Le passage est donc obligatoire.':'Déduction forcée.';
  return{add:adds,cell:s.cell,cell2:s.cell2,text}}
 return{add:[],text:'Aucune déduction trouvée depuis cette position.'}}

// Compact stock format {n,l,b:[black cells],w:[wall edge ids]} -> full puzzle (loop rebuilt by the solver).
function orbEncode(pz){const G=orbGeom(pz.n);return{n:pz.n,l:pz.level,b:pz.black,w:pz.walls.map(([a,b])=>G.eid(a,b))}}
function orbDecode(d){const G=orbGeom(d.n),{N,E,CE}=G,free=new Uint8Array(N).fill(1);d.b.forEach(c=>free[c]=0);const F=N-d.b.length;
 const r=orbSolver(G,free,F).solve(new Set(d.w),3);if(!r.done)throw new Error('orbite: grille de stock invalide');
 const s=[...Array(N).keys()].find(c=>free[c]),loop=[s];let prev=-1,c=s;
 for(;;){const e=CE[c].find(e=>r.st[e]===1&&(E[e][0]===c?E[e][1]:E[e][0])!==prev);const o=E[e][0]===c?E[e][1]:E[e][0];if(o===s)break;loop.push(o);prev=c;c=o;if(loop.length>F)break}
 return{n:d.n,black:d.b.slice(),walls:d.w.map(e=>E[e]),loop,level:d.l}}

const STOCK_BOUCLE={"facile":[{"n":5,"l":1,"b":[2,3,4],"w":[16,12,33,27,37,9]},{"n":5,"l":1,"b":[0,5,14],"w":[13,5,37,31,23]},{"n":5,"l":1,"b":[20,23,24],"w":[17,25,5,14,9]},{"n":5,"l":1,"b":[18,19,22,23,24],"w":[7,3,18]},{"n":5,"l":1,"b":[14],"w":[9,31,2,34,23,13]},{"n":5,"l":1,"b":[0,1,5,6,10],"w":[15,33,32]},{"n":5,"l":1,"b":[0,15,20,21,22],"w":[25,16,7]},{"n":5,"l":1,"b":[0,1,4],"w":[37,18,12,31]},{"n":5,"l":1,"b":[20,23,24],"w":[22,24,20,7]},{"n":5,"l":1,"b":[0,1,2],"w":[23,29,30,24]},{"n":5,"l":1,"b":[24],"w":[27,24,32,2,9]},{"n":5,"l":1,"b":[0,1,5,6,24],"w":[32,22]},{"n":5,"l":1,"b":[2,3,4],"w":[29,16,31,24]},{"n":5,"l":1,"b":[15,16,20,21,24],"w":[22,3]},{"n":5,"l":1,"b":[0,1,2],"w":[12,32,19,31]},{"n":5,"l":1,"b":[0,18,19,23,24],"w":[7,18]},{"n":5,"l":1,"b":[0,23,24],"w":[15,16,29]},{"n":5,"l":1,"b":[0,3,4,8,9],"w":[32,27]},{"n":5,"l":1,"b":[4,15,20],"w":[29,34,25]},{"n":5,"l":1,"b":[4,9,24],"w":[32,12,19]},{"n":5,"l":1,"b":[12],"w":[18,5,38,24]},{"n":5,"l":1,"b":[2,19,24],"w":[9,23,31]},{"n":5,"l":1,"b":[0,13,14],"w":[20,5,34]},{"n":5,"l":1,"b":[4,20,21],"w":[21,5,10]},{"n":5,"l":1,"b":[2],"w":[23,18,11,22]},{"n":5,"l":1,"b":[2],"w":[24,14,38,20]},{"n":5,"l":1,"b":[0,1,24],"w":[22,23]},{"n":5,"l":1,"b":[0,15,20],"w":[31,32]},{"n":5,"l":1,"b":[0,4,5],"w":[32,33]},{"n":5,"l":1,"b":[10,19,24],"w":[31,32]}],"moyen":[{"n":6,"l":2,"b":[0,1,2,6,12,17],"w":[38,40,37]},{"n":6,"l":2,"b":[0,15,18,24,30,31],"w":[7,40,30]},{"n":6,"l":2,"b":[12,17,23,29,30,35],"w":[7,51,27,24]},{"n":6,"l":2,"b":[2,8,24,30],"w":[50,30,51,27]},{"n":6,"l":2,"b":[0,5,6,14],"w":[39,38,58,42]},{"n":6,"l":2,"b":[0,3,23,29,30,35],"w":[25,26]},{"n":6,"l":2,"b":[24,25,26,30,31,32],"w":[14,27,29,6,39]},{"n":6,"l":2,"b":[21,32],"w":[20,19,22,16]},{"n":6,"l":2,"b":[5,26,30,31,32,33],"w":[7,3,25,29,39]},{"n":6,"l":2,"b":[0,1,6,7],"w":[38,32,58,6,37]},{"n":6,"l":2,"b":[2,18,24,30],"w":[18,21,39,40]},{"n":6,"l":2,"b":[15,24,30,35],"w":[49,31,24]},{"n":6,"l":2,"b":[24,30,34,35],"w":[13,29,27,7,40,12]},{"n":6,"l":2,"b":[12,13,34,35],"w":[26,41,38,9,19]},{"n":6,"l":2,"b":[26,30,31,32],"w":[43,9,35,14]},{"n":6,"l":2,"b":[2,5,29,30,31,35],"w":[25,46]},{"n":6,"l":2,"b":[23,32],"w":[37,24,23,7]},{"n":6,"l":2,"b":[2,5,11,18],"w":[52,48,36]},{"n":6,"l":2,"b":[0,6,12,15,23,30],"w":[38]},{"n":6,"l":2,"b":[2,3,20,35],"w":[39,26]},{"n":6,"l":2,"b":[5,11,12,17],"w":[35,56,26,16]},{"n":6,"l":2,"b":[3,4,5,9],"w":[52,35,42]},{"n":6,"l":2,"b":[24,27,30,33],"w":[4,11,21]},{"n":6,"l":2,"b":[0,17,18,23],"w":[5,48,42]},{"n":6,"l":2,"b":[14,30],"w":[23,52,3,21]},{"n":6,"l":2,"b":[0,3,22,23],"w":[36,47]},{"n":6,"l":2,"b":[22,23,28,29,34,35],"w":[35,44,18,12]},{"n":6,"l":2,"b":[5,11,16,17],"w":[15,16,40,39]},{"n":6,"l":2,"b":[2,5,20,23],"w":[42,49]},{"n":6,"l":2,"b":[20,23],"w":[42,2]}],"difficile":[{"n":7,"l":2,"b":[2,3,4,5,6,10,13],"w":[49,80,65,82,33,46]},{"n":7,"l":2,"b":[14,21,30],"w":[61,34,46,62,70,7,30,45]},{"n":7,"l":2,"b":[5,6,12,13,28],"w":[74,47,18,2,58,17,72]},{"n":7,"l":2,"b":[0,3,4,21,28],"w":[42,31,46,49,21,70,63]},{"n":7,"l":2,"b":[0,1,4,7,14],"w":[76,37,73,32,52,55]},{"n":7,"l":2,"b":[6,21,22,27,34],"w":[79,20,48,59,16]},{"n":7,"l":2,"b":[0,1,2,7,14,20,21],"w":[74,32,59,21,70,64]},{"n":7,"l":2,"b":[28,40,41,47,48],"w":[35,43,14,17,24,31,22]},{"n":7,"l":2,"b":[14,15,20,47,48],"w":[48,56,44,34,70,18]},{"n":7,"l":2,"b":[3,10,42,43,44],"w":[82,42,50,52,21]},{"n":7,"l":2,"b":[2,21,28,35,42,43,44],"w":[8,82,60,33,48,47,43]},{"n":7,"l":2,"b":[6,14,15,41,46,47,48],"w":[53,38,46,43,6,32,56]},{"n":7,"l":2,"b":[0,41,48],"w":[21,67,31,69,36,27,63,17,60]},{"n":7,"l":2,"b":[2,9,20,27,48],"w":[59,50,52,44,21,56]},{"n":7,"l":2,"b":[2,40,41,47,48],"w":[59,17,8,80,46,37]},{"n":7,"l":2,"b":[14,31,46,47,48],"w":[16,8,19,22,54]},{"n":7,"l":2,"b":[0,1,20,24,35,42,43],"w":[82,31,20]},{"n":7,"l":2,"b":[0,1,28,29,48],"w":[18,58,57,60,25,33,6]},{"n":7,"l":2,"b":[0,1,6,23,46],"w":[51,46,57]},{"n":7,"l":2,"b":[14,31,32,39,46],"w":[11,16,7,65,35,21]},{"n":7,"l":2,"b":[0,17,44],"w":[25,44,22,39,74]},{"n":7,"l":2,"b":[0,3,10,39,46],"w":[79,50,28]},{"n":7,"l":2,"b":[17,24,34,35,42],"w":[58,69,28,55,36]},{"n":7,"l":2,"b":[5,6,12,13,18],"w":[28,65,45,15,75,68,17,56]},{"n":7,"l":2,"b":[0,3,18,37,44],"w":[82,54,48,30]},{"n":7,"l":2,"b":[6,13,33,34,44],"w":[28,2,42,34,19]},{"n":7,"l":2,"b":[0,3,4,10,17,23,30],"w":[38,63]},{"n":7,"l":2,"b":[20,37,44],"w":[32,60,64,41,5,58,30]},{"n":7,"l":2,"b":[18,19,20],"w":[14,73,75,55,52]},{"n":7,"l":2,"b":[14,15,18],"w":[18,59,75,46,67,52]}],"expert":[{"n":8,"l":3,"b":[7,15,35,63],"w":[9,58,62,37,21,101,82,32,41]},{"n":8,"l":3,"b":[23,31,34,39,60,61],"w":[81,51,11,7,82,40,21,90,70,35,15,60]},{"n":8,"l":3,"b":[0,3,40,54,55,61,62,63],"w":[22,32,10,69,36,80,28,56]},{"n":8,"l":3,"b":[0,1,5,6,7,8,9,63],"w":[36,64,84,75,106,87,63,80,48,83,23]},{"n":8,"l":3,"b":[16,23,31,42],"w":[20,47,96,39,51,28,75,85,55,66,4,49,97]},{"n":8,"l":3,"b":[2,5,6,7,10,15,32,39,60,63],"w":[71,49,41,56]},{"n":8,"l":3,"b":[0,6,7,8,14,15,16,37],"w":[47,21,96,80,63,4,88,110,50]},{"n":8,"l":3,"b":[20,24,39,48,52,56,60,63],"w":[20,26,56,33,21]},{"n":8,"l":3,"b":[30,31,34,35,40,48,56,57],"w":[2,33,108,6,73,87,39,40]},{"n":8,"l":3,"b":[0,7,8,15,48,56],"w":[20,17,94,85,51,87,46,109,23,64]},{"n":8,"l":3,"b":[7,16,24,31,32,40],"w":[5,47,98,65,53,21,96,24,85,51,78,43]},{"n":8,"l":3,"b":[19,27,34,56],"w":[13,110,44,30,41,3,58,73]},{"n":8,"l":3,"b":[32,33,54,55,60,61,62,63],"w":[47,81,59,95,25,51,3,6,68]},{"n":8,"l":3,"b":[2,5,6,7,13,14,15,22,23,40],"w":[100,58,79,86,37,80]},{"n":8,"l":3,"b":[4,7,24,32,44,47],"w":[32,88,41,78,49,79,43]},{"n":8,"l":3,"b":[16,21,24,56,57,61],"w":[68,47,29,67,81,71,19,18]},{"n":8,"l":3,"b":[0,1,8,9,22,23,40,47,48,56],"w":[21,84,88]},{"n":8,"l":3,"b":[3,6,7,16,40,45,62,63],"w":[34,81,70,25,37,49,79]},{"n":8,"l":3,"b":[4,7,16,17,24,43,54,55,62,63],"w":[58,24,92,54,51,69]},{"n":8,"l":3,"b":[24,25,34,56,62,63],"w":[82,39,79,52,73,56,25,7,11]},{"n":8,"l":3,"b":[6,7,20,27,28,35,36,58],"w":[45,89,86,65,20,70]},{"n":8,"l":3,"b":[2,10,18,30,31,39,62,63],"w":[62,93,64,81,21]},{"n":8,"l":3,"b":[22,23,48,49,56,57,58,59],"w":[85,65,64,60,84,67,2,21,54,30,23]},{"n":8,"l":3,"b":[4,5,16,17,31,56,57,60],"w":[85,70,26,51,47,71]},{"n":8,"l":3,"b":[6,7,14,15,16,19,26,61],"w":[40,73,62]},{"n":8,"l":3,"b":[23,31,36,54,55,58,62,63],"w":[22,46,26,16,37,52]},{"n":8,"l":3,"b":[18,42,55,61,62,63],"w":[92,13,42,57,83,33,41,22,50]},{"n":8,"l":3,"b":[0,7,8,16,17,18,24,29,55,63],"w":[80,70,11,92,96,65]},{"n":8,"l":3,"b":[6,7,14,15,45,56,62,63],"w":[17,20,43,3]},{"n":8,"l":3,"b":[18,23,42,43,52,60],"w":[28,22,15]}]};

/* ---------- Orbite : boucle fermée ---------- */
G.boucle={name:'Orbite',rule:"Trace une seule boucle fermée qui passe par toutes les cases claires, sans franchir les murs.",
 sizes:{facile:'5×5',moyen:'6×6',difficile:'7×7',expert:'8×8'},
 how:["Glisse le doigt d’une case à sa voisine pour tracer un trait (pas de diagonale).","Commence un geste sur un trait existant et repasse dessus pour l’effacer.",
  "La boucle passe exactement une fois par chaque case claire et se referme sur elle-même.","Les cases sombres sont hors jeu ; les murs épais ne se franchissent pas.",
  "Clé de lecture : une case qui n’a plus que deux côtés ouverts impose le passage par les deux. Une case déjà traversée ferme ses autres côtés."],
 make(l){const d=typeof takeStock==='function'?takeStock('boucle',l):null;if(d)return Object.assign(orbDecode(d),{no:d.no,tot:d.tot});return orbGenerate(l)},
 init:()=>({e:[],hist:[]}),
 mount(){const n=S.pz.n,pz=S.pz;svg.style.display='none';grid.style.gap='4px';grid.style.gridTemplateColumns=grid.style.gridTemplateRows=`repeat(${n},minmax(0,1fr))`;
  this.G=orbGeom(n);this.blk=new Set(pz.black);this.W=new Set(pz.walls.map(([a,b])=>this.G.eid(a,b)));this.F=n*n-pz.black.length;
  this.sol=new Set(pz.loop.map((c,i)=>this.G.eid(c,pz.loop[(i+1)%pz.loop.length])));
  grid.innerHTML=Array.from({length:n*n},(_,c)=>`<div class="oc${this.blk.has(c)?' blk':''}" data-c="${c}" style="--i:${c}"></div>`).join('');this.cells=[...grid.children];
  $('links').innerHTML='<svg class="orb" aria-hidden="true"><g class="ow"></g><g class="oe"></g></svg>';
  board.setAttribute('aria-label','Plateau Orbite : glisse d’une case à l’autre pour tracer la boucle.');this.resize()},
 geo(){const n=S.pz.n,W=board.clientWidth||320,gp=4,s=(W-(n-1)*gp)/n;return{n,W,gp,s,cx:c=>(c%n)*(s+gp)+s/2,cy:c=>Math.floor(c/n)*(s+gp)+s/2}},
 resize(){const g=this.geo(),o=$('links').querySelector('svg.orb');if(!o)return;o.setAttribute('viewBox',`0 0 ${g.W} ${g.W}`);
  o.querySelector('.ow').innerHTML=S.pz.walls.map(([a,b])=>{const k=g.s/2+g.gp/2,h=g.s/2+g.gp/2;
   if(b===a+1){const x=g.cx(a)+k,y=g.cy(a);return `<line x1="${x}" y1="${y-h}" x2="${x}" y2="${y+h}"/>`}
   const y=g.cy(a)+k,x=g.cx(a);return `<line x1="${x-h}" y1="${y}" x2="${x+h}" y2="${y}"/>`}).join('');
  o.querySelector('.ow').setAttribute('stroke-width',g.gp+3);this.render()},
 deg(c,E){let d=0;for(const e of this.G.CE[c])if(E.has(e))d++;return d},
 render(){const g=this.geo(),E=new Set(S.st.e),o=$('links').querySelector('svg.orb');if(!o)return;
  const oe=o.querySelector('.oe');oe.setAttribute('stroke-width',g.s*.3);
  oe.innerHTML=S.st.e.map(e=>{const[a,b]=this.G.E[e];return `<line x1="${g.cx(a)}" y1="${g.cy(a)}" x2="${g.cx(b)}" y2="${g.cy(b)}"/>`}).join('');
  // closed sub-loops that miss cells
  const p=new Int32Array(g.n*g.n).map((_,i)=>i),f=x=>{while(p[x]!==x){p[x]=p[p[x]];x=p[x]}return x},cyc=new Set();
  for(const e of S.st.e){const[a,b]=this.G.E[e],ra=f(a),rb=f(b);if(ra===rb)cyc.add(ra);else p[ra]=rb}
  const small=new Set();if(S.st.e.length<this.F||cyc.size>1)for(const r of cyc){const rr=f(r);this.cells.forEach((_,c)=>{if(f(c)===rr&&this.deg(c,E))small.add(c)})}
  this.cells.forEach((el,c)=>{el.classList.toggle('on',this.deg(c,E)>0);el.classList.toggle('err',small.has(c))});
  if(small.size)say('Cette boucle se referme sans passer par toutes les cases : ouvre-la.');},
 cellAt(e,strict){const r=board.getBoundingClientRect(),n=S.pz.n,fx=(e.clientX-r.left)/r.width*n,fy=(e.clientY-r.top)/r.height*n;
  if(fx<0||fy<0||fx>=n||fy>=n)return -1;if(strict){const ox=fx%1,oy=fy%1;if(Math.min(ox,1-ox,oy,1-oy)<.15)return -1}return Math.floor(fy)*n+Math.floor(fx)},
 down(e){const c=this.cellAt(e);if(c<0||this.blk.has(c))return;this.dr={last:c,mode:null,saved:false};try{board.setPointerCapture(e.pointerId)}catch(_){}say('')},
 move(e){if(!this.dr)return;const c=this.cellAt(e,true);if(c<0||c===this.dr.last)return;const n=S.pz.n;
  let a=this.dr.last;const ar=Math.floor(a/n),aq=a%n,cr=Math.floor(c/n),cq=c%n;if(ar!==cr&&aq!==cq)return;
  const st=ar===cr?Math.sign(cq-aq):n*Math.sign(cr-ar);let ch=false;
  while(a!==c){const b=a+st;if(!this.link(a,b))break;a=b;ch=true}if(ch){this.render();this.check()}},
 link(a,b){if(this.blk.has(b))return false;const e=this.G.eid(a,b);if(e<0)return false;
  if(this.W.has(e)){say('Un mur bloque ce passage.');return false}
  const E=new Set(S.st.e),has=E.has(e),d=this.dr;d.mode=d.mode||(has?'del':'add');
  if(d.mode==='add'&&!has){if(this.deg(a,E)>=2||this.deg(b,E)>=2){fl(this.cells[this.deg(a,E)>=2?a:b]);say('Une case ne reçoit que deux traits : un pour entrer, un pour sortir.');return false}
   if(!d.saved){S.st.hist.push(S.st.e.slice());d.saved=true}S.st.e.push(e);start();buzz();popEl(this.cells[b])}
  else if(d.mode==='del'&&has){if(!d.saved){S.st.hist.push(S.st.e.slice());d.saved=true}S.st.e=S.st.e.filter(x=>x!==e)}
  d.last=b;return true},
 up(){this.dr=null},
 check(){const e=S.st.e;if(e.length!==this.F)return;const E=new Set(e);if(this.cells.some((_,c)=>!this.blk.has(c)&&this.deg(c,E)!==2))return;
  const n=S.pz.n,s=this.cells.findIndex((_,c)=>!this.blk.has(c)),seen=new Set([s]),stk=[s];
  while(stk.length){const c=stk.pop();for(const x of this.G.CE[c])if(E.has(x)){const[a,b]=this.G.E[x],o=a===c?b:a;if(!seen.has(o)){seen.add(o);stk.push(o)}}}
  if(seen.size===this.F)win()},
 undo(){const h=S.st.hist.pop();if(h){S.st.e=h;say('');this.render()}},
 hint(){const pl=S.st.e.map(e=>this.G.E[e]),h=orbHint(S.pz,pl);S.st.hist.push(S.st.e.slice());
  if(h.wrong){const bad=new Set(h.wrong.map(([a,b])=>this.G.eid(a,b)));S.st.e=S.st.e.filter(x=>!bad.has(x));this.render();
   h.wrong.forEach(([a,b])=>{fl(this.cells[a]);fl(this.cells[b])});say(`${bad.size} trait${bad.size>1?'s':''} hors de la solution retiré${bad.size>1?'s':''}. Repars de là. +15 s`);return}
  if(!h.add.length){S.st.hist.pop();say(h.text);return}
  for(const[a,b]of h.add){const e=this.G.eid(a,b);if(!S.st.e.includes(e))S.st.e.push(e)}
  this.render();fl(this.cells[h.cell]);if(h.cell2!=null)fl(this.cells[h.cell2]);say(h.text+' +15 s');this.check()},
 verify(){const w=S.st.e.filter(e=>!this.sol.has(e));w.forEach(e=>{const[a,b]=this.G.E[e];fl(this.cells[a]);fl(this.cells[b])});
  return w.length?`${w.length} trait${w.length>1?'s':''} hors de la solution (cases marquées).`:S.st.e.length?`Aucun trait faux pour l’instant (${S.st.e.length} sur ${this.F}).`:'Rien à vérifier : trace un premier trait.'}};
