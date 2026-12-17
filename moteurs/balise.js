/* CSS:
.bz{position:relative;border:0;padding:0;background:var(--rc);display:grid;place-items:center;color:var(--ink);box-shadow:inset 0 0 0 .5px rgba(14,19,48,.18)}
.bz.t{border-top:2.5px solid var(--node)}.bz.b{border-bottom:2.5px solid var(--node)}.bz.l{border-left:2.5px solid var(--node)}.bz.r{border-right:2.5px solid var(--node)}
.bz svg{position:static;width:66%;height:66%}.bz svg circle{fill:var(--thread)}.bz svg .in{fill:#fff}
.bz i{width:22%;height:22%;border-radius:50%;background:rgba(14,19,48,.45)}
.bz.err svg circle:first-child{fill:#0e1330}.bz.err{animation:shake .35s}
.bz.pop svg,.bz.pop i{animation:pop .2s ease-out}
.won .bz{animation:wave .7s ease-out both;animation-delay:calc(var(--i)*10ms)}
*/
// Balise : moteur (solveur humain par règles nommées) + bloc de jeu. Fichier navigateur, sans module.
// Balise engine : une balise par ligne, par colonne et par région, jamais deux balises qui se touchent (diagonales comprises).
// Grilles validées par un solveur « humain » : chaque pas est une déduction nommée, sans essai-erreur (sauf niveau expert : un essai d'un coup).
// API : bGenerate(level) -> {n, reg:[region par case], sol:[colonne de la balise par ligne], lvl, steps}
//       bHuman(n, reg, maxRule) -> {ok, rule (règle la plus dure utilisée), steps:[{r,t,place|elim,unit}]}
//       bHint(n, reg, marks) -> prochaine déduction expliquée depuis l'état du joueur (marks: 0 vide, 1 croix, 2 balise)
const BLVL={facile:{n:6,max:2,need:1},moyen:{n:7,max:2,need:2},difficile:{n:8,max:3,need:3},expert:{n:8,max:4,need:3}};
const BRULE=['','Case unique','Cases communes','Enfermement','Essai d’un coup'];
function bRand(a){return Math.floor(Math.random()*a)}
function bShuf(a){for(let i=a.length-1;i>0;i--){const j=bRand(i+1);[a[i],a[j]]=[a[j],a[i]]}return a}
function bSol(n){const col=[];const used=new Array(n).fill(false);
 (function rec(r){if(r===n)return true;for(const c of bShuf([...Array(n).keys()])){if(used[c]||(r&&Math.abs(c-col[r-1])<2))continue;used[c]=true;col[r]=c;if(rec(r+1))return true;used[c]=false}return false})(0);return col.slice()}
function bNb4(n,c){const r=(c/n)|0,q=c%n,l=[];if(r>0)l.push(c-n);if(r<n-1)l.push(c+n);if(q>0)l.push(c-1);if(q<n-1)l.push(c+1);return l}
function bGrow(n,sol){const N=n*n,reg=new Array(N).fill(-1),fr=[];
 sol.forEach((c,r)=>{reg[r*n+c]=r});
 // croissance aléatoire, avec un poids par région pour varier les tailles
 const w=sol.map(()=>.3+Math.random()*1.7);let left=N-n;
 while(left){const cand=[];for(let c=0;c<N;c++)if(reg[c]>=0)for(const d of bNb4(n,c))if(reg[d]<0)cand.push([d,reg[c]]);
  let tot=0;for(const[,g]of cand)tot+=w[g];let x=Math.random()*tot,pick=cand[0];for(const k of cand){x-=w[k[1]];if(x<=0){pick=k;break}}
  reg[pick[0]]=pick[1];left--}
 return reg}
function bAttack(n,reg){// cases exclues par une balise en c (sans c)
 const N=n*n,A=[];for(let c=0;c<N;c++){const r=(c/n)|0,q=c%n,s=new Set();
  for(let i=0;i<n;i++){s.add(r*n+i);s.add(i*n+q)}for(let d=0;d<N;d++)if(reg[d]===reg[c])s.add(d);
  for(let dr=-1;dr<=1;dr++)for(let dq=-1;dq<=1;dq++){const rr=r+dr,qq=q+dq;if(rr>=0&&qq>=0&&rr<n&&qq<n)s.add(rr*n+qq)}
  s.delete(c);A.push([...s])}return A}
function bUnits(n,reg){const U=[];for(let r=0;r<n;r++)U.push({t:'ligne',i:r,c:[...Array(n).keys()].map(q=>r*n+q)});
 for(let q=0;q<n;q++)U.push({t:'colonne',i:q,c:[...Array(n).keys()].map(r=>r*n+q)});
 for(let g=0;g<n;g++)U.push({t:'région',i:g,c:reg.map((x,c)=>x===g?c:-1).filter(c=>c>=0)});return U}
function bCombos(arr,k,f){const s=[];(function rec(i){if(s.length===k){f(s);return}for(let j=i;j<arr.length;j++){s.push(arr[j]);rec(j+1);s.pop()}})(0)}
// état : st[c] 0 possible, 1 exclue, 2 balise
function bSolver(n,reg){const A=bAttack(n,reg),U=bUnits(n,reg),N=n*n;
 const place=(st,c)=>{st[c]=2;for(const d of A[c])if(st[d]===0)st[d]=1};
 const cands=(st,u)=>u.c.filter(c=>st[c]===0);
 const done=(st,u)=>u.c.some(c=>st[c]===2);
 const bad=st=>U.some(u=>!done(st,u)&&!cands(st,u).length);
 // une seule déduction (la plus simple disponible jusqu'à maxRule) ; renvoie un pas ou null
 function step(st,maxRule,noTrial){
  for(const u of U){if(done(st,u))continue;const k=cands(st,u);if(k.length===1)return{r:1,place:k[0],unit:u}}
  if(maxRule<2)return null;
  for(const u of U){if(done(st,u))continue;const k=cands(st,u);if(!k.length)continue;
   let inter=new Set(A[k[0]]);for(const c of k.slice(1)){const a=new Set(A[c]);inter=new Set([...inter].filter(x=>a.has(x)))}
   const el=[...inter].filter(c=>st[c]===0);if(el.length)return{r:2,elim:el,unit:u,from:k}}
  if(maxRule<3)return null;
  const typ=['ligne','colonne','région'];
  for(let K=2;K<=Math.min(4,n-2);K++)for(const ta of typ)for(const tb of typ){if(ta===tb)continue;
   const UA=U.filter(u=>u.t===ta&&!done(st,u)),UB=U.filter(u=>u.t===tb&&!done(st,u));let res=null;
   bCombos(UA,K,S=>{if(res)return;const cs=new Set();S.forEach(u=>cands(st,u).forEach(c=>cs.add(c)));
    const hold=UB.filter(v=>v.c.some(c=>cs.has(c)));if(hold.length!==K)return;
    const el=[];hold.forEach(v=>cands(st,v).forEach(c=>{if(!cs.has(c))el.push(c)}));if(el.length)res={r:3,elim:el,unit:S.slice(),into:hold}});
   if(res)return res}
  if(maxRule<4||noTrial)return null;
  for(let c=0;c<N;c++){if(st[c])continue;const t=st.slice();place(t,c);
   for(let g=0;g<200;g++){if(bad(t))break;const s=step(t,3,true);if(!s)break;apply(t,s)}
   if(bad(t))return{r:4,elim:[c],test:c}}
  return null}
 function apply(st,s){if(s.place!=null)place(st,s.place);else s.elim.forEach(c=>{st[c]=1})}
 return{A,U,step,apply,place,bad}}
function bHuman(n,reg,maxRule){const S=bSolver(n,reg),st=new Array(n*n).fill(0),steps=[];let hard=0;
 for(let g=0;g<4*n*n;g++){if(S.bad(st))return{ok:false,steps,rule:hard,st};const s=S.step(st,maxRule);if(!s)break;S.apply(st,s);steps.push(s);hard=Math.max(hard,s.r)}
 const ok=st.filter(x=>x===2).length===n;return{ok,steps,rule:hard,st}}
function bMutate(n,reg,keep){// transfère une case frontière d'une région à une voisine, en gardant la connexité
 for(let t=0;t<50;t++){const c=bRand(n*n);if(keep.has(c))continue;const nb=bNb4(n,c).filter(d=>reg[d]!==reg[c]);if(!nb.length)continue;
  const g=reg[c],to=reg[nb[bRand(nb.length)]],cells=reg.map((x,i)=>x===g&&i!==c?i:-1).filter(i=>i>=0);
  const seen=new Set([cells[0]]),q=[cells[0]];while(q.length){const x=q.pop();for(const d of bNb4(n,x))if(reg[d]===g&&d!==c&&!seen.has(d)){seen.add(d);q.push(d)}}
  if(seen.size!==cells.length)continue;const r2=reg.slice();r2[c]=to;return r2}return reg}
function bProgress(h){return h.st.reduce((s,x)=>s+(x?1:0),0)}
function bGenerate(level,tries){const D=BLVL[level],n=D.n;
 for(let a=0;a<(tries||400);a++){const sol=bSol(n);let reg=bGrow(n,sol);const keep=new Set(sol.map((c,r)=>r*n+c));
  let h=bHuman(n,reg,D.max),p=bProgress(h);
  for(let it=0;it<120&&!h.ok;it++){const r2=bMutate(n,reg,keep),h2=bHuman(n,r2,D.max),p2=bProgress(h2);if(p2>=p){reg=r2;h=h2;p=p2}}
  if(!h.ok||h.rule<D.need)continue;
  // la solution déduite doit être celle tirée (elle l'est forcément : solution unique)
  const got=[];for(let r=0;r<n;r++)got.push(h.st.slice(r*n,r*n+n).indexOf(2));if(got.join()!==sol.join())continue;
  const cnt=[0,0,0,0,0];h.steps.forEach(s=>cnt[s.r]++);
  return{n,reg,sol,lvl:h.rule,cnt}}
 return null}
// Indice expliqué depuis la position du joueur. marks: 0 vide, 1 croix, 2 balise.
function bHint(n,reg,sol,marks){const S=bSolver(n,reg),N=n*n,st=new Array(N).fill(0);
 // 1) erreurs du joueur : balise mal placée ou croix sur une case-solution
 for(let c=0;c<N;c++){const r=(c/n)|0,isSol=sol[r]===c%n;if(marks[c]===2&&!isSol)return{kind:'err',cells:[c],text:'Cette balise est mal placée.'};if(marks[c]===1&&isSol)return{kind:'err',cells:[c],text:'Cette croix couvre une case qui doit porter une balise.'}}
 // 2) on part des balises du joueur (justes) et on cherche la déduction suivante
 for(let c=0;c<N;c++)if(marks[c]===2)S.place(st,c);
 for(let c=0;c<N;c++)if(marks[c]===1&&st[c]===0)st[c]=1;
 for(let g=0;g<N*2;g++){const s=S.step(st,4);if(!s)return null;
  const novel=s.place!=null?marks[s.place]!==2:s.elim.some(c=>marks[c]!==1);
  if(!novel){S.apply(st,s);continue}
  return Object.assign({kind:'step'},s,{text:bExplain(n,s)})}
 return null}
function bName(u){return u.t==='région'?'cette région':(u.t==='ligne'?'la ligne ':'la colonne ')+(u.i+1)}
function bExplain(n,s){
 if(s.r===1)return `Case unique : dans ${bName(s.unit)}, il ne reste qu'une case possible. La balise va là.`;
 if(s.r===2)return `Cases communes : quelle que soit la case choisie dans ${bName(s.unit)}, la balise exclurait les cases marquées. On peut les barrer.`;
 if(s.r===3){const k=s.unit.length,a=s.unit[0].t==='région'?`${k} régions`:`${k} ${s.unit[0].t}s`,b=s.into[0].t==='région'?'régions':s.into[0].t+'s';
  return `Enfermement : ces ${a} tiennent entièrement dans ${k} ${b}. Ces ${b} sont donc réservées : barre leurs autres cases.`}
 return 'Essai d’un coup : une balise sur la case marquée bloquerait toute une ligne, colonne ou région. Barre-la.'}

/* ---------- Balise : une balise par ligne, colonne et région ---------- */
const BCOL=['#ffd9d4','#d6defc','#ffe9b8','#cdeee0','#ead7f7','#fcd6ea','#d3eef7','#e6ecc4','#f3dcc8'];
REF.balise=[24,44];
G.balise={name:'Balise',rule:"Pose une balise par ligne, par colonne et par région, sans que deux balises se touchent.",
 sizes:{facile:'6×6',moyen:'7×7',difficile:'8×8',expert:'8×8'},
 how:["Tape une case : une croix (case exclue). Tape encore : une balise. Encore : case vide.","Glisse le doigt depuis une case vide pour poser des croix sur plusieurs cases.","Une seule balise par ligne, par colonne et par région de couleur.","Deux balises ne se touchent jamais, même en diagonale.","L'indice explique la déduction suivante et marque les cases concernées."],
 make(l){const d=takeStock('balise',l);if(d)return{...d};let p=null;while(!p)p=bGenerate(l,200);return{n:p.n,reg:p.reg,sol:p.sol,lvl:p.lvl}},
 init:()=>({m:new Array(S.pz.n*S.pz.n).fill(0),hist:[]}),cells:[],dr:null,
 mount(){const n=S.pz.n,reg=S.pz.reg;svg.style.display='none';$('links').innerHTML='';grid.style.gap='0px';
  grid.style.gridTemplateColumns=grid.style.gridTemplateRows=`repeat(${n},minmax(0,1fr))`;
  grid.innerHTML=reg.map((g,c)=>{const r=(c/n)|0,q=c%n,T=r>0&&reg[c-n]!==g,B=r<n-1&&reg[c+n]!==g,L=q>0&&reg[c-1]!==g,R=q<n-1&&reg[c+1]!==g;
   return `<button class="bz${T?' t':''}${B?' b':''}${L?' l':''}${R?' r':''}" data-c="${c}" style="--rc:${BCOL[g]};--i:${c}"></button>`}).join('');
  this.cells=[...grid.children];board.setAttribute('aria-label','Plateau Balise');this.render()},
 conflicts(){const n=S.pz.n,reg=S.pz.reg,m=S.st.m,P=[],bad=new Set();m.forEach((x,c)=>{if(x===2)P.push(c)});
  for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++){const a=P[i],b=P[j],ra=(a/n)|0,rb=(b/n)|0,qa=a%n,qb=b%n;
   if(ra===rb||qa===qb||reg[a]===reg[b]||(Math.abs(ra-rb)<=1&&Math.abs(qa-qb)<=1)){bad.add(a);bad.add(b)}}return bad},
 render(ch){const m=S.st.m,bad=this.conflicts();
  this.cells.forEach((el,c)=>{const v=m[c];if(el._v!==v){el.innerHTML=v===2?'<svg viewBox="0 0 10 10" aria-hidden="true"><circle cx="5" cy="5" r="3.6"/><circle cx="5" cy="5" r="1.4" class="in"/></svg>':v===1?'<i></i>':'';el._v=v;if(c===ch&&v)popEl(el)}
   el.classList.toggle('err',bad.has(c));el.setAttribute('aria-label',(v===2?'balise':v===1?'croix':'vide')+', ligne '+(((c/S.pz.n)|0)+1)+', colonne '+(c%S.pz.n+1))});
  say(bad.size?'Deux balises se gênent : même ligne, colonne ou région, ou cases qui se touchent.':'')},
 cellAt(e){const t=document.elementFromPoint(e.clientX,e.clientY);const b=t&&t.closest&&t.closest('.bz');return b?+b.dataset.c:-1},
 down(e){const c=this.cellAt(e);if(c<0)return;const m=S.st.m;S.st.hist.push(m.slice());start();buzz();
  this.dr={from:c,cross:m[c]===0,moved:false};m[c]=(m[c]+1)%3;this.render(c);board.setPointerCapture(e.pointerId);this.check()},
 move(e){const d=this.dr;if(!d||!d.cross)return;const c=this.cellAt(e);if(c<0||c===d.from&&!d.moved)return;d.moved=true;if(S.st.m[c]===0){S.st.m[c]=1;this.render(c)}},
 up(){this.dr=null},
 check(){const n=S.pz.n,m=S.st.m;for(let r=0;r<n;r++)if(m[r*n+S.pz.sol[r]]!==2)return;if(m.filter(x=>x===2).length===n)win()},
 undo(){const h=S.st.hist.pop();if(h){S.st.m=h;this.render()}},
 verify(){const n=S.pz.n,w=[];S.st.m.forEach((x,c)=>{const s=S.pz.sol[(c/n)|0]===c%n;if((x===2&&!s)||(x===1&&s))w.push(c)});w.forEach(c=>fl(this.cells[c]));
  return w.length?`${w.length} marque${w.length>1?'s':''} fausse${w.length>1?'s':''} (case${w.length>1?'s':''} signalée${w.length>1?'s':''}).`:'Aucune erreur pour l’instant.'},
 hint(){const p=S.pz,h=bHint(p.n,p.reg,p.sol,S.st.m);if(!h){say('Rien à déduire de plus : la grille est complète.');return}
  if(h.kind==='err'){h.cells.forEach(c=>fl(this.cells[c]));say(h.text+' +15 s');return}
  const m=S.st.m;S.st.hist.push(m.slice());let cs=[];
  if(h.place!=null){m[h.place]=2;cs=[h.place]}else{h.elim.forEach(c=>{if(m[c]!==1)m[c]=1});cs=h.elim}
  (h.unit&&!Array.isArray(h.unit)?h.unit.c:[]).forEach(c=>{const el=this.cells[c];if(el)el.animate([{outline:'3px solid #2340d9'},{outline:'0 solid transparent'}],{duration:1600})});
  this.render();cs.forEach(c=>fl(this.cells[c]));say(h.text+' +15 s');this.check()}};
