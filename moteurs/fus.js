// Confluence engine: merge tokens on neighbours until one remains
// token: number v>0 ; operator encoded as string '+1','+5','x4'
const FLV={facile:{r:4,t:5},moyen:{r:4,t:7},difficile:{r:5,t:9},expert:{r:5,t:11}};
function fmerge(a,b){// a moved onto b
 const na=typeof a==='number',nb=typeof b==='number';
 if(na&&nb)return a===b?a+b:null;
 if(!na&&!nb)return null;
 const v=na?a:b,o=na?b:a,k=+o.slice(1);
 return o[0]==='+'?v+k:v*k}
function fnb(r){const a=[];for(let c=0;c<r*r;c++){const y=(c/r)|0,x=c%r,l=[];if(y>0)l.push(c-r);if(y<r-1)l.push(c+r);if(x>0)l.push(c-1);if(x<r-1)l.push(c+1);a.push(l)}return a}
function fmoves(g,NB){const m=[];for(let a=0;a<g.length;a++){if(g[a]==null)continue;for(const b of NB[a]){if(g[b]==null)continue;const v=fmerge(g[a],g[b]);if(v!=null&&v<1000)m.push([a,b,v])}}return m}
function fsolve(g,NB,memo){// returns winning move or null; true if already won
 const cnt=g.filter(x=>x!=null).length;if(cnt===1)return true;
 const key=g.join('|');if(memo.has(key))return memo.get(key);memo.set(key,null);
 for(const[a,b,v]of fmoves(g,NB)){const h=g.slice();h[a]=null;h[b]=v;if(fsolve(h,NB,memo)){memo.set(key,[a,b]);return[a,b]}}
 return null}
function fwinrate(g,NB,tries){let w=0;for(let t=0;t<tries;t++){let h=g.slice();for(;;){const m=fmoves(h,NB);if(!m.length)break;const[a,b,v]=m[Math.floor(Math.random()*m.length)];h[a]=null;h[b]=v}if(h.filter(x=>x!=null).length===1)w++}return w/tries}
function fbuild(level){const D=FLV[level],r=D.r,N=r*r,NB=fnb(r);
 for(;;){const g=new Array(N).fill(null);const start=Math.floor(Math.random()*N);g[start]=D.t>8?[32,64][Math.floor(Math.random()*2)]:[16,32][Math.floor(Math.random()*2)];
  let ok=true;for(let k=1;k<D.t&&ok;k++){
   const nums=[];g.forEach((x,c)=>{if(typeof x==='number'&&x>=2&&NB[c].some(d=>g[d]==null))nums.push(c)});if(!nums.length){ok=false;break}
   nums.sort((a,b)=>g[b]-g[a]);const c=nums[Math.random()<.6?0:Math.floor(Math.random()*nums.length)],v=g[c],fr=NB[c].filter(d=>g[d]==null),d=fr[Math.floor(Math.random()*fr.length)];
   const opt=[];if(v%2===0){opt.push([v/2,v/2],[v/2,v/2],[v/2,v/2],[v/2,v/2])}if(v%4===0&&v>=8)opt.push([v/4,'x4'],[v/4,'x4']);if(v>=2&&v<=9)opt.push([v-1,'+1']);if(v>=6&&v<=12)opt.push([v-5,'+5']);
   if(!opt.length){ok=false;break}let[p,q]=opt[Math.floor(Math.random()*opt.length)];if(Math.random()<.5)[p,q]=[q,p];g[c]=p;g[d]=q}
  if(!ok||g.some(x=>typeof x==='number'&&x>16))continue;
  if(fsolve(g,NB,new Map())===null)continue;
  return{r,g}}}
function fwin(g,NB,memo){const c=g.filter(x=>x!=null).length;if(c===1)return true;const k=g.join('|');if(memo.has(k))return memo.get(k);
 let w=false;for(const[a,b,v]of fmoves(g,NB)){const h=g.slice();h[a]=null;h[b]=v;if(fwin(h,NB,memo)){w=true;break}}memo.set(k,w);return w}
function fscore(g,NB){// bits of choice needed along a winning line
 const memo=new Map();let s=0,h=g.slice();for(;;){const m=fmoves(h,NB);if(!m.length)break;const good=m.filter(([a,b,v])=>{const x=h.slice();x[a]=null;x[b]=v;return fwin(x,NB,memo)});
  if(!good.length)break;s+=Math.log2(m.length/good.length);const[a,b,v]=good[Math.floor(Math.random()*good.length)];h[a]=null;h[b]=v}return s}
function fcenter(p){const r=p.r,g=p.g;let x0=r,x1=0,y0=r,y1=0;g.forEach((v,c)=>{if(v==null)return;const y=(c/r)|0,x=c%r;x0=Math.min(x0,x);x1=Math.max(x1,x);y0=Math.min(y0,y);y1=Math.max(y1,y)});
 const dx=Math.floor((r-1-x1-x0)/2),dy=Math.floor((r-1-y1-y0)/2),h=new Array(r*r).fill(null);g.forEach((v,c)=>{if(v!=null)h[c+dy*r+dx]=v});p.g=h;return p}
function fgenerate(level,cands){const NB0=fnb(FLV[level].r);let best=null;
 for(let i=0;i<(cands||5);i++){const p=fbuild(level);p.score=fscore(p.g,NB0);if(!best||(level==='facile'?p.score<best.score:p.score>best.score))best=p}
 return fcenter(best)}
if(typeof module!=='undefined')module.exports={fscore,fgenerate,fsolve,fnb,fmerge,fwinrate,fbuild,FLV};
