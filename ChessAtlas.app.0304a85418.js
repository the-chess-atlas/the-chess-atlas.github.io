
const Chess=(function(){
'use strict';
const START='rnbqkbnr/pppppppp/8/8/8/8/PPPPPPPP/RNBQKBNR w KQkq - 0 1';
const N_OFF=[33,31,18,14,-14,-18,-31,-33],K_OFF=[1,-1,16,-16,17,15,-15,-17],B_DIR=[17,15,-15,-17],R_DIR=[1,-1,16,-16];
const VAL=[0,100,320,330,500,900,20000];
function sqName(s){return 'abcdefgh'[s&7]+((s>>4)+1);}
function nameSq(n){return (n.charCodeAt(1)-49)*16+(n.charCodeAt(0)-97);}

// ---------- zobrist ----------
let seed=123456789;
function rnd(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed|0;}
const Z1=[],Z2=[];
for(let i=0;i<13;i++){Z1.push(new Int32Array(128));Z2.push(new Int32Array(128));for(let j=0;j<128;j++){Z1[i][j]=rnd();Z2[i][j]=rnd();}}
const ZC1=new Int32Array(16),ZC2=new Int32Array(16),ZE1=new Int32Array(128),ZE2=new Int32Array(128);
for(let i=0;i<16;i++){ZC1[i]=rnd();ZC2[i]=rnd();}
for(let i=0;i<128;i++){ZE1[i]=rnd();ZE2[i]=rnd();}
const ZS1=rnd(),ZS2=rnd();
const CASTMASK=new Int8Array(128).fill(15);
CASTMASK[0]=13;CASTMASK[4]=12;CASTMASK[7]=14;CASTMASK[112]=7;CASTMASK[116]=3;CASTMASK[119]=11;

class Pos{
 constructor(){
  this.b=new Int8Array(128);this.side=1;this.cast=0;this.ep=-1;this.half=0;this.full=1;this.ksq=[4,116];this.h1=0;this.h2=0;this.n=0;
  // the undo record starts small and doubles when a game runs longer: a position is made tens of thousands of times
  // (opening indexes, analysis keys), and a full-size record each time was most of the cost
  const M=32;
  this.uM=new Int32Array(M);this.uCap=new Int8Array(M);this.uCast=new Uint8Array(M);this.uEp=new Int16Array(M);
  this.uHalf=new Int16Array(M);this.uH1=new Int32Array(M);this.uH2=new Int32Array(M);
 }
 grow(){for(const k of ['uM','uCap','uCast','uEp','uHalf','uH1','uH2']){const a=this[k],b=new a.constructor(a.length*2);b.set(a);this[k]=b;}}
 static fromFEN(f){
  const p=new Pos(),parts=f.split(' '),rows=parts[0].split('/');
  for(let r=0;r<8;r++){let file=0;for(const ch of rows[r]){
   if(ch>='1'&&ch<='8'){file+=+ch;}
   else{const lo=ch.toLowerCase(),t='pnbrqk'.indexOf(lo)+1,sq=(7-r)*16+file;p.b[sq]=ch===lo?-t:t;if(t===6)p.ksq[ch===lo?1:0]=sq;file++;}
  }}
  p.side=parts[1]==='b'?-1:1;
  const c=parts[2]||'-';p.cast=(c.includes('K')?1:0)|(c.includes('Q')?2:0)|(c.includes('k')?4:0)|(c.includes('q')?8:0);
  p.ep=(parts[3]&&parts[3]!=='-')?nameSq(parts[3]):-1;
  p.half=+(parts[4]||0);p.full=+(parts[5]||1);
  if(p.ep>=0&&!p.epPawn(p.ep,p.side))p.ep=-1;
  p.computeHash();return p;
 }
 // Is there a pawn of side s next to the pawn that just made a double step past e (so it could take en passant)?
 epPawn(e,s){const a=e-s*16;return (!((a-1)&0x88)&&this.b[a-1]===s)||(!((a+1)&0x88)&&this.b[a+1]===s);}
 computeHash(){
  let h1=0,h2=0;
  for(let s=0;s<128;s++){if(s&0x88){s+=7;continue;}const p=this.b[s];if(p){h1^=Z1[p+6][s];h2^=Z2[p+6][s];}}
  if(this.side<0){h1^=ZS1;h2^=ZS2;}
  h1^=ZC1[this.cast];h2^=ZC2[this.cast];
  if(this.ep>=0){h1^=ZE1[this.ep];h2^=ZE2[this.ep];}
  this.h1=h1;this.h2=h2;
 }
 toFEN(){
  let s='';
  for(let r=7;r>=0;r--){let e=0;for(let f=0;f<8;f++){const p=this.b[r*16+f];
   if(!p){e++;continue;}
   if(e){s+=e;e=0;}
   const ch='pnbrqk'[Math.abs(p)-1];s+=p>0?ch.toUpperCase():ch;}
   if(e)s+=e;if(r>0)s+='/';}
  const c=(this.cast&1?'K':'')+(this.cast&2?'Q':'')+(this.cast&4?'k':'')+(this.cast&8?'q':'');
  // the square is shown only when the capture is legal (a pinned pawn cannot take), as in Lichess's FENs
  const ep=this.ep>=0&&this.legal().some(m=>(m>>17)&1)?sqName(this.ep):'-';
  return s+' '+(this.side>0?'w':'b')+' '+(c||'-')+' '+ep+' '+this.half+' '+this.full;
 }
 key(){return this.toFEN().split(' ').slice(0,4).join(' ');}
 attacked(sq,by){
  const b=this.b;let s;
  if(by>0){s=sq-15;if(!(s&0x88)&&b[s]===1)return true;s=sq-17;if(!(s&0x88)&&b[s]===1)return true;}
  else{s=sq+15;if(!(s&0x88)&&b[s]===-1)return true;s=sq+17;if(!(s&0x88)&&b[s]===-1)return true;}
  const kn=by*2,kg=by*6;
  for(let k=0;k<8;k++){s=sq+N_OFF[k];if(!(s&0x88)&&b[s]===kn)return true;s=sq+K_OFF[k];if(!(s&0x88)&&b[s]===kg)return true;}
  const bi=by*3,ro=by*4,qu=by*5;
  for(let k=0;k<4;k++){
   let d=B_DIR[k];s=sq+d;
   while(!(s&0x88)){const p=b[s];if(p){if(p===bi||p===qu)return true;break;}s+=d;}
   d=R_DIR[k];s=sq+d;
   while(!(s&0x88)){const p=b[s];if(p){if(p===ro||p===qu)return true;break;}s+=d;}
  }
  return false;
 }
 inCheck(){const us=this.side;return this.attacked(this.ksq[us>0?0:1],-us);}
 gen(qs){
  const b=this.b,side=this.side,mv=[],fwd=side*16;
  for(let s=0;s<128;s++){
   if(s&0x88){s+=7;continue;}
   const p=b[s];if(p===0||(p>0)!==(side>0))continue;
   const t=p*side;
   if(t===1){
    const r=s>>4,promoRow=side>0?6:1,startRow=side>0?1:6;
    let to=s+fwd;
    if(!b[to]){
     if(r===promoRow){mv.push(s|(to<<7)|(5<<14),s|(to<<7)|(4<<14),s|(to<<7)|(3<<14),s|(to<<7)|(2<<14));}
     else if(!qs){mv.push(s|(to<<7));if(r===startRow&&!b[to+fwd])mv.push(s|((to+fwd)<<7)|(4<<17));}
    }
    for(let k=0;k<2;k++){
     to=s+fwd+(k?-1:1);
     if(to&0x88)continue;
     const c=b[to];
     if(c!==0&&(c>0)!==(side>0)){
      if(r===promoRow)mv.push(s|(to<<7)|(5<<14),s|(to<<7)|(4<<14),s|(to<<7)|(3<<14),s|(to<<7)|(2<<14));
      else mv.push(s|(to<<7));
     }else if(to===this.ep)mv.push(s|(to<<7)|(1<<17));
    }
   }else if(t===2||t===6){
    const offs=t===2?N_OFF:K_OFF;
    for(let k=0;k<8;k++){
     const to=s+offs[k];if(to&0x88)continue;
     const c=b[to];
     if(c===0){if(!qs)mv.push(s|(to<<7));}
     else if((c>0)!==(side>0))mv.push(s|(to<<7));
    }
    if(t===6&&!qs){
     if(side>0&&s===4){
      if((this.cast&1)&&!b[5]&&!b[6]&&b[7]===4&&!this.attacked(4,-1)&&!this.attacked(5,-1)&&!this.attacked(6,-1))mv.push(4|(6<<7)|(2<<17));
      if((this.cast&2)&&!b[3]&&!b[2]&&!b[1]&&b[0]===4&&!this.attacked(4,-1)&&!this.attacked(3,-1)&&!this.attacked(2,-1))mv.push(4|(2<<7)|(2<<17));
     }else if(side<0&&s===116){
      if((this.cast&4)&&!b[117]&&!b[118]&&b[119]===-4&&!this.attacked(116,1)&&!this.attacked(117,1)&&!this.attacked(118,1))mv.push(116|(118<<7)|(2<<17));
      if((this.cast&8)&&!b[115]&&!b[114]&&!b[113]&&b[112]===-4&&!this.attacked(116,1)&&!this.attacked(115,1)&&!this.attacked(114,1))mv.push(116|(114<<7)|(2<<17));
     }
    }
   }else{
    const dirs=t===3?B_DIR:t===4?R_DIR:K_OFF;
    for(let k=0;k<dirs.length;k++){
     const d=dirs[k];let to=s+d;
     while(!(to&0x88)){
      const c=b[to];
      if(c===0){if(!qs)mv.push(s|(to<<7));}
      else{if((c>0)!==(side>0))mv.push(s|(to<<7));break;}
      to+=d;
     }
    }
   }
  }
  return mv;
 }
 make(m){
  const b=this.b,from=m&127,to=(m>>7)&127,promo=(m>>14)&7,fl=m>>17;
  if(this.n>=this.uM.length)this.grow();
  const pc=b[from],cap=b[to],side=this.side,n=this.n++;
  this.uM[n]=m;this.uCap[n]=cap;this.uCast[n]=this.cast;this.uEp[n]=this.ep;this.uHalf[n]=this.half;this.uH1[n]=this.h1;this.uH2[n]=this.h2;
  let h1=this.h1,h2=this.h2;
  if(this.ep>=0){h1^=ZE1[this.ep];h2^=ZE2[this.ep];}
  h1^=ZC1[this.cast];h2^=ZC2[this.cast];
  b[from]=0;h1^=Z1[pc+6][from];h2^=Z2[pc+6][from];
  if(cap){h1^=Z1[cap+6][to];h2^=Z2[cap+6][to];}
  const np=promo?side*promo:pc;
  b[to]=np;h1^=Z1[np+6][to];h2^=Z2[np+6][to];
  this.ep=-1;
  if(fl&1){
   const csq=to-side*16,cp=b[csq];b[csq]=0;h1^=Z1[cp+6][csq];h2^=Z2[cp+6][csq];this.uCap[n]=cp;
  }
  if(fl&4&&this.epPawn(from+side*16,-side))this.ep=from+side*16;
  if(fl&2){
   const rf=to>from?from+3:from-4,rt=to>from?from+1:from-1,r=side*4;
   b[rf]=0;b[rt]=r;
   h1^=Z1[r+6][rf]^Z1[r+6][rt];h2^=Z2[r+6][rf]^Z2[r+6][rt];
  }
  this.cast&=CASTMASK[from]&CASTMASK[to];
  if(pc===6||pc===-6)this.ksq[side>0?0:1]=to;
  this.half=(pc===1||pc===-1||this.uCap[n]!==0)?0:this.half+1;
  if(side<0)this.full++;
  this.side=-side;
  h1^=ZS1;h2^=ZS2;
  h1^=ZC1[this.cast];h2^=ZC2[this.cast];
  if(this.ep>=0){h1^=ZE1[this.ep];h2^=ZE2[this.ep];}
  this.h1=h1;this.h2=h2;
 }
 unmake(){
  const n=--this.n,m=this.uM[n],from=m&127,to=(m>>7)&127,promo=(m>>14)&7,fl=m>>17;
  const side=-this.side,b=this.b;
  const pc=promo?side:b[to];
  b[from]=pc;
  if(fl&1){b[to]=0;b[to-side*16]=-side;}else b[to]=this.uCap[n];
  if(fl&2){
   const rf=to>from?from+3:from-4,rt=to>from?from+1:from-1;
   b[rt]=0;b[rf]=side*4;
  }
  if(pc===6||pc===-6)this.ksq[side>0?0:1]=from;
  this.cast=this.uCast[n];this.ep=this.uEp[n];this.half=this.uHalf[n];this.h1=this.uH1[n];this.h2=this.uH2[n];
  if(side<0)this.full--;
  this.side=side;
 }
 makeNull(){
  if(this.n>=this.uM.length)this.grow();
  const n=this.n++;
  this.uM[n]=0;this.uCap[n]=0;this.uCast[n]=this.cast;this.uEp[n]=this.ep;this.uHalf[n]=this.half;this.uH1[n]=this.h1;this.uH2[n]=this.h2;
  if(this.ep>=0){this.h1^=ZE1[this.ep];this.h2^=ZE2[this.ep];}
  this.ep=-1;this.half++;this.side=-this.side;this.h1^=ZS1;this.h2^=ZS2;
 }
 unmakeNull(){
  const n=--this.n;
  this.cast=this.uCast[n];this.ep=this.uEp[n];this.half=this.uHalf[n];this.h1=this.uH1[n];this.h2=this.uH2[n];this.side=-this.side;
 }
 legal(){
  const out=[],ms=this.gen(false),us=this.side,ki=us>0?0:1;
  for(let i=0;i<ms.length;i++){
   this.make(ms[i]);
   if(!this.attacked(this.ksq[ki],-us))out.push(ms[i]);
   this.unmake();
  }
  return out;
 }
 isRep(){
  const n=this.n,lim=Math.max(0,n-this.half);
  for(let i=n-2;i>=lim;i-=2)if(this.uH1[i]===this.h1&&this.uH2[i]===this.h2)return true;
  return false;
 }
}

function moveUci(m){const pr=(m>>14)&7;return sqName(m&127)+sqName((m>>7)&127)+(pr?' pnbrqk'[pr]:'');}
function findMove(pos,u){
 const f=nameSq(u.slice(0,2)),t=nameSq(u.slice(2,4)),pr=u.length>4?' pnbrqk'.indexOf(u[4]):0;
 for(const m of pos.legal())if((m&127)===f&&((m>>7)&127)===t&&((m>>14)&7)===pr)return m;
 return 0;
}
function fromMoves(list,start=START){
 const pos=Pos.fromFEN(start);
 for(const u of list){const m=findMove(pos,u);if(!m)break;pos.make(m);}
 return pos;
}
function san(pos,m){
 const from=m&127,to=(m>>7)&127,promo=(m>>14)&7,fl=m>>17,pc=Math.abs(pos.b[from]);
 let s;
 if(fl&2)s=to>from?'O-O':'O-O-O';
 else{
  const cap=pos.b[to]||(fl&1);
  if(pc===1){s=cap?'abcdefgh'[from&7]+'x'+sqName(to):sqName(to);if(promo)s+='='+' PNBRQK'[promo];}
  else{
   s=' PNBRQK'[pc];
   const others=pos.legal().filter(o=>o!==m&&((o>>7)&127)===to&&Math.abs(pos.b[o&127])===pc);
   if(others.length){
    const sf=others.some(o=>(o&7)===(from&7)),sr=others.some(o=>((o&127)>>4)===(from>>4));
    if(!sf)s+='abcdefgh'[from&7];else if(!sr)s+=(from>>4)+1;else s+=sqName(from);
   }
   if(cap)s+='x';
   s+=sqName(to);
  }
 }
 pos.make(m);const chk=pos.inCheck(),has=pos.legal().length>0;pos.unmake();
 return s+(chk?(has?'+':'#'):'');
}
function insufficient(pos){
 const c={1:[0,0,0,0,0,0,0],'-1':[0,0,0,0,0,0,0]};let light=0,dark=0;
 for(let s=0;s<128;s++){if(s&0x88){s+=7;continue;}const p=pos.b[s];if(!p)continue;c[p>0?1:-1][Math.abs(p)]++;if(Math.abs(p)===3){if(((s>>4)+(s&7))%2)light++;else dark++;}}
 const knights=c[1][2]+c[-1][2],pawns=c[1][1]+c[-1][1];
 const cannot=sd=>{const me=c[sd],op=c[-sd];if(me[1]||me[4]||me[5])return false;
  if(me[2])return me[2]+me[3]===1&&!(op[1]||op[2]||op[3]||op[4]);   // one knight; the other side has only its king and queens
  if(me[3])return (!light||!dark)&&!pawns&&!knights;                 // bishops all on one colour
  return true;};
 return cannot(1)&&cannot(-1);
}
function status(pos){
 if(pos.legal().length===0)return pos.inCheck()?{over:true,type:'mate',winner:-pos.side}:{over:true,type:'stalemate'};
 if(insufficient(pos))return{over:true,type:'insufficient'};
 if(pos.half>=100)return{over:true,type:'fifty'};
 return{over:false};
}

// ---------- evaluation ----------
const PAWN=[0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,10,10,20,30,30,20,10,10,5,5,10,25,25,10,5,5,0,0,0,20,20,0,0,0,5,-5,-10,0,0,-10,-5,5,5,10,10,-20,-20,10,10,5,0,0,0,0,0,0,0,0];
const KNIGHT=[-50,-40,-30,-30,-30,-30,-40,-50,-40,-20,0,0,0,0,-20,-40,-30,0,10,15,15,10,0,-30,-30,5,15,20,20,15,5,-30,-30,0,15,20,20,15,0,-30,-30,5,10,15,15,10,5,-30,-40,-20,0,5,5,0,-20,-40,-50,-40,-30,-30,-30,-30,-40,-50];
const BISHOP=[-20,-10,-10,-10,-10,-10,-10,-20,-10,0,0,0,0,0,0,-10,-10,0,5,10,10,5,0,-10,-10,5,5,10,10,5,5,-10,-10,0,10,10,10,10,0,-10,-10,10,10,10,10,10,10,-10,-10,5,0,0,0,0,5,-10,-20,-10,-10,-10,-10,-10,-10,-20];
const ROOK=[0,0,0,0,0,0,0,0,5,10,10,10,10,10,10,5,-5,0,0,0,0,0,0,-5,-5,0,0,0,0,0,0,-5,-5,0,0,0,0,0,0,-5,-5,0,0,0,0,0,0,-5,-5,0,0,0,0,0,0,-5,0,0,0,5,5,0,0,0];
const QUEEN=[-20,-10,-10,-5,-5,-10,-10,-20,-10,0,0,0,0,0,0,-10,-10,0,5,5,5,5,0,-10,-5,0,5,5,5,5,0,-5,0,0,5,5,5,5,0,-5,-10,5,5,5,5,5,0,-10,-10,0,5,0,0,0,0,-10,-20,-10,-10,-5,-5,-10,-10,-20];
const KMG=[-30,-40,-40,-50,-50,-40,-40,-30,-30,-40,-40,-50,-50,-40,-40,-30,-30,-40,-40,-50,-50,-40,-40,-30,-30,-40,-40,-50,-50,-40,-40,-30,-20,-30,-30,-40,-40,-30,-30,-20,-10,-20,-20,-20,-20,-20,-20,-10,20,20,0,0,0,0,20,20,20,30,10,0,0,10,30,20];
const KEG=[-50,-40,-30,-20,-20,-30,-40,-50,-30,-20,-10,0,0,-10,-20,-30,-30,-10,20,30,30,20,-10,-30,-30,-10,30,40,40,30,-10,-30,-30,-10,30,40,40,30,-10,-30,-30,-10,20,30,30,20,-10,-30,-30,-30,0,0,0,0,-30,-30,-50,-30,-30,-30,-30,-30,-30,-50];
const PST=[null,PAWN,KNIGHT,BISHOP,ROOK,QUEEN];
const PASSED=[0,5,10,20,35,60,100,0];
const wMin=new Int8Array(8),bMax=new Int8Array(8),wCnt=new Int8Array(8),bCnt=new Int8Array(8);
function evaluate(pos){
 const b=pos.b;
 wMin.fill(8);bMax.fill(-1);wCnt.fill(0);bCnt.fill(0);
 let np=0;
 for(let s=0;s<128;s++){
  if(s&0x88){s+=7;continue;}
  const p=b[s];
  if(p===1){const f=s&7,r=s>>4;if(r<wMin[f])wMin[f]=r;wCnt[f]++;np++;}
  else if(p===-1){const f=s&7,r=s>>4;if(r>bMax[f])bMax[f]=r;bCnt[f]++;np++;}
 }
 let score=0,phase=0,wb=0,bb=0,wk=0,bk=0,minors=0,majors=0;
 for(let s=0;s<128;s++){
  if(s&0x88){s+=7;continue;}
  const p=b[s];if(!p)continue;
  const f=s&7,r=s>>4;
  if(p>0){
   if(p===6){wk=s;continue;}
   score+=VAL[p]+PST[p][(7-r)*8+f];
   if(p===1){
    if(wCnt[f]>1)score-=6;
    let passed=true;
    for(let ff=f-1;ff<=f+1;ff++){if(ff<0||ff>7)continue;if(bMax[ff]>r){passed=false;break;}}
    if(passed)score+=PASSED[r];
   }else if(p===2||p===3){phase++;minors++;if(p===3)wb++;}
   else if(p===4){phase+=2;majors++;if(wCnt[f]===0)score+=bCnt[f]===0?20:10;}
   else{phase+=4;majors++;}
  }else{
   const t=-p;
   if(t===6){bk=s;continue;}
   score-=VAL[t]+PST[t][r*8+f];
   if(t===1){
    if(bCnt[f]>1)score+=6;
    let passed=true;
    for(let ff=f-1;ff<=f+1;ff++){if(ff<0||ff>7)continue;if(wMin[ff]<r){passed=false;break;}}
    if(passed)score-=PASSED[7-r];
   }else if(t===2||t===3){phase++;minors++;if(t===3)bb++;}
   else if(t===4){phase+=2;majors++;if(bCnt[f]===0)score-=wCnt[f]===0?20:10;}
   else{phase+=4;majors++;}
  }
 }
 if(np===0&&majors===0&&minors<=1)return 0;
 const ph=Math.min(24,phase);
 const iw=(7-(wk>>4))*8+(wk&7),ib=(bk>>4)*8+(bk&7);
 score+=Math.trunc(((KMG[iw]-KMG[ib])*ph+(KEG[iw]-KEG[ib])*(24-ph))/24);
 if(wb>=2)score+=30;
 if(bb>=2)score-=30;
 return score*pos.side+10;
}

// ---------- search ----------
const INF=32000,MATE=31000,MATEB=MATE-1000,WIN=600;
const TTBITS=20,TTSIZE=1<<TTBITS,TTMASK=TTSIZE-1;
const ttK=new Int32Array(TTSIZE),ttS=new Int16Array(TTSIZE),ttD=new Int8Array(TTSIZE),ttF=new Uint8Array(TTSIZE),ttM=new Int32Array(TTSIZE);
let nodes=0,stop=false,tEnd=0,rootSide=1,contempt=0;
const killers=new Int32Array(256),hist=new Int32Array(32768);
function drawScore(pos){return pos.side===rootSide?-contempt:contempt;}
function hasPieces(pos){
 const b=pos.b,side=pos.side;
 for(let s=0;s<128;s++){if(s&0x88){s+=7;continue;}const p=b[s]*side;if(p>=2&&p<=5)return true;}
 return false;
}
function scoreMoves(pos,moves,ttm,ply){
 const sc=new Array(moves.length),b=pos.b,hoff=pos.side>0?0:16384;
 for(let i=0;i<moves.length;i++){
  const m=moves[i];let s=0;
  const from=m&127,to=(m>>7)&127,promo=(m>>14)&7;
  if(m===ttm)s=1000000;
  else{
   const cp=b[to],fl=m>>17;
   if(cp||(fl&1)){const v=fl&1?1:Math.abs(cp);s=100000+v*16-Math.abs(b[from]);}
   else if(promo)s=95000+promo;
   else if(m===killers[ply*2])s=90000;
   else if(m===killers[ply*2+1])s=89000;
   else s=Math.min(hist[hoff+from*128+to],80000);
   if(promo&&(cp||(fl&1)))s+=promo*100;
  }
  sc[i]=s;
 }
 return sc;
}
function pick(moves,sc,i){
 let bi=i;
 for(let j=i+1;j<moves.length;j++)if(sc[j]>sc[bi])bi=j;
 if(bi!==i){let t=moves[i];moves[i]=moves[bi];moves[bi]=t;t=sc[i];sc[i]=sc[bi];sc[bi]=t;}
}
function qsearch(pos,alpha,beta,ply){
 if((++nodes&2047)===0&&Date.now()>tEnd)stop=true;
 if(stop)return 0;
 if(ply>=100)return evaluate(pos);
 const us=pos.side,ki=us>0?0:1,inChk=pos.attacked(pos.ksq[ki],-us);
 let stand=-INF;
 if(!inChk){
  stand=evaluate(pos);
  if(stand>=beta)return stand;
  if(stand>alpha)alpha=stand;
 }
 const moves=pos.gen(!inChk),sc=scoreMoves(pos,moves,0,ply);
 let legal=0,best=stand;
 for(let i=0;i<moves.length;i++){
  pick(moves,sc,i);
  const m=moves[i];
  if(!inChk){
   const to=(m>>7)&127,cp=pos.b[to],fl=m>>17,promo=(m>>14)&7;
   const gain=(fl&1)?100:VAL[Math.abs(cp)];
   if(!promo&&stand+gain+200<alpha)continue;
  }
  pos.make(m);
  if(pos.attacked(pos.ksq[ki],-us)){pos.unmake();continue;}
  legal++;
  const s=-qsearch(pos,-beta,-alpha,ply+1);
  pos.unmake();
  if(stop)return 0;
  if(s>best){best=s;if(s>alpha){alpha=s;if(s>=beta)return s;}}
 }
 if(inChk&&legal===0)return -MATE+ply;
 return best;
}
function search(pos,depth,alpha,beta,ply,nullOk){
 if((++nodes&2047)===0&&Date.now()>tEnd)stop=true;
 if(stop)return 0;
 if(ply>0&&(pos.half>=100||pos.isRep()))return drawScore(pos);
 const us=pos.side,ki=us>0?0:1,inChk=pos.attacked(pos.ksq[ki],-us);
 if(inChk&&ply<60)depth++;
 if(depth<=0)return qsearch(pos,alpha,beta,ply);
 if(ply>=120)return evaluate(pos);
 const alpha0=alpha,idx=pos.h1&TTMASK;
 let ttm=0;
 if(ttF[idx]!==0&&ttK[idx]===pos.h2){
  ttm=ttM[idx];
  if(ply>0&&ttD[idx]>=depth){
   let s=ttS[idx];if(s>MATEB)s-=ply;else if(s<-MATEB)s+=ply;
   const f=ttF[idx];
   if(f===1)return s;
   if(f===2&&s>=beta)return s;
   if(f===3&&s<=alpha)return s;
  }
 }
 if(nullOk&&!inChk&&depth>=3&&ply>0&&beta<MATEB&&hasPieces(pos)){
  if(evaluate(pos)>=beta){
   pos.makeNull();
   const s=-search(pos,depth-3-(depth>=6?1:0),-beta,-beta+1,ply+1,false);
   pos.unmakeNull();
   if(stop)return 0;
   if(s>=beta)return s>MATEB?beta:s;
  }
 }
 const moves=pos.gen(false),sc=scoreMoves(pos,moves,ttm,ply);
 let best=-INF,bestM=0,legal=0;
 const hoff=us>0?0:16384;
 for(let i=0;i<moves.length;i++){
  pick(moves,sc,i);
  const m=moves[i];
  pos.make(m);
  if(pos.attacked(pos.ksq[ki],-us)){pos.unmake();continue;}
  legal++;
  const promo=(m>>14)&7,cap=pos.uCap[pos.n-1]!==0;
  let s;
  if(legal===1)s=-search(pos,depth-1,-beta,-alpha,ply+1,true);
  else{
   let red=0;
   if(depth>=3&&legal>3&&!inChk&&!cap&&!promo&&!pos.inCheck()){
    red=1+(legal>8?1:0)+(depth>6?1:0);
    if(red>depth-2)red=depth-2;
   }
   s=-search(pos,depth-1-red,-alpha-1,-alpha,ply+1,true);
   if(s>alpha&&red>0)s=-search(pos,depth-1,-alpha-1,-alpha,ply+1,true);
   if(s>alpha&&s<beta)s=-search(pos,depth-1,-beta,-alpha,ply+1,true);
  }
  pos.unmake();
  if(stop)return 0;
  if(s>best){
   best=s;bestM=m;
   if(s>alpha){
    alpha=s;
    if(alpha>=beta){
     if(!cap&&!promo){
      if(killers[ply*2]!==m){killers[ply*2+1]=killers[ply*2];killers[ply*2]=m;}
      hist[hoff+(m&127)*128+((m>>7)&127)]+=depth*depth;
     }
     break;
    }
   }
  }
 }
 if(legal===0)return inChk?-MATE+ply:drawScore(pos);
 let st=best;if(st>MATEB)st+=ply;else if(st<-MATEB)st-=ply;
 ttK[idx]=pos.h2;ttS[idx]=st;ttD[idx]=depth;ttM[idx]=bestM;
 ttF[idx]=best<=alpha0?3:best>=beta?2:1;
 return best;
}
// Scores every legal move for the side to move (cp, mover's view). Moves outside WIN of the best are capped.
function analyze(pos,ms,ct,maxDepth){
 contempt=ct||0;rootSide=pos.side;stop=false;nodes=0;tEnd=Date.now()+ms;killers.fill(0);hist.fill(0);
 const t0=Date.now(),moves=pos.legal();
 if(moves.length===0)return{moves:[],depth:0,nodes:0};
 let res=moves.map(m=>({m,s:0})),depthDone=0,lastDur=0;
 for(let d=1;d<=(maxDepth||40);d++){
  const iterStart=Date.now();
  const cur=res.slice().sort((a,b)=>b.s-a.s),out=[];
  let best=-INF,ok=true;
  for(let i=0;i<cur.length;i++){
   const m=cur[i].m;
   pos.make(m);
   let s;
   if(i===0)s=-search(pos,d-1,-INF,INF,1,true);
   else{
    s=-search(pos,d-1,-(best+1),-(best-WIN),1,true);
    if(!stop){
     if(s>best)s=-search(pos,d-1,-INF,-best,1,true);
     else if(s<=best-WIN)s=best-WIN;
    }
   }
   pos.unmake();
   if(stop){ok=false;break;}
   out.push({m,s});if(s>best)best=s;
  }
  if(!ok)break;
  res=out.sort((a,b)=>b.s-a.s);depthDone=d;
  lastDur=Date.now()-iterStart;
  if(Math.abs(best)>MATEB&&d>=3)break;
  if(moves.length===1&&d>=3)break;
  if(Date.now()+lastDur*2.2>tEnd)break;
 }
 return{depth:depthDone,nodes,moves:res.map(r=>({u:moveUci(r.m),s:r.s}))};
}

// ---------- sacrifice detection (for Brilliant) ----------
function attackersOf(pos,sq,color){
 const b=pos.b,vals=[];let s;
 if(color>0){s=sq-15;if(!(s&0x88)&&b[s]===1)vals.push(100);s=sq-17;if(!(s&0x88)&&b[s]===1)vals.push(100);}
 else{s=sq+15;if(!(s&0x88)&&b[s]===-1)vals.push(100);s=sq+17;if(!(s&0x88)&&b[s]===-1)vals.push(100);}
 for(let k=0;k<8;k++){
  s=sq+N_OFF[k];if(!(s&0x88)&&b[s]===color*2)vals.push(320);
  s=sq+K_OFF[k];if(!(s&0x88)&&b[s]===color*6)vals.push(20000);
 }
 for(let k=0;k<4;k++){
  let d=B_DIR[k];s=sq+d;
  while(!(s&0x88)){const p=b[s];if(p){if(p===color*3)vals.push(330);else if(p===color*5)vals.push(900);break;}s+=d;}
  d=R_DIR[k];s=sq+d;
  while(!(s&0x88)){const p=b[s];if(p){if(p===color*4)vals.push(500);else if(p===color*5)vals.push(900);break;}s+=d;}
 }
 return vals.sort((a,b)=>a-b);
}
function seeNet(V,opp,mine){
 if(!opp.length)return 0;
 if(opp[0]>=10000&&mine.length>0)return 0;
 const g=[V];let on=opp[0],i=1,j=0,turn=0;
 while(true){
  if(turn===0){if(j>=mine.length)break;if(mine[j]>=10000&&i<opp.length)break;g.push(on-g[g.length-1]);on=mine[j++];}
  else{if(i>=opp.length)break;if(opp[i]>=10000&&j<mine.length)break;g.push(on-g[g.length-1]);on=opp[i++];}
  turn^=1;
 }
 for(let k=g.length-1;k>0;k--)g[k-1]=-Math.max(-g[k-1],g[k]);
 return g[0];
}
// net material result (cp) of the move for the mover, assuming the opponent grabs the piece if profitable
function moveMaterialNet(pos,m){
 const from=m&127,to=(m>>7)&127,promo=(m>>14)&7,fl=m>>17,mover=pos.side;
 const pc=Math.abs(pos.b[from]);
 if(pc===6)return 0;
 const cv=(fl&1)?100:VAL[Math.abs(pos.b[to])];
 const V=promo?VAL[promo]:VAL[pc];
 pos.make(m);
 const opp=attackersOf(pos,to,-mover),mine=attackersOf(pos,to,mover);
 pos.unmake();
 const g0=seeNet(V,opp,mine);
 return cv-Math.max(0,g0)-(promo?(VAL[promo]-100):0)*0;
}
function isSacrifice(pos,m){return moveMaterialNet(pos,m)<=-200;}

// ---------- opening book (UCI lines) ----------
const BOOK_RAW=[
'e2e4 e7e5 g1f3 b8c6 f1b5 a7a6 b5a4 g8f6 e1g1 f8e7 f1e1 b7b5 a4b3 d7d6 c2c3 e8g8',
'e2e4 e7e5 g1f3 b8c6 f1c4 f8c5 c2c3 g8f6 d2d3 d7d6 e1g1 e8g8',
'e2e4 e7e5 g1f3 b8c6 f1c4 g8f6 d2d3 f8e7 e1g1 e8g8',
'e2e4 e7e5 g1f3 b8c6 d2d4 e5d4 f3d4 g8f6 b1c3 f8b4 d4c6 b7c6 f1d3 d7d5',
'e2e4 c7c5 g1f3 d7d6 d2d4 c5d4 f3d4 g8f6 b1c3 a7a6 c1e3 e7e5 d4b3 c8e6 f2f3 f8e7',
'e2e4 c7c5 g1f3 d7d6 d2d4 c5d4 f3d4 g8f6 b1c3 g7g6 c1e3 f8g7 f2f3 b8c6 d1d2 e8g8',
'e2e4 c7c5 g1f3 b8c6 d2d4 c5d4 f3d4 g8f6 b1c3 e7e5 d4b5 d7d6 c1g5 a7a6 b5a3 b7b5',
'e2e4 e7e6 d2d4 d7d5 b1c3 g8f6 c1g5 f8e7 e4e5 f6d7 g5e7 d8e7 f2f4 e8g8',
'e2e4 e7e6 d2d4 d7d5 e4e5 c7c5 c2c3 b8c6 g1f3 d8b6 a2a3 c5c4',
'e2e4 c7c6 d2d4 d7d5 b1c3 d5e4 c3e4 c8f5 e4g3 f5g6 h2h4 h7h6 g1f3 b8d7',
'e2e4 c7c6 d2d4 d7d5 e4e5 c8f5 g1f3 e7e6 f1e2 c6c5 e1g1 b8c6',
'd2d4 d7d5 c2c4 e7e6 b1c3 g8f6 c1g5 f8e7 e2e3 e8g8 g1f3 h7h6 g5h4 b7b6',
'd2d4 d7d5 c2c4 d5c4 g1f3 g8f6 e2e3 e7e6 f1c4 c7c5 e1g1 a7a6',
'd2d4 d7d5 c2c4 c7c6 g1f3 g8f6 b1c3 d5c4 a2a4 c8f5 e2e3 e7e6 f1c4 f8b4',
'd2d4 g8f6 c2c4 g7g6 b1c3 f8g7 e2e4 d7d6 g1f3 e8g8 f1e2 e7e5 e1g1 b8c6',
'd2d4 g8f6 c2c4 e7e6 b1c3 f8b4 e2e3 e8g8 f1d3 d7d5 g1f3 c7c5 e1g1 b8c6',
'd2d4 g8f6 c2c4 g7g6 b1c3 d7d5 c4d5 f6d5 e2e4 d5c3 b2c3 f8g7 f1c4 c7c5 g1e2 b8c6',
'c2c4 e7e5 b1c3 g8f6 g1f3 b8c6 g2g3 d7d5 c4d5 f6d5 f1g2 d5b6 e1g1 f8e7',
'c2c4 c7c5 g1f3 g8f6 b1c3 b8c6 g2g3 g7g6 f1g2 f8g7 e1g1 e8g8',
'g1f3 d7d5 g2g3 g8f6 f1g2 e7e6 e1g1 f8e7 d2d4 e8g8 c2c4 d5c4',
'd2d4 d7d5 g1f3 g8f6 c1f4 e7e6 e2e3 c7c5 c2c3 b8c6 b1d2 f8d6 f4g3 e8g8',
'e2e4 e7e5 g1f3 g8f6 f3e5 d7d6 e5f3 f6e4 d2d4 d6d5 f1d3 f8d6 e1g1 e8g8',
'e2e4 d7d6 d2d4 g8f6 b1c3 g7g6 g1f3 f8g7 f1e2 e8g8 e1g1 c7c6',
'e2e4 g8f6 e4e5 f6d5 d2d4 d7d6 g1f3 c8g4 f1e2 e7e6 e1g1 f8e7',
'd2d4 f7f5 g2g3 g8f6 f1g2 e7e6 g1f3 f8e7 e1g1 e8g8 c2c4 d7d6',
'e2e4 d7d5 e4d5 d8d5 b1c3 d5a5 d2d4 g8f6 g1f3 c7c6 f1c4 c8f5'
];
// Five established main opening families, plus recognized grandmaster gambits.
// Each line is replay-validated at load time; incompatible opponent choices
// return control to the engine, never to an illegal forced move.
const FEATURED_RAW=[
 {name:'Ruy Lopez',type:'top',moves:'e2e4 e7e5 g1f3 b8c6 f1b5 a7a6 b5a4 g8f6 e1g1 f8e7 f1e1 b7b5 a4b3 d7d6'},
 {name:'Ruy Lopez · Berlin',type:'top',moves:'e2e4 e7e5 g1f3 b8c6 f1b5 g8f6 e1g1 f6e4 d2d4 e4d6'},
 {name:'Italian Game',type:'top',moves:'e2e4 e7e5 g1f3 b8c6 f1c4 f8c5 c2c3 g8f6 d2d3 d7d6 e1g1'},
 {name:'Italian · Giuoco Piano',type:'top',moves:'e2e4 e7e5 g1f3 b8c6 f1c4 f8c5 c2c3 d7d6 d2d4 e5d4 c3d4'},
 {name:'Sicilian · Najdorf',type:'top',moves:'e2e4 c7c5 g1f3 d7d6 d2d4 c5d4 f3d4 g8f6 b1c3 a7a6 c1e3 e7e5'},
 {name:'Sicilian · Dragon',type:'top',moves:'e2e4 c7c5 g1f3 d7d6 d2d4 c5d4 f3d4 g8f6 b1c3 g7g6 c1e3 f8g7'},
 {name:'Queen’s Gambit · Declined',type:'top',moves:'d2d4 d7d5 c2c4 e7e6 b1c3 g8f6 c1g5 f8e7 e2e3 e8g8'},
 {name:'Queen’s Gambit · Accepted',type:'top',moves:'d2d4 d7d5 c2c4 d5c4 g1f3 g8f6 e2e3 e7e6 f1c4 c7c5'},
 {name:'King’s Indian Defense',type:'top',moves:'d2d4 g8f6 c2c4 g7g6 b1c3 f8g7 e2e4 d7d6 g1f3 e8g8'},
 {name:'King’s Indian · Classical',type:'top',moves:'d2d4 g8f6 c2c4 g7g6 b1c3 f8g7 e2e4 d7d6 g1f3 e8g8 f1e2 e7e5'},
 {name:'Evans Gambit',type:'gambit',moves:'e2e4 e7e5 g1f3 b8c6 f1c4 f8c5 b2b4 c5b4 c2c3 b4a5 d2d4'},
 {name:'King’s Gambit',type:'gambit',moves:'e2e4 e7e5 f2f4 e5f4 g1f3 g7g5 h2h4 g5g4 f3e5'},
 {name:'Scotch Gambit',type:'gambit',moves:'e2e4 e7e5 g1f3 b8c6 d2d4 e5d4 f1c4 f8c5 c2c3'},
 {name:'Vienna Gambit',type:'gambit',moves:'e2e4 e7e5 b1c3 g8f6 f2f4 d7d5 f4e5 f6e4 g1f3'},
 {name:'Smith–Morra Gambit',type:'gambit',moves:'e2e4 c7c5 d2d4 c5d4 c2c3 d4c3 b1c3 d7d6 g1f3'},
 {name:'Benko Gambit',type:'gambit',moves:'d2d4 g8f6 c2c4 c7c5 d4d5 b7b5 c4b5 a7a6 b5a6 c8a6'},
 {name:'Budapest Gambit',type:'gambit',moves:'d2d4 g8f6 c2c4 e7e5 d4e5 f6g4 g1f3 b8c6'},
 {name:'Danish Gambit',type:'gambit',moves:'e2e4 e7e5 d2d4 e5d4 c2c3 d4c3 f1c4 c3b2 c1b2'},
 {name:'Marshall Attack',type:'gambit',moves:'e2e4 e7e5 g1f3 b8c6 f1b5 a7a6 b5a4 g8f6 e1g1 f8e7 f1e1 b7b5 a4b3 e8g8 c2c3 d7d5 e4d5 f6d5'}
];
const FEATURED_BOOK=[];
for(const entry of FEATURED_RAW){
 const pos=Pos.fromFEN(START),line=entry.moves.split(' ');let valid=true;
 for(const u of line){const m=findMove(pos,u);if(!m){valid=false;break;}pos.make(m);}
 if(valid)FEATURED_BOOK.push({name:entry.name,type:entry.type,line});
 else if(typeof console!=='undefined')console.warn('Rejected invalid opening line:',entry.name);
}
function featuredCandidates(history){
 return FEATURED_BOOK.filter(x=>x.line.length>history.length&&history.every((u,i)=>x.line[i]===u));
}
// These sequences intentionally waste tempi to swap the king and queen.
// They are NOT sound gambits; follow only while each move is chess-legal.
const CARLSEN_SWAP={
 1:['f2f3','c2c3','e1f2','f2e3','e3d3','d3c2','d1e1','c2d1'],
 '-1':['f7f6','c7c6','e8f7','f7e6','e6d6','d6c7','d8e8','c7d8']
};
const BOOK=[];
(function(){
 for(const line of BOOK_RAW){
  const pos=Pos.fromFEN(START),ok=[];
  for(const u of line.split(' ')){const m=findMove(pos,u);if(!m)break;pos.make(m);ok.push(u);}
  if(ok.length)BOOK.push(ok);
 }
 for(const x of FEATURED_BOOK)BOOK.push(x.line);
})();
function isBook(h){
 if(h.length===0)return true;
 return BOOK.some(l=>l.length>=h.length&&h.every((u,i)=>l[i]===u));
}
function bookMove(h){
 if(h.length>=14)return null;
 const c=[];
 for(const l of BOOK)if(l.length>h.length&&h.every((u,i)=>l[i]===u))c.push(l[h.length]);
 return c.length?c[Math.floor(Math.random()*c.length)]:null;
}

function perft(pos,d){
 if(d===0)return 1;
 let n=0;
 for(const m of pos.legal()){pos.make(m);n+=perft(pos,d-1);pos.unmake();}
 return n;
}

return{START,Pos,moveUci,findMove,fromMoves,san,status,insufficient,analyze,evaluate,isSacrifice,moveMaterialNet,isBook,bookMove,BOOK,FEATURED_BOOK,featuredCandidates,CARLSEN_SWAP,perft,sqName,nameSq};
})();
if(typeof module!=='undefined')module.exports=Chess;


;
window.TSC_CBURNETT={"wK":"data:image/svg+xml;base64,PHN2ZyB4bWxucz0iaHR0cDovL3d3dy53My5vcmcvMjAwMC9zdmciIHN0eWxlPSJjb2xvci1zY2hlbWU6bGlnaHQgb25seSIgdmlld0JveD0iMCAwIDQ1IDQ1Ij48ZyBmaWxsPSJub25lIiBmaWxsLXJ1bGU9ImV2ZW5vZGQiIHN0cm9rZT0iIzAwMCIgc3Ryb2tlLWxpbmVjYXA9InJvdW5kIiBzdHJva2UtbGluZWpvaW49InJvdW5kIiBzdHJva2Utd2lkdGg9IjEuNSI+PHBhdGggc3Ryb2tlLWxpbmVqb2luPSJtaXRlciIgZD0iTTIyLjUgMTEuNjNWNk0yMCA4aDUiLz48cGF0aCBmaWxsPSIjZmZmIiBzdHJva2UtbGluZWNhcD0iYnV0dCIgc3Ryb2tlLWxpbmVqb2luPSJtaXRlciIgZD0iTTIyLjUgMjVzNC41LTcuNSAzLTEwLjVjMCAwLTEtMi41LTMtMi41cy0zIDIuNS0zIDIuNWMtMS41IDMgMyAxMC41IDMgMTAuNSIvPjxwYXRoIGZpbGw9IiNmZmYiIGQ9Ik0xMS41IDM3YzUuNSAzLjUgMTUuNSAzLjUgMjEgMHYtN3M5LTQuNSA2LTEwLjVjLTQtNi41LTEzLjUtMy41LTE2IDRWMjd2LTMuNWMtMy41LTcuNS0xMy0xMC41LTE2LTQtMyA2IDUgMTAgNSAxMHoiLz48cGF0aCBkPSJNMTEuNSAzMGM1LjUtMyAxNS41LTMgMjEgMG0tMjEgMy41YzUuNS0zIDE1LjUtMyAyMSAwbS0yMSAzLjVjNS41LTMgMTUuNS0zIDIxIDAiLz48L2c+PC9zdmc+","wQ":"data:image/svg+xml;base64,PHN2ZyB4bWxucz0iaHR0cDovL3d3dy53My5vcmcvMjAwMC9zdmciIHN0eWxlPSJjb2xvci1zY2hlbWU6bGlnaHQgb25seSIgd2lkdGg9IjQ1IiBoZWlnaHQ9IjQ1IiB2aWV3Qm94PSIwIDAgNDUgNDUiPjxnIGZpbGw9IiNmZmYiIGZpbGwtcnVsZT0iZXZlbm9kZCIgc3Ryb2tlPSIjMDAwIiBzdHJva2UtbGluZWNhcD0icm91bmQiIHN0cm9rZS1saW5lam9pbj0icm91bmQiIHN0cm9rZS13aWR0aD0iMS41Ij48cGF0aCBkPSJNOCAxMmEyIDIgMCAxIDEtNCAwIDIgMiAwIDEgMSA0IDBtMTYuNS00LjVhMiAyIDAgMSAxLTQgMCAyIDIgMCAxIDEgNCAwTTQxIDEyYTIgMiAwIDEgMS00IDAgMiAyIDAgMSAxIDQgME0xNiA4LjVhMiAyIDAgMSAxLTQgMCAyIDIgMCAxIDEgNCAwTTMzIDlhMiAyIDAgMSAxLTQgMCAyIDIgMCAxIDEgNCAwIi8+PHBhdGggc3Ryb2tlLWxpbmVjYXA9ImJ1dHQiIGQ9Ik05IDI2YzguNS0xLjUgMjEtMS41IDI3IDBsMi0xMi03IDExVjExbC01LjUgMTMuNS0zLTE1LTMgMTUtNS41LTE0VjI1TDcgMTR6Ii8+PHBhdGggc3Ryb2tlLWxpbmVjYXA9ImJ1dHQiIGQ9Ik05IDI2YzAgMiAxLjUgMiAyLjUgNCAxIDEuNSAxIDEgLjUgMy41LTEuNSAxLTEuNSAyLjUtMS41IDIuNS0xLjUgMS41LjUgMi41LjUgMi41IDYuNSAxIDE2LjUgMSAyMyAwIDAgMCAxLjUtMSAwLTIuNSAwIDAgLjUtMS41LTEtMi41LS41LTIuNS0uNS0yIC41LTMuNSAxLTIgMi41LTIgMi41LTQtOC41LTEuNS0xOC41LTEuNS0yNyAweiIvPjxwYXRoIGZpbGw9Im5vbmUiIGQ9Ik0xMS41IDMwYzMuNS0xIDE4LjUtMSAyMiAwTTEyIDMzLjVjNi0xIDE1LTEgMjEgMCIvPjwvZz48L3N2Zz4=","wR":"data:image/svg+xml;base64,PHN2ZyB4bWxucz0iaHR0cDovL3d3dy53My5vcmcvMjAwMC9zdmciIHN0eWxlPSJjb2xvci1zY2hlbWU6bGlnaHQgb25seSIgd2lkdGg9IjQ1IiBoZWlnaHQ9IjQ1IiB2aWV3Qm94PSIwIDAgNDUgNDUiPjxnIGZpbGw9IiNmZmYiIGZpbGwtcnVsZT0iZXZlbm9kZCIgc3Ryb2tlPSIjMDAwIiBzdHJva2UtbGluZWNhcD0icm91bmQiIHN0cm9rZS1saW5lam9pbj0icm91bmQiIHN0cm9rZS13aWR0aD0iMS41Ij48cGF0aCBzdHJva2UtbGluZWNhcD0iYnV0dCIgZD0iTTkgMzloMjd2LTNIOXptMy0zdi00aDIxdjR6bS0xLTIyVjloNHYyaDVWOWg1djJoNVY5aDR2NSIvPjxwYXRoIGQ9Im0zNCAxNC0zIDNIMTRsLTMtMyIvPjxwYXRoIHN0cm9rZS1saW5lY2FwPSJidXR0IiBzdHJva2UtbGluZWpvaW49Im1pdGVyIiBkPSJNMzEgMTd2MTIuNUgxNFYxNyIvPjxwYXRoIGQ9Im0zMSAyOS41IDEuNSAyLjVoLTIwbDEuNS0yLjUiLz48cGF0aCBmaWxsPSJub25lIiBzdHJva2UtbGluZWpvaW49Im1pdGVyIiBkPSJNMTEgMTRoMjMiLz48L2c+PC9zdmc+","wB":"data:image/svg+xml;base64,PHN2ZyB4bWxucz0iaHR0cDovL3d3dy53My5vcmcvMjAwMC9zdmciIHN0eWxlPSJjb2xvci1zY2hlbWU6bGlnaHQgb25seSIgd2lkdGg9IjQ1IiBoZWlnaHQ9IjQ1IiB2aWV3Qm94PSIwIDAgNDUgNDUiPjxnIGZpbGw9Im5vbmUiIGZpbGwtcnVsZT0iZXZlbm9kZCIgc3Ryb2tlPSIjMDAwIiBzdHJva2UtbGluZWNhcD0icm91bmQiIHN0cm9rZS1saW5lam9pbj0icm91bmQiIHN0cm9rZS13aWR0aD0iMS41Ij48ZyBmaWxsPSIjZmZmIiBzdHJva2UtbGluZWNhcD0iYnV0dCI+PHBhdGggZD0iTTkgMzZjMy4zOS0uOTcgMTAuMTEuNDMgMTMuNS0yIDMuMzkgMi40MyAxMC4xMSAxLjAzIDEzLjUgMiAwIDAgMS42NS41NCAzIDItLjY4Ljk3LTEuNjUuOTktMyAuNS0zLjM5LS45Ny0xMC4xMS40Ni0xMy41LTEtMy4zOSAxLjQ2LTEwLjExLjAzLTEzLjUgMS0xLjM1LjQ5LTIuMzIuNDctMy0uNSAxLjM1LTEuOTQgMy0yIDMtMnoiLz48cGF0aCBkPSJNMTUgMzJjMi41IDIuNSAxMi41IDIuNSAxNSAwIC41LTEuNSAwLTIgMC0yIDAtMi41LTIuNS00LTIuNS00IDUuNS0xLjUgNi0xMS41LTUtMTUuNS0xMSA0LTEwLjUgMTQtNSAxNS41IDAgMC0yLjUgMS41LTIuNSA0IDAgMC0uNS41IDAgMnoiLz48cGF0aCBkPSJNMjUgOGEyLjUgMi41IDAgMSAxLTUgMCAyLjUgMi41IDAgMSAxIDUgMHoiLz48L2c+PHBhdGggc3Ryb2tlLWxpbmVqb2luPSJtaXRlciIgZD0iTTE3LjUgMjZoMTBNMTUgMzBoMTVtLTcuNS0xNC41djVNMjAgMThoNSIvPjwvZz48L3N2Zz4=","wN":"data:image/svg+xml;base64,PHN2ZyB4bWxucz0iaHR0cDovL3d3dy53My5vcmcvMjAwMC9zdmciIHN0eWxlPSJjb2xvci1zY2hlbWU6bGlnaHQgb25seSIgd2lkdGg9IjQ1IiBoZWlnaHQ9IjQ1IiB2aWV3Qm94PSIwIDAgNDUgNDUiPjxnIGZpbGw9Im5vbmUiIGZpbGwtcnVsZT0iZXZlbm9kZCIgc3Ryb2tlPSIjMDAwIiBzdHJva2UtbGluZWNhcD0icm91bmQiIHN0cm9rZS1saW5lam9pbj0icm91bmQiIHN0cm9rZS13aWR0aD0iMS41Ij48cGF0aCBmaWxsPSIjZmZmIiBkPSJNMjIgMTBjMTAuNSAxIDE2LjUgOCAxNiAyOUgxNWMwLTkgMTAtNi41IDgtMjEiLz48cGF0aCBmaWxsPSIjZmZmIiBkPSJNMjQgMThjLjM4IDIuOTEtNS41NSA3LjM3LTggOS0zIDItMi44MiA0LjM0LTUgNC0xLjA0Mi0uOTQgMS40MS0zLjA0IDAtMy0xIDAgLjE5IDEuMjMtMSAyLTEgMC00LjAwMyAxLTQtNCAwLTIgNi0xMiA2LTEyczEuODktMS45IDItMy41Yy0uNzMtLjk5NC0uNS0yLS41LTMgMS0xIDMgMi41IDMgMi41aDJzLjc4LTEuOTkyIDIuNS0zYzEgMCAxIDMgMSAzIi8+PHBhdGggZmlsbD0iIzAwMCIgZD0iTTkuNSAyNS41YS41LjUgMCAxIDEtMSAwIC41LjUgMCAxIDEgMSAwbTUuNDMzLTkuNzVhLjUgMS41IDMwIDEgMS0uODY2LS41LjUgMS41IDMwIDEgMSAuODY2LjUiLz48L2c+PC9zdmc+","wP":"data:image/svg+xml;base64,PHN2ZyB4bWxucz0iaHR0cDovL3d3dy53My5vcmcvMjAwMC9zdmciIHN0eWxlPSJjb2xvci1zY2hlbWU6bGlnaHQgb25seSIgd2lkdGg9IjQ1IiBoZWlnaHQ9IjQ1IiB2aWV3Qm94PSIwIDAgNDUgNDUiPjxwYXRoIGZpbGw9IiNmZmYiIHN0cm9rZT0iIzAwMCIgc3Ryb2tlLWxpbmVjYXA9InJvdW5kIiBzdHJva2Utd2lkdGg9IjEuNSIgZD0iTTIyLjUgOWMtMi4yMSAwLTQgMS43OS00IDQgMCAuODkuMjkgMS43MS43OCAyLjM4QzE3LjMzIDE2LjUgMTYgMTguNTkgMTYgMjFjMCAyLjAzLjk0IDMuODQgMi40MSA1LjAzLTMgMS4wNi03LjQxIDUuNTUtNy40MSAxMy40N2gyM2MwLTcuOTItNC40MS0xMi40MS03LjQxLTEzLjQ3IDEuNDctMS4xOSAyLjQxLTMgMi40MS01LjAzIDAtMi40MS0xLjMzLTQuNS0zLjI4LTUuNjIuNDktLjY3Ljc4LTEuNDkuNzgtMi4zOCAwLTIuMjEtMS43OS00LTQtNHoiLz48L3N2Zz4=","bK":"data:image/svg+xml;base64,PHN2ZyB4bWxucz0iaHR0cDovL3d3dy53My5vcmcvMjAwMC9zdmciIHN0eWxlPSJjb2xvci1zY2hlbWU6bGlnaHQgb25seSIgdmlld0JveD0iMCAwIDQ1IDQ1Ij48ZyBmaWxsPSJub25lIiBmaWxsLXJ1bGU9ImV2ZW5vZGQiIHN0cm9rZT0iIzAwMCIgc3Ryb2tlLWxpbmVjYXA9InJvdW5kIiBzdHJva2UtbGluZWpvaW49InJvdW5kIiBzdHJva2Utd2lkdGg9IjEuNSI+PHBhdGggc3Ryb2tlLWxpbmVqb2luPSJtaXRlciIgZD0iTTIyLjUgMTEuNlY2Ii8+PHBhdGggZmlsbD0iIzAwMCIgc3Ryb2tlLWxpbmVjYXA9ImJ1dHQiIHN0cm9rZS1saW5lam9pbj0ibWl0ZXIiIGQ9Ik0yMi41IDI1czQuNS03LjUgMy0xMC41YzAgMC0xLTIuNS0zLTIuNXMtMyAyLjUtMyAyLjVjLTEuNSAzIDMgMTAuNSAzIDEwLjUiLz48cGF0aCBmaWxsPSIjMDAwIiBkPSJNMTEuNSAzN2EyMi4zIDIyLjMgMCAwIDAgMjEgMHYtN3M5LTQuNSA2LTEwLjVjLTQtNi41LTEzLjUtMy41LTE2IDRWMjd2LTMuNWMtMy41LTcuNS0xMy0xMC41LTE2LTQtMyA2IDUgMTAgNSAxMHoiLz48cGF0aCBzdHJva2UtbGluZWpvaW49Im1pdGVyIiBkPSJNMjAgOGg1Ii8+PHBhdGggc3Ryb2tlPSIjZWNlY2VjIiBkPSJNMzIgMjkuNXM4LjUtNCA2LTkuN0MzNC4xIDE0IDI1IDE4IDIyLjUgMjQuNnYyLjEtMi4xQzIwIDE4IDkuOSAxNCA3IDE5LjljLTIuNSA1LjYgNC44IDkgNC44IDkiLz48cGF0aCBzdHJva2U9IiNlY2VjZWMiIGQ9Ik0xMS41IDMwYzUuNS0zIDE1LjUtMyAyMSAwbS0yMSAzLjVjNS41LTMgMTUuNS0zIDIxIDBtLTIxIDMuNWM1LjUtMyAxNS41LTMgMjEgMCIvPjwvZz48L3N2Zz4=","bQ":"data:image/svg+xml;base64,PHN2ZyB4bWxucz0iaHR0cDovL3d3dy53My5vcmcvMjAwMC9zdmciIHN0eWxlPSJjb2xvci1zY2hlbWU6bGlnaHQgb25seSIgd2lkdGg9IjQ1IiBoZWlnaHQ9IjQ1IiB2aWV3Qm94PSIwIDAgNDUgNDUiPjxnIGZpbGwtcnVsZT0iZXZlbm9kZCIgc3Ryb2tlPSIjMDAwIiBzdHJva2UtbGluZWNhcD0icm91bmQiIHN0cm9rZS1saW5lam9pbj0icm91bmQiIHN0cm9rZS13aWR0aD0iMS41Ij48ZyBzdHJva2U9Im5vbmUiPjxjaXJjbGUgY3g9IjYiIGN5PSIxMiIgcj0iMi43NSIvPjxjaXJjbGUgY3g9IjE0IiBjeT0iOSIgcj0iMi43NSIvPjxjaXJjbGUgY3g9IjIyLjUiIGN5PSI4IiByPSIyLjc1Ii8+PGNpcmNsZSBjeD0iMzEiIGN5PSI5IiByPSIyLjc1Ii8+PGNpcmNsZSBjeD0iMzkiIGN5PSIxMiIgcj0iMi43NSIvPjwvZz48cGF0aCBzdHJva2UtbGluZWNhcD0iYnV0dCIgZD0iTTkgMjZjOC41LTEuNSAyMS0xLjUgMjcgMGwyLjUtMTIuNUwzMSAyNWwtLjMtMTQuMS01LjIgMTMuNi0zLTE0LjUtMyAxNC41LTUuMi0xMy42TDE0IDI1IDYuNSAxMy41eiIvPjxwYXRoIHN0cm9rZS1saW5lY2FwPSJidXR0IiBkPSJNOSAyNmMwIDIgMS41IDIgMi41IDQgMSAxLjUgMSAxIC41IDMuNS0xLjUgMS0xLjUgMi41LTEuNSAyLjUtMS41IDEuNS41IDIuNS41IDIuNSA2LjUgMSAxNi41IDEgMjMgMCAwIDAgMS41LTEgMC0yLjUgMCAwIC41LTEuNS0xLTIuNS0uNS0yLjUtLjUtMiAuNS0zLjUgMS0yIDIuNS0yIDIuNS00LTguNS0xLjUtMTguNS0xLjUtMjcgMHoiLz48cGF0aCBmaWxsPSJub25lIiBzdHJva2UtbGluZWNhcD0iYnV0dCIgZD0iTTExIDM4LjVhMzUgMzUgMSAwIDAgMjMgMCIvPjxwYXRoIGZpbGw9Im5vbmUiIHN0cm9rZT0iI2VjZWNlYyIgZD0iTTExIDI5YTM1IDM1IDEgMCAxIDIzIDBtLTIxLjUgMi41aDIwbS0yMSAzYTM1IDM1IDEgMCAwIDIyIDBtLTIzIDNhMzUgMzUgMSAwIDAgMjQgMCIvPjwvZz48L3N2Zz4=","bR":"data:image/svg+xml;base64,PHN2ZyB4bWxucz0iaHR0cDovL3d3dy53My5vcmcvMjAwMC9zdmciIHN0eWxlPSJjb2xvci1zY2hlbWU6bGlnaHQgb25seSIgd2lkdGg9IjQ1IiBoZWlnaHQ9IjQ1IiB2aWV3Qm94PSIwIDAgNDUgNDUiPjxnIGZpbGwtcnVsZT0iZXZlbm9kZCIgc3Ryb2tlPSIjMDAwIiBzdHJva2UtbGluZWNhcD0icm91bmQiIHN0cm9rZS1saW5lam9pbj0icm91bmQiIHN0cm9rZS13aWR0aD0iMS41Ij48cGF0aCBzdHJva2UtbGluZWNhcD0iYnV0dCIgZD0iTTkgMzloMjd2LTNIOXptMy41LTcgMS41LTIuNWgxN2wxLjUgMi41em0tLjUgNHYtNGgyMXY0eiIvPjxwYXRoIHN0cm9rZS1saW5lY2FwPSJidXR0IiBzdHJva2UtbGluZWpvaW49Im1pdGVyIiBkPSJNMTQgMjkuNXYtMTNoMTd2MTN6Ii8+PHBhdGggc3Ryb2tlLWxpbmVjYXA9ImJ1dHQiIGQ9Ik0xNCAxNi41IDExIDE0aDIzbC0zIDIuNXpNMTEgMTRWOWg0djJoNVY5aDV2Mmg1VjloNHY1eiIvPjxwYXRoIGZpbGw9Im5vbmUiIHN0cm9rZT0iI2VjZWNlYyIgc3Ryb2tlLWxpbmVqb2luPSJtaXRlciIgc3Ryb2tlLXdpZHRoPSIxIiBkPSJNMTIgMzUuNWgyMW0tMjAtNGgxOW0tMTgtMmgxN20tMTctMTNoMTdNMTEgMTRoMjMiLz48L2c+PC9zdmc+","bB":"data:image/svg+xml;base64,PHN2ZyB4bWxucz0iaHR0cDovL3d3dy53My5vcmcvMjAwMC9zdmciIHN0eWxlPSJjb2xvci1zY2hlbWU6bGlnaHQgb25seSIgd2lkdGg9IjQ1IiBoZWlnaHQ9IjQ1IiB2aWV3Qm94PSIwIDAgNDUgNDUiPjxnIGZpbGw9Im5vbmUiIGZpbGwtcnVsZT0iZXZlbm9kZCIgc3Ryb2tlPSIjMDAwIiBzdHJva2UtbGluZWNhcD0icm91bmQiIHN0cm9rZS1saW5lam9pbj0icm91bmQiIHN0cm9rZS13aWR0aD0iMS41Ij48ZyBmaWxsPSIjMDAwIiBzdHJva2UtbGluZWNhcD0iYnV0dCI+PHBhdGggZD0iTTkgMzZjMy40LTEgMTAuMS40IDEzLjUtMiAzLjQgMi40IDEwLjEgMSAxMy41IDIgMCAwIDEuNi41IDMgMi0uNyAxLTEuNiAxLTMgLjUtMy40LTEtMTAuMS41LTEzLjUtMS0zLjQgMS41LTEwLjEgMC0xMy41IDEtMS40LjUtMi4zLjUtMy0uNSAxLjQtMiAzLTIgMy0yeiIvPjxwYXRoIGQ9Ik0xNSAzMmMyLjUgMi41IDEyLjUgMi41IDE1IDAgLjUtMS41IDAtMiAwLTIgMC0yLjUtMi41LTQtMi41LTQgNS41LTEuNSA2LTExLjUtNS0xNS41LTExIDQtMTAuNSAxNC01IDE1LjUgMCAwLTIuNSAxLjUtMi41IDQgMCAwLS41LjUgMCAyeiIvPjxwYXRoIGQ9Ik0yNSA4YTIuNSAyLjUgMCAxIDEtNSAwIDIuNSAyLjUgMCAxIDEgNSAweiIvPjwvZz48cGF0aCBzdHJva2U9IiNlY2VjZWMiIHN0cm9rZS1saW5lam9pbj0ibWl0ZXIiIGQ9Ik0xNy41IDI2aDEwTTE1IDMwaDE1bS03LjUtMTQuNXY1TTIwIDE4aDUiLz48L2c+PC9zdmc+","bN":"data:image/svg+xml;base64,PHN2ZyB4bWxucz0iaHR0cDovL3d3dy53My5vcmcvMjAwMC9zdmciIHN0eWxlPSJjb2xvci1zY2hlbWU6bGlnaHQgb25seSIgd2lkdGg9IjQ1IiBoZWlnaHQ9IjQ1IiB2aWV3Qm94PSIwIDAgNDUgNDUiPjxnIGZpbGw9Im5vbmUiIGZpbGwtcnVsZT0iZXZlbm9kZCIgc3Ryb2tlPSIjMDAwIiBzdHJva2UtbGluZWNhcD0icm91bmQiIHN0cm9rZS1saW5lam9pbj0icm91bmQiIHN0cm9rZS13aWR0aD0iMS41Ij48cGF0aCBmaWxsPSIjMDAwIiBkPSJNMjIgMTBjMTAuNSAxIDE2LjUgOCAxNiAyOUgxNWMwLTkgMTAtNi41IDgtMjEiLz48cGF0aCBmaWxsPSIjMDAwIiBkPSJNMjQgMThjLjM4IDIuOTEtNS41NSA3LjM3LTggOS0zIDItMi44MiA0LjM0LTUgNC0xLjA0LS45NCAxLjQxLTMuMDQgMC0zLTEgMCAuMTkgMS4yMy0xIDItMSAwLTQgMS00LTQgMC0yIDYtMTIgNi0xMnMxLjg5LTEuOSAyLTMuNWMtLjczLTEtLjUtMi0uNS0zIDEtMSAzIDIuNSAzIDIuNWgycy43OC0yIDIuNS0zYzEgMCAxIDMgMSAzIi8+PHBhdGggZmlsbD0iI2VjZWNlYyIgc3Ryb2tlPSIjZWNlY2VjIiBkPSJNOS41IDI1LjVhLjUuNSAwIDEgMS0xIDAgLjUuNSAwIDEgMSAxIDBtNS40My05Ljc1YS41IDEuNSAzMCAxIDEtLjg2LS41LjUgMS41IDMwIDEgMSAuODYuNSIvPjxwYXRoIGZpbGw9IiNlY2VjZWMiIHN0cm9rZT0ibm9uZSIgZD0ibTI0LjU1IDEwLjQtLjQ1IDEuNDUuNS4xNWMzLjE1IDEgNS42NSAyLjQ5IDcuOSA2Ljc1UzM1Ljc1IDI5LjA2IDM1LjI1IDM5bC0uMDUuNWgyLjI1bC4wNS0uNWMuNS0xMC4wNi0uODgtMTYuODUtMy4yNS0yMS4zNHMtNS43OS02LjY0LTkuMTktNy4xNnoiLz48L2c+PC9zdmc+","bP":"data:image/svg+xml;base64,PHN2ZyB4bWxucz0iaHR0cDovL3d3dy53My5vcmcvMjAwMC9zdmciIHN0eWxlPSJjb2xvci1zY2hlbWU6bGlnaHQgb25seSIgd2lkdGg9IjQ1IiBoZWlnaHQ9IjQ1IiB2aWV3Qm94PSIwIDAgNDUgNDUiPjxwYXRoIHN0cm9rZT0iIzAwMCIgc3Ryb2tlLWxpbmVjYXA9InJvdW5kIiBzdHJva2Utd2lkdGg9IjEuNSIgZD0iTTIyLjUgOWE0IDQgMCAwIDAtMy4yMiA2LjM4IDYuNDggNi40OCAwIDAgMC0uODcgMTAuNjVjLTMgMS4wNi03LjQxIDUuNTUtNy40MSAxMy40N2gyM2MwLTcuOTItNC40MS0xMi40MS03LjQxLTEzLjQ3YTYuNDYgNi40NiAwIDAgMC0uODctMTAuNjVBNC4wMSA0LjAxIDAgMCAwIDIyLjUgOXoiLz48L3N2Zz4="};
;
/* Piece sets made by CasualHero (art/sets/*_sheet.webp, cut by art/sets/cut_sets.py). Used by skin.js on both sites. */
window.TSC_PIECESETS={"marble":{"bK":"data:image/webp;base64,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","bQ":"data:image/webp;base64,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","bB":"data:image/webp;base64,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","bN":"data:image/webp;base64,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","bR":"data:image/webp;base64,UklGRs4aAABXRUJQVlA4WAoAAAAQAAAAvwAAvwAAQUxQSFoGAAABl8UgkqQ49IB/0+SPgYjI4Z/sIEQqFCyhIiKRJEkyU1JKKS2Vmm0ddQVq27atbRtJdlynzNwkY2ZmZmbmlZk56MRQZmYMWM/z3H+xtiTvuJ9+2xbR/wkI/vf/v5JPWnjnIy8898pbX/y2ZPHi5atXL1+z8us3Z7RPbA9vj8J1NxVZjl08e+bz26NpAGCiIhLHIhJLLBILAAzkb0cK6earmCFDM1XtSNcx3bHJc+99+9kv1l5dkOojKLJWzEs1/4auevHBOffOLLhTfH79GBrXojTdsMwMr6aJ9kBxq+z74bHIj7bOb/ZeAxDHIqKChSnC0y0Atqa5FwITURHgxp7FHy4MPZj49WkA0NjQUOyHFONutMBwOM0mUzQ2xa2b7uY38xygaobmhnMpFhmyN5zLJSvehDUBDGYCvMRu/AHEhpSm9yd7HdqK65OTvQFDWtH6k+RWQpBasDzZj5DsgPjOZBsgqaA4HlIL96qlUxwuJNrUEsNzidovQrPYwy3YAU0HlVlJ8vuhLRB8meheCNILVgTcf4ZkIPg6yYSrsJb0hkl+tWw+I/cx4gwMZ6MEcyFooeHMuARtl5FljOfIvZMJYHMSPN0iG52S4EVYFoIOco9lY/g1wXfQViDG/ATbTDMwjEwj1wG1DBTHo2Y7YS0RPNWs7TgsA8X5dnKzFFmYjXY2O6RoaYz3mi0cs2z25chNvZEJBN80yZ9Xa4lgcbM3ESNDQXdAvnAKmoXheK5Rl6DVQ03CQWg2K9mF1WwAPNDoDVirLrY1mjhqloXie3bBRkgmZv1hg2+hLTI83OgbKLL5gN6ajADdsn379s1Lz8NaZcff+fC15+954iYsE8Pj9H6DZsRzPr2vszOYmto/wERVVDKLJ9B7IzuWw3l6D8OYGc6E9OaCuqES0J/ATbGRX7uS+5VfIaYmeJ9fdIPcU/yCUzBiMe53YIiZGWY4sAZKDFeKDvwA4aU4lHfgOcS8BOsDB+dAmH3pQftVGC97x4NgjcW0DA+58DDUaB2LXAj3QEkZXgt8nMNK7HjOieAzxJxwb+BluANKSPF84GfxCpSN6dhDgaeLYhgXE3wY+LrwCowLtobOBF1qRsTqx4qBu111GA3DHxMCh++7ASNhuNYeuLwOSuNU5FL4N4wErD7epWj1CIwFulzKDdbBUvGiS23nhcgXLk2D0TD86dI9VAZcepPKydCjFVQuFT3qpXJ9ikd7qcRzHcqfJQLFMw5NG2YS432HHoSByWcOvQKh8otD7yKmss2hn6ko9ub82QQhYjhdcCcqQ5mYTnSneBVGBIJOdyaZgstz7nRByHzkzl2IqSgWu/MolIphrTu/0NnrTjeMzHDem2NkgNEpzkTX6UinM1PqIGt42ZkOY6P4zJnnYGQEvzrzPZTOVmc2Q8goDuVdifZAyRiuTHCleIaP1me7MnUURgYx7nflLsTg85ErzxNS/OXKp5R2ubIWSgeyP3QkPAzjY8MFR3KjjKBzHBkPA+NnHOmiZPjEkXeglFY48gslRcmRjaRO5P0oUzLcmOxGdJSULHKjeAFGCIIn3ZgrnGJ84MbjiMFY8Ksbb9Pa6sY3pBQHIy/+gFCCDRecCLtpYZoT40YMnBWPOjEdSusLJ+6jZVjnxBvE+pz4iti5yId+GK1rE1wIjxOL57qQv0oLQJcHxeWiYK34KaI37nuQv/ZVgdsLZwGlZoYTM5m9AMRgH+NsJ622NSoK/oqxR0lFPRC4aLDHOS1DHU6qxR2MnoDCTcXZIp8JZ8X8gGIxnxUQOGp6czqbSaZwVbGEzffwVoYnkDkAc8bwMpfJw/7Y71zuMYM3qHF5EA5dLlB5G+JPfSaVvxH7gzuYhDsg3kDxFJP8Aag7MT5m0n4Z5tAPTCbXDe4KFjOZDfVoc0hkJswc6mXSAYNDfRETc0ixm8kCM3NHsDYgOnUEHm1i0mEmos1FVUVEb5WG+o8WFVERVdHsRUUFfzCZcrMOd0fqVMK1OLKjr6e/VBooDVbK1T3VSvOhcrlcqVSr1UqlWq2Wy0Ol0tDQ4GBpoFKtlsvlWq1aq9X27KntqdVq1VJ/qb9UGij19Zf6Sn3d3d09u3v6+/r7B0rlvmqtUi6Xh4YqlfLA7t/XD+MHJkFxRiGMEuZyuShtLmkU5VoYtTSXNIqCcNqMHJX/NAtWUDggThQAABBJAJ0BKsAAwAA+PR6MRCIhoZQrrMggA8Sxt3QP7dS0AAx//LV/I1c6+j4/m/NP5t7dffundTnc+c4/9H7nfhP6u/0z7CX65dOL+yei/9zf2x95n08+gf/QOqd9CXpnfKAvEzEXzC/D/3T++f9HjU9QeZX8z/Kv8PzD/YXxL+HX+v6hfrz/XelZ852c2v/7P0C/aT65/2fEM1LJTDJFoAfof1af8nyB/WnsFfsR1zvSg/a9hZPePGukDKkQ9n7Tko10gTTCeAVKOcazqsIO9sv/5XIX3ES0FO07BrW2GfNieeLm4yxVK2ufVZO2bMEE44gj30Z5VjzuCbhDh72T6MnxPfc+50XsjNZohcTWlCQbEh5bhW6i1PvLAFUmr6PPQbp3+Que6Eij6NurjpYyeafNBTFpQc/91pjjOChm87h90WpVvYVXZoMorlnaRdYPTKGFN7JH0zgkHjMofqF47V1TKBo4XBhw1Exkjxm1Q61EZXKuAB80rT/d5EoqxqPaP30P/Z3MB9DypNhB0bvCk2OdIuB2hbx4JjvxyDGKBWcA67+L2Oy3epjIZDpvz2kgr1tngOfNn/6gyh/qATuwqu0Mp2/mpAdX57CV/Z4IAxOw+nG6ZaQzmdoeLMP1+cg2BmeXyqliBMfEWNvu7oDTN6/YFUKJyt1IUOus9uuNIY87kZZhtVa8ssO1DhH3peb4pX0vWjZLvkn7+BloLJbwVqCT4RmTr3XqPJgWfOLy/EcVzrmPLopU4eWn6klK1a/wwYB79Ij4pdoeT6EZaCr71i/AAP7xxoABCLVvgqH784/+l18vL+ZO3gPw8zHQCtBVwl370Y8AMEgIQTZPuOFAaabna3DnEOYlK3S9x2ex2dG429XF/WE8U5y1jI8Ri0Br7xMD2A/7VGV9Mur+xqa7grSvjNllIh87N7aFTXYIw/+/+l0DWAzzcI76hsEGfDB2qZ69nuP96BDUPLSeDH+qPaBwr6WJFyql2r63te9AesF0aLBYaP4g7KfwQD0FHS/1VSUiwniOu2Kaxpz5xeaqWYhGMLl/KVeL+GAwR5y8XPTKJUa37JsHWD0bZavVoXcn4tMjgPCiIqBhLE0qvYrHJZVgwPyB14vYqzVz/pelG2y6Z41jluvLqf3l0FH7EQspVzijd4F3UTFNQwNc/z5BSstfKULTGAfGKbmFaWsBfdEC0fbeAZhk7O7H2YNEchaSwh/5hN6lzFWMHH50MN1QOGhK06x6GJ09O9fC7I1/7vF7foSKY2BHHU22Y8/Gp80tcgjVQy/y8BbUss/7C0vOL5QA8E+QAJja1xULGHhfoIBZwd6m/UPrfT7k1Jr/9wGrxZjjaJgzAAAMgZuUAABglAOCbAFihxwF0Po3rUdaP/eJh/MOezhnX5KtBmLcLPcTqul/BNw+z3npWKR5k12vcHyMVJVOSzjP2SXbaURsi6WT6aJdmSCxvM3PMUan1jUb2b5bx+JtvokcQR0d58xKGIF1mcbjdZeiI4HgloYO/oP3OdBeoGkLdL5SY35fxHQ+jtueYPHzpRE7EKbvKCpNDMsRx6Yc79HzJjkNIDvO9uvg4+POhfmmp8VR594MXdXeKpxqRQQ97b71qZ0rZa91R3bFUJyxY2FAD6ZWVPCAYmwUlLaQk6YfsqYSrJpeWfBF3DgcHZhcvXBi3A/VfAIu3DKwjcrsl+Lz/ieW+T9RhGEeQhqp0GNAAA5OrK3Smk9WNJVpmkgklRLNT3J4Z6iEhll9RBOAF+vVhU8zWzavyrdGcc95NlO5/z7XHWMddIJb5Jzbr2jmtXa1GfrMDtif6Q5yqocYY1rxsv99TpauWhbm+ofJtfyo/LLRiX2I0o/8Vkd4w/Zrks2BRuNoS3qRaCd4GznNokWrf2QGJf1/3jojM3qDw/s5wkF2rJhF5kHtzYwjdDUgaZG6Bn0YICZYvMQ8v7LeZIS2Q5eBhT0/N6uwTE/Nc86/xKgLt+iOhgNGQHpXdwBReW0BDU//2K0Hw4mw7XP4fb38kx6f9bFBB08blmxumr6Ewj7pqUhm8g4yvHLxhs/FfK/IhlbxVLGIYDO42aDmMjQuWe/Oa2gILolehrF/X/QX9IbbcUk4sw20g6PG4p7VUG4ZJPKRjYDgRDiPUtF8qrY1z1PYIA2TwrPLVy4tzO52cKdJ1qdKN62u72L9RoBpdPXl4FVMFtzbMJ3a5PVjcnAs6gnLNIUSHq6L4km0BDpoJWkMC+432BtFUUbTIo4b6JRIJCJ59Ij0NFJDClJl42O3aE45VISd1C4ASfYdeA+BZPoR6P7DFOl5F1KAgIEIg+PEONmwSJRIs1qFOJkbdyrU6Oi4mE7w0hRBLsM8BIcpnjKTknAALTFvovdxAlpLV1TyyLDYVTAjWI6BIEFSLOQ65wTP7B8zcT48TEsgb64ISCOQYezjQJ8pS/xkfK3Fp7tY6ZnXH5gaYzGRbJ+cXAWAki/3JnU44Hp+U1/Vz/blgtHpxCgOcOBZE1Z2hbXvg5C9zuqqkog4jK8yR2eY7pLkLayEr+M6vLAe9eapSBXx/DfYdgvmGz2eqEw4S31GDuogcVWXNTqq9nc0A0VI68fH+toyVo2k+zrn0lVBPtypJu5algMTDYSJ9ilOVhzpnbWN0TDQpJIjR3dggksoUZu9kQRm+BpGNl8udW+NdxspfkFzSXxk1v+jwHywPjmPmNn41i+wM1cBwrNu9Pw5E/8bX3wNiT6qVcCHhuW4XIFL86GzGdUfvh/qb79q5fAw0yZYBCIIb1w8lByyGiYcpz4eT6fgmuju7yM9ZNKczsY/BySQoFeISoLc3tJD6VQY+3JkzYMN/Jf1N727bv/9lc765Oy19rx4u42NzF/5X6ySOqB0n5VWY94PqBblsVbAKB8Hr0/e7A5+su9hydY2hNA8uTh1vpdq+jdSQveIgtIYvpPZ6Z5cM74RKQBfbX6TpsCSt/ggB+riPt/dRqIVIU3CvEx0BT5Cs+4yZ+E7L+C+ZFBpWMxURdNgx5J8MCGAnZ4qAzxdFmJBBqgOWwuc4HxAsF+wx+M+XQro7geR8AeIPRZYphNYTEnyHYBLvO1ImxX0DpKw3Is4h3XgdH5Q3oiBbXATGNnMj9BYwwLMqc9Un9heEvJjcqnaq1sLUTB4mPkVBsvdpHITzmCqo9hDRBmKg2J9rfQx4ZOP6+9p56cYvDdAjQvaGReIoEm9StiXYxwwiwfbAyetgYEOOCeO4qRxC0LGy9LAcjLEZd/rYMDj8uVsvOC2dSy35iKc1gpuP9pBup6INqg2c4CrLMKN2LYI/9cbq+/F8ILVHAuAAbLBTOoOReUYux8FeMbNnx1gQb7KSvju7hdfMAXPbcwB70czrMqKdoNANNTV7B9bKmC1315v30Z1LsSoTXPQnF6kvUfclqmNe+dovlCG0R4vW6ttMGPmtFs//PQYXaeU6E2IlhW78OgCl1V69tdvLckUQ/XT1qE6hO6lTr/Pv01+UWq9O/iYBEP5GDOOseANG3kXi+uFcbfUzBMUMzlTx/d7OSn+7GnaPLhcTFDa432GWzWjEgcabL2jug95lVzdOyDK4jw+EPV8IDjP5w4y8ji3ui35swSy13oQRRhztcY4Izbm7VaCGpGiJG5O+DbZWh66bY1e7/wMJhw2xV0PSMDp7YSKRvYu001xXK2wW449Rp7VyZqjCNnsSblTV54Cz+32MbWbbojVLEb/n2y7+5SOp47xcHgQos4a+BoF0bbSqHd0yHtWwzIjNOK0rzT0zFfUR/JrwfuBla3YdNQWa4WOqGsXvWy+rfua6JB5+RN+3fb2fNvwCNTE10iIxChiebZPUNbeW7lwUzQ9uI/24E8N2HTma/eHGW5kp+tjZ1ISGHN8bkqDHFu/isw5MD2xk8tm7fGswXxUyZh84dCvGkj66fS4Vc4gTiIYE+viLjj9AlEuxi1/Dma3FSMjqqCpiLpKIK46w1eBoqaG+f9mSa9gRyNSSAUx7iMrsna9F43zslZ82I2Juxi2ldm4yQC64XVFhQ5yc6jgXUur93MU1uW/+s3Yf0fC4dZQpAcGcPVs6aDdKZKSZrW9cVfDQ1JI5+73O30Na+FAZSQ86grxuU/2Y5pxcqMwVDi7zksWHH7LcHuGw0jC/mnuW7X/caWOGXn9Hv2PjOdI2HnYtnibzZZ6Z4WgPgRpKkKoiT5wPbTAKNPqwtGpvaP+fOOCx2NvM8X/95MkMPc1hKEhnNmXUQH2+fUxhsWG7aCObSwFhT5gHsDnsW1gxPYPp0O43o9Ov5Bl5k0mqRo4X7stNcc/eTnX6g4i70i0aro5kvQV/o5nuHHUIFkLHJC/ewljaMXKGHfnf0WX2VUgX+vhFx5rI+myPNOUP9el/9ChV0fhIMEWLpx60W9EKyu2Y0OL+eRRWDgLV4I5tNdQO/e//s+GwT4GlMrYhvyCTU8U/GuZKJoFNR1UAEvodPWFfa/20jQ9MjcKrpPGgiDd/QPAApHOou7kSNctrzFBuoX9lGvMqOS05vraxhfQx8R4pHc54YxuK0j2VWcK82pgs01s9wYZfe9RqSiF/2i+4Pj2ozybmRBusKcyHEnqtPDpCRkJ30vl+ggGVL8sw9mJgx3yj/0Nlb+ebw3/z+CvQXirm+kyH8Hz4/YItmPJWAUuaMHf5dt1fxIzrU+dK6QiZ/JmEAOEIk3MOccCz7ZTyHA4W68R0MG/xhm1p4BzV7TfbD4Va52WzbjN8gJSe5tW+lqECPDV6U83krEm8kmCZiUytW0mLSOiu8A+pLxTNdS0M+tDu9Wonmg98wZZ/Uys5cBnfgkBnOVfarVTVdaFyVlkfrBqYyNY5iI6sICyHuGkpzTjnE7VfQK8gJE8gxu1/CKSxqstklIGElW8B73SGlulUTcLdA6f1+AZofWzPcny4MeWbF9JwNC9Z+xxNMJD3y2WmLa4GHoLUVzpUHf1k5g4dy3QU2I41jmmMYBcIKoMQyKM1//b7BMzR6lzyZi2c3DaAYM8RTJ7dcFhIgFz1EdrbemBiC7PMOMP0UJXMOL9W9puTP5Ivc0lw/hYbNAKrMsoQ6mwu8Ti2gvZO1UlMOLIYP/hcFdYGLayKHC9sKWbjYSzGoefJvyyBnB5/DqmD/k/fKbP51FB1lJKA6FgHFnNqgaIyJn5U5IhFouV/uNyzSF087dIInTywXjNeBdR4+V1RSm+kTV48Z6h/tybrseOVje+kq1TcePf+ftvyfnz+XsUcXMEpAB+hATW6NA0JVEXdDU/qcL0qk6l+HwEBeMQeGekzV62jHepSlkzxwK5deudg6aic9fF3J56ljaff6IOLKNuGNuLymT/7M/MctCisrqoevv5keOut66sBxLjcKvs/WUzLpTO//KZIRDGpX5oY3zrVE2GPV9wIOtLw9w+Ts+ToqwDSwOouXeTUAuTp6C5cRKU3JG2rwUf6Z4X/Qd9iouM3s2nkiyFWzdPF1BrYF/+5ferK/gerLLZyvajybtpGvfu3wHh6AYkg5PjJl56i1E6GU0wP7qqNfEwzLQII/mQlh65ss8XWGEzr3lbbqICnCw4N16MGwSTxQgNBop7yU4sPhN145QVMe7VqXlbZZtqW/mtMSuwGrn9tvaiq9d4GmZcNJQfcRc9Rf0nGAhroyX0ET4ttXVhDJPQbQuVP/Ipy3edXINtiohEgOHUgnky7hEFcqqFZJWe2IdMnqv/n09RuhWew4DN68qXwMiUcbkRIpveUOxuptTh9YvoBajUrTw+tlqPs8nTKKQG1X7Jlef6oREbFRZ2pw0AlM5bjuT9oV0MZqLfJTPUK6XqDaizq6jM0aIi0DgdsKoFrKrbS9KJSvwKITCTjno7Swa/7+3MWXuPYG2VPQXrDQRlcHg5UzKZKTGAuRDHinoCutP/yLRu/C1JOX6v8f6gguG+KTO9FWcsieyjdk9C2U0NWVoXcNzrnl3tAIa0sORXpqPJTP8/Y2k3JhwHGD/Sakwgl1NOTOBKrPCJI0Fa068fBEb1WZPuyTLqZi23/V+oiYYqm3HUZl47mlGYuigKrbq8D7BauTm0V7pFUnhzpVBoWFdC5Q99NhVQGkJUTBCr6/HkGUSb02HbO4Y+oA/mtjFamyxkEi+97UkcO4LBMQtCC2h4FMxz1p1yxxejRC6GQOUxqNfXNkUoLQIvuctPD8Ov9WdxQlETKJW0p8pttnfpIoD1RGI3QN4u5U2mbhwioozF2z00FwcrjpSew8eUnQCb5Pv9sjvpAitkf7T8l9pn/TvZqruMHuek5p6QnohIM7qbbHBIzk3sx/RbOidehRbSRGNsw6D5iuoBBWIsFUtOIJhdj/x1E8iTRLZ9uMiN+03UVT6DhGtz5dClI+z7mUM2chrYQmG2HHi8U0+18fPkQTKkuRupNqmvk4yVb1ou/+jVhPy/NN6bBrEDJRAJwVvvNvD7rL+09LBdbRhRk41yyEVg156Qs/3CNRozMgo+gUaNF8tQx78g9y7TbV/KBNqXl9F8CdlhdgWtqqeXaEqOLnYA4esc5wG7I+mZdbXE+QIVsSdWor2PkXJstQdN0u4QUr7uMCOuTFoAl5QsVEzqE5y66Ytn4k0sAINK1Z/BH4KjpVG3RAwdK3iI2HVnd8U3N19NaXSo15KUHJ08TvRNcNsPuHyTLiO1oZnp3vp193W4WQLRlZTNnSvWDJniR/qO7POyQPmn/PyAIhesa8mo5cctMaxMxqIMdDLyZZ0HBgZhYkmA56I60AqILQ/XpwViOQSKVpMAKgPvi6+M5lsq+ud2sYD7i33a3Xf7d7oicQ3dOBwHtQ7pN3pHS68NxagbTXV/wnz8+ALZWdB2f9GTbwW0aEsZ5iKQ6vQZv7AYslexAPzyHiSn8XgJ+gPM1ZDdDCfWP9kw6XAvBKWKRHUdW7i30/lCD6xC47T+ECQ0TA6QktlJzEJ0HAWDgeuAAAAA","bP":"data:image/webp;base64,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","wK":"data:image/webp;base64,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","wQ":"data:image/webp;base64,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","wB":"data:image/webp;base64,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","wN":"data:image/webp;base64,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","wR":"data:image/webp;base64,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","wP":"data:image/webp;base64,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"},"ruby":{"bK":"data:image/webp;base64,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","bQ":"data:image/webp;base64,UklGRkIdAABXRUJQVlA4WAoAAAAQAAAAvwAAvwAAQUxQSJUJAAAB8MZsu2un2baNOd2x6bikd2p676GT3ntDhJ6eADKop4CwTHpI770XBOm9dwulglKQZSGQZVmWtTQ0dOrQ8cP2HOdaawx+XldETID5v///l/QkTQolSXZEkgNmNz91z7xph/TLV/Wxs5bce++SK/ZJdyyG3NDCPrc+UZ+PvZ5pZe9d355VtuMwaAVJWCfO5YRkY7lWxSKSrneSm05NdhDGdhAC9gkRfjZAp/Z3CsDeASGfr94huIl09LTcVK8x3NIyOyx/rd0BmE4HegtbB/gd5ODobbm1X/SOpaWm8P0Snz1AUFH4ehq5ym2ACrt5jkdZC4SqljMidxWFukB7ZbbpdNSFaxkQtaqfBEoEL8tU1inUBs+J2sF0VJP1aZbjCS2w654kZlMBPbY1ZLlTj0D34Iilz24jtOh4ZJb3KWqkTIhY6VttebC8LEPFn4QeeFHEKn4imIcbMgzelg92Xxmxqo78XJNhSEd+rotY5S+5vJybYdj2fIBXRKzkiX+JPEzOUPlnHsDO0yKWPt6eB5HRGcz7FDWSUyJmphFq4JZ+WaYCerK5Omajt3RTDc+YrPUUNcjzSfhKytJEq/JdipZwbKb0O6fmONVol5SXlCYhqJnc/MzaxcuvOrBMxZy7jdABNpVmMqfQKkE66nQGjV/86kernn9ock2xNTSvf5O9tn93brlGxUdOyfJCk72iRURHuNgoJiPf72TvXb9OLSmm0tmWpBNAhOTfRyuYkygqDn+Xe5hDCB1uqVTov5akOAEgAN8dWjxVbzJHgL2CQt5W6mdW0ymAGG68Z1MUIBxl/PdtY45g38LO4cVS+RGF2SF8q8yv/E06+IBdo4ziCYSXCE8x/ruRjtkdO0YVR8V6Ono7Ppt4mcr3SYdMQMeuRvUcSjYRdo81/jWbndBX2L5XMSQPUqjoeIGfSa/czOxg92CdIz3A9uYa4588S6E/uLlfEZxEoSbQXeNnTPUF24kMdLxC51EiC/jgTkbzJDpqCh9PCq70W0CFjtM1jLmRku2lRKN/RyYwN8holv4KqFDsmII7cqsoCX4oVVmZjXBDNU6hMNO3u6kcRdHi/UmhXUlQGaxT+YzIJDxbIXmULtu7x6gsgqUubOegAqtevoVQEk7WqO7yANcrDMoBWei4TKPsF4oWOg8usNpfu0Bl8FaNowh6Sr3fGXTMDL5SqjBIhFrcdFGB7d7FPDyjcROdh/Ayv08ID/xdrbAn8/D36gI7sC0frygkzyo8lfjsTG/bubPCcDq9LY8X2PCt+XhBofJvwgPorvW5js5HeLrCnsjDv08V2LD2fNyp0EDxoeVkj+RNP9jbFIZR9P5eXGBVnwu1HU9VGE9LX+FHSbahnYAH2L4+8Sv7G6K2bVqBlS7IR4PCSooXwbps59LSv2uIn5lDp0Ty2AIzU9qh5PhS4lfyNxWF12VKviYU3BEKw7oFSra1ttAatgEqAHc3/rXU+SzNMoygN9h5pYKZR2WRR9NCM03UEU4yiscCCoDsnmU6xI/CRzRKNlB0eKQp+Jp2UTpc4yaKAi0vz5B8QiiAn5crmHkqQO6upPDM+JyFAuD2VHhVR/h12teuDirYVKtwEECVrQNMMV5CBz8KN9d41WwhNCjcua9ptNS0drjf4G3UEMfRpjhvIMWPwi9LfXZ2UMK1fZR8R1FxHOtV+R2F/kKebor19BwpzoeOdyUeJ9BRFfw96W13ClSEC33SdRR6woFsPdYU74B7u0nxoXC+xzItgsN7Ww6h8gcl2ZJVFPoK2TG/2hR1zanrCB86XpAp/ZaiZLmgl9J/CSXZXpltGS09Qa49vtwUfTqFgAcdT8xSlQOVhRvLexwKUH1Upul09ITkdjFBTF6l+EA4OsPuVKPlmB630anJ1CwTmaMXZ5lAju3yIrB9SF9TKGqCVcaYqr8pSqC7K8MICn1h2+pDUfsn4UPhD5V9LGQ+W1NjRtNRG9xc3sfu3YAX3ROloUjehR+FL5X09rrkAdzHmOa85HbtbUgbhd7OXW6CeQUV6Nic9KhuJfSEc0wVmEfkjuylqoVCb6BteDgG5jRoeXmP/SQ/H5ixlDw4Tu9RsoFCjfdLw5E8DlGgcIwx5nQ65jM39fc8PZMakzTRUhNzTEBPoNUAttYasyxP+Ra0lhkznY6a4C4hGdBBKFD4a3m6USQ/OeSFjuebSXRQkY/SkJj76TQofPd5Cov8fgdQU3ixCepRFBWCBIvcURmSawhLeTuVxbHoHXSEG9KwmJUQnXCD55rA7sPI0A4MTWkLJSbgOhPcG+liIjwhPMMJxEPYXh2etIURcVybhMesgMRkkgnwnowH6IaFqGQjJR6fmCDPpY2F8PwwjYBEArA1YUpbKHFwXGsCfS2icVio6ogogG2VoUo2EjEQLDHBvoAuBuBe4aoVxIBb03Cl6ynhs5xqAn55DBzrQlbdRYRO+EIaMnMvInC2CfpousCBnQPCVrYRCN0LJvAX0YVNeFzo6juBkIGtVaFLXmDQLFeY4I8NGoQHh68ix5BxU1n4zCq6cAlXmggeQhsucJ8YVLcSoQJ/TWNgHqILleP5JorHEaGS7vo4VDgGWvhqGgfzOCVMwFkmkofQhYmdA2PRr40I06smmk20IXI8PR5HQgIE5AbHo7yVCI9wfRoPsyFElleaiJ5DCQ4o+8Skv0OAWtKYpOso4WkyUZ1FFxrhwXE5nDY06K6Ky9B2ICzCdWlcSjZSwuL4eBKTZNjcToYW3bfukcai8uA7f2V4Qbl1ydHlUTju0a42SnhI4WdfPj88AmczB4JBFjrHyaFLr+sSEgy0kMILw5bcRWHYYTkmaBfRMfSQLdUBq+u2CB4dmwL2LIURFO4RrAaCUcDzwboREgXA1gYq/ZxxoOXZgdrDAXFwbArUQbSMo3BzaZimMhcJghVhWkMXC2FDmO6KyQFBSt+lxOPYIJX9ScRjSpBKf6DE45wgpevjAV4epORBulhIqF6gxOOyIJVuJOJxSZDKNsfkojBti8nFQSr9gc45Z3t1vVtN17u11jpnezprrXXWOuestdb1tNa6Xm3fQoGIc85Zx0lBStc5ht0xo5wUpGQeW9Y0Na9euWLFbaseemjt2jvXrF6+fPnyRT0XLpg/f8GCeQuXrbzr3jVNa+5c0Th/XuOyZY033djYOL9xcWPjosbFK5tXLblt9aqmpuZ7mlasWNXUvGbFosWLG2+aO3fO7DmzPuBH33629srxy+687gfuHSST7lxp+k6SJDHaiSnSssFl5eWJ6Vk52PwvvQBWUDgghhMAAPBIAJ0BKsAAwAA+PRyMRCIhoRPMfTwgA8Szt3GnHTCUhh0+QKAn5MQZuIGwMdrnej44vhONv3s+kfND+Wfij995fd7vyL1Avyf+vecm9a6X/QegF7tfYPA51OPDHsAfq96T977+K/7HsBfqP1a/8PyE/WvsG/r913fSl/Ycv+345pqOOu6dDEH+3KogmXM7XevArD7XXfp89mgRmmOkOQL6pVqnCkS3Hl3liiSVYGaPgjBvl5g9BiDnei1ry0glYirOylSqOcmqWoZ2ARDtxtD30ofv6KclJOgkfwMudCWYeZrCxtm1G0Fll7e8pZSjtycIJ9rXowwXJN4GY0dZopAOfKP2aIVQsGmFAI4duiNlZLkLd4hvep8jd+ySkfRvww2Li37dcjwm07M4OCRwv5t90VbkqDI2qqLsy18mhc8fV681rS056j5xoLCkVFlUxLGC5jaaRXB2nETU7cL2R6e/sFL8vc3iNZS5GvBu90dUH2oaMYZLqK5oItpS+RYJRNB9fYvtbBqlZJ82JPPTpBPqUGrD1XSaFiu5zQhGz2VXO75UH5L8okZ3BofVePlDYd+4KMfdaVf/Jb1X8J+Ab4j5igXYwdcM14nllp1p0bNewl/i6t+qBWD+/ER+tIAEPr+cDutxgBj/7HfMriaLRzFi4V2ljovan1kNK6YbCgClHn/FuSaAiOH7UnVzjqjBsO9K4CSGH49/t2fpiRC7LEJ1+UoE8GP0V75hdRIhu8ao9Yx0S8afd10aKhsShxGiztC6LGkJeHzthp894QnHQAAA/v58lAAAAABpifRUKSXT1mI/7zQFldvK8Kd+/S8mob3euL78jxKWfFa13auRXqwOF1Kbf2HXGNaldVY24MOa5Fy9nq0rjT3vk7+sK2yhNdohmYoF6b4IlxRrd3iOPXA7gYqXes8ntb2nSpRiIZPiAg8OITWBXlDWAHVuxvcwsDupqf8B/so1eyM7KAop0heUf/0wkrCP7any8YMcmi39ofiq1nFR4w+dsdL2zfXMmBTLWCLP4h+6asIUzXPpCVsTK+YSQ7EZrZCfUjaCR/of/E/SQkwq6jNueKXZ8EL8FYmVbdHRey6RIMLIy5ZuTpe86pXX7e7wUtn496ptjmwlfziylQtqymV/9e4NK3/zl60m4X/kz+SanW7LGc6F6xu2lpsAUw95sDPDqcoKBge+5LUPcFZaKXo8S3m5m3exmUpa0C1L3Xn7QLXr+yUSPC98Cc5dapY9S+USOJqSqqwif5Z88cOjcSGhn4Z4GkEq5ny6QAsb4XF37eGtdrMVG6HzC3Uw3/raAWUhDJ+dGhWyS3ZNtaIhpiuK0t7mgSeWxfrCxu18cCLP4C7R7cTg6DE4mUxdB1ifiIkcEKfJQ4P1+aYhFLQ7TmnNozVsuoVUq8WKr+Um5QiTsNVHHVFsVvE3rUB+cT10lpb0exgCICBVrAjo1pu/veMS+/7GE9v/MNtuUqKKRQ722DwdYFRKWwYIYFNSDdvxsNasXTqVlByMp9FMpMvK89iT++35zdPwGF/AHQwzzEc3aqfVLIFMIb7GuNqz49JXz8iXXai32hc8ziaANT9ilK2xlQPOlEeANMVZKI+UUFGvvLryi4olrg9Dlkg6sjXmK4tg7cB5tYEFDHYl7fqIb7w/DxUaPZeNYIHcdX7dcDzxAJJrU3gmB5PJBzrs9UVv21BmxmC5pl2G7FufEcEwa8R46jOEQehGjzgh294RipLSy4k/f6B4BgtjUdYflfzn+sBryINDf0P+uqUsYlcYNDJ3f6VAuExfZwUGAnVx2M52iqycYu2dpz71Ceii7Eo34QWw14mzDUD7YuyxJLWL5voA1N02K345MAn15eRQQ3KazLYv+C2iG1B/ue6JHDjnkDZrQUxL7xiXLGviBK1TFZYuwfUVCJJMyXM1GEZB3fvMI2ft/8+iU3wuYsSnGNGdMg5F/ACPE+w+xRN2tnYc8nTpm1HLfXsvCet6vij9V0vZadF1YdeIlKBYe3x2E/XJTzPM+PHCqzBYnMnoecul+7cV0VHaME9VM0hx/ZCXOZmtF2DuvaSJu564aliolUugmw7fBkkR8sVNIXX1PapfIhwxmi/52KN1KrTdL9RBwb+lZ/3b7hOAyMl2Z4nOSqeb1CoPMIoPI2CjxfcZAM6oGJpwVW3xahUC/WnSvrmmczO6+e1NaiBzLVtno853eRffI3mpwnq0b1+emJcZ5VdxhbCh8V7CIG+I/TtC/KhhEhVFm9dMVShAdx1QESXMVFu2GHT4yhc9DZcFO5ZY6zOOULLfY1+uzkLOzImQozd0tvWfzXuAh8AdcXzlgMdlwet3s8r3fND8BLTzgBFxWZsTPkVxTk6UZCtwkaLbBlux8lHw/WtbLwvbnmLh/RC/ouVzenxx93ehg5hrdX5vQm8vTOuPLKSrznL09n20T2NARLFVuyd0Hi4Xc3+f89iHOnLPiPxaynjZKlmXzhY2igoF563MI1ig5id/iI3sLznTT323ek0bJwgrw1U2SVEodEL2UuEoG3FEwiA4IrMkrj1SJCS3NFc81E9bwCVg6oAVyLZEJF8QBcUs5F6IwlSopATIjhptKixS3OyMfpUreOwHhedFQgDOx5fjADCGzbRt0tVzbeS0T6kZklLPRvKMAdsbk+3NsDaFaa52QibPGLn9zPj+1nZnjRDA3sbPgYDATcCywJXtqbuMwRRPK4OgTV2FXxm5th+ReIAJ/sxFz6Vye3toLYVRJN/553HBHs97GQr8B0v36ZxvDUMOZvT2Q1UujOT9T78EUMavb0LOW3bcc/hE1YvaCdj03O+uFTXOBO18tDy1f2qbb8RgmlBxTaCxLJgdHqCT/XwlWaM+JKw5duZeAwAJrINyqvmR8BY4EQUFOvHdvb4nRKL0JhvUF2/B4AHc5bfR1Vcqnlp8JKqmNSlcRNvuwxddbYylqbY4IsfuwQ52WJJAPzLCcInei2fjKiHlVjrZKGquIAzS9kVjaKWHyE64zsC1khQfl39L0qNPx3/eug3HbUCwPr0+P0AHlewYuWiCq/wKrw8sWARdNC150hxWtm8Mn/56NJcKye93HQikA7hIzA7AxqC6BNFRgArP5Jl/gK3XdV4tKKu71EdRSjdZkDQ6mlOvVxyRUOuVxAKWX/f/ys4Ao1OtFgiIxxslVTQb/mrY/vX+8LnARlsVseHflQEgHrvwcgA2hchjPIhg37ci2efAFnYQcqXidbrqaUt1D0KEf7IkixNoy3F9H5T4NUMhOKwG7C3oOPCnc6KOW8AjcpMyN+NVtABfM6U7xxCXMMlbubao/LI7Fs/IXqierhNIRYK3796I6bdEzuCyCdcYK9QOhkmysUQHNwDZHEGb4vuqhZmuON2/iyp3ZugKDroNIzt1b94Iu2dBsBKJBwsdaFgeqtYydtTIIIlsYDT7B4sDjhk7JqU+oisa3/LuTzf9JOuR0ciKcFJDYPw2uzh26vw5o1aTD7ysq1UQmzNS3PpZr2TNGb0fR8sY2eGDGRKg7naFpMhxF3Zqp3hXxhLljOL7vm47vD6Sw1mxLjbAAhs8DIMlGoYtUDCZhvVaSp2C0pd3DyXY3vTqbM5EZ/2TA6uyBx+QlDAZgcmkUAIJ0vPVT/U4OwCGHM3WO9DLDCEarbkrAV1eStRIgeZ5oqA1MyalQ96p62lXz3239is0q7qE5k67jjwGwECFDWpNMHJkPdQIk29oMkHDh8iy59oFMW61zzCn5eON3UKv3V2TIFukkt/g4+r0luffSRtAN8K5YtIeqh3onCUCcqmEZR+26HtweTqN3LtWgn4KoDdTjLWeIatjNH3l/IiKNGHrpjBzu59p9yIbxqkAFwMxml00EVBNmEIA1ODthRKUz9rkI0Fhp7MwiKwrWFJdIJ1k2GezlkBVa2FVSZ5rx1XxnJYd+vaP85rlcNgIIFK0jMgG6vSQUbiVOGN5DT4EmWsch6NZyBzcYyOpaTp2PaOONDusdshkvrOspFQCS0/5b2fy6iYFOzpFFFmJ4975jdWFRDjs5l7fBLVoD2C8bKiv/CxKIoxXs1T4LoNi4PnC5I+WrINOn+ancugF7bjVQQioaUMLPMjJ8cjvmgpWw1qhomc11637va6QfC+TOgerTl2hCZsF9ZKrn8Eh5U4wET6fa7BUNBiS9ia9qDFSJWVd1FsBbYYfATYTgf17uM41tcyQJOky0zSsl7MKlZwKKfGNGLjLNFA+l3nb/c6z8LeeoOKkjbHIhy6J33Qxr9TDXBhqXk76e/mId4QQQ8CFfOh97j/7x+eTzXMeq8sCJJjGpgBxHGqs9d5HDpxP3GO9/c10vfpvrJTuakmgV9BB/nOGv8CyLvzsSepjQVgWw2krV5Aybsd/iOvt5l1dJeidnDyBIjJ5BATG7XwGko9zkfxNeVlNh3eJH/Jir/IA7Jma558qWQFUvkFxa+81NLBsEQyfJTw1E5FC8S4Ei1ddHpG/3XZrpeREFJfeN813SxoLzPQ3qWgIoK21Z5o+uRDOzgGmffEgT+jkOl5/mXr/y9g4xC3sXR58Xq0brh5+H3ndpogsO7iNT7pNys05cqZNii/g7Ty7vFBaIx2ub0XXpKWWDIlD1maVBXcTqf9k+R0v9i4Z7e0R/adJsziGPtvuSuhszlCU3m/k0anh2Q1c1/9RXqUavgM0OReY7F9duGJt84ecBjIXYqeNn1jfE8w928o6eAgM44p3QUoGVWDVHR2+ETz7MsfR7W5JIV9oAT9hSQA5CU1NfCRCkpWv1JvXIIKNagNGueL0ezqstZI1QXSMgOYTspLcWevv07Q3JN02CKiI3IF2RqGsGQR4cvdea7N0PSY7+/JwUe/wMnIhR6Gt6oLQ69GcQsAglezAcfIYSQeX8acMmEyxFnWFk6bZ4FkFSjoZmOjt0KYtENqQlcwQHrBsMqOzX3MzUBunI+/MpTV0yqaGa4V6JZZDWVFBNyrW6KBxy7iDLDK8q5jDegJspUsUAaL2GHYM1vJdAtn0fGFAae3uUrXRv6N6ENaAm55xGUXsWUvBc5GkOIk+MAllfzZ5gEU9o3kDH7nroqOwQ4aIptXgnMdh/TdFE7vmkOI5+Pq9lbSoGXxQGTYZ1AGRTe0Ga8Zj1G98PedHuGcPLUS0n4GEqDh1AzShg5yYHqf5p+8H8nT1EGl/7R/NIMY+lb07Fw1cP6H/sNFjVjeS2hV8EnTRC4bFOEaQVWuwhqE8YLFENJnj/NvXUn1QbLd/tTWopfTRZHdRRsJNqFVCktAw3L75omFaaD27FI9M2l4JKdph1xCOP58EFEB4cUDwpQCGpSJAwzEXIp/KzfR4gOl9t0v319u7BPVPmXkEdZ2CpxcHi5mw4LVEehdiSkuiuxJxlyKmGonEow4BrhaAR0bj/i1Wqj3GMZLqm8U+S2gpQXZmKkLIWcxeo5Uf++4rHIL6rlU62z09CKXU/Aimm3QYNKUJdywlR/xX3XeO7SCLUzGDDwLEBLLOehk8qAjLEiI4oEquRPCx+/ThqdUgQfYwyjbIluzQdWtiUhk+kPC0S/WVVrSL2nkdErDVkY+FO6pYqbKPJG5N5GMWCxanp+dBCsD7MfGeSwijevJTPs6L8B53XzdbYpzhZQuIiK+MmSh+TLPyUf969e5YqLGgBImYrV6UDIxYxW8HZR2CQbp9Wmhwi1pa8tiSvGjddIB3fpKz0TLFNnJSUL3mMSa58hB/ADv1B1NX7KOP8/LNZoGrlgZkuUKDWj6F8MdB5/3XbMttBb4tSiQlhEYQ7vHHgay8VBAqESz/qxuLLgCM5HsHLTnhZcFBfOZc++tPaslahhZ03u8pvAgw3a6HatFSqpqYGRGDOd7AQ+UuewnWf1c+yX3Iq+5jAb6hot/gs1ChVQfwepywcszYjUi6I51b9Zzb/JJsI47/J1mxbDuXnlu2G+TwzbXLUqc5p2cwvX9MR8fanYiXe+imB/rx2/V7DJdIk+PJ2MWzGlZ6UOShQX5Ejbg6YWYsOdOA/5NNuZW+r6Fbdhuj1JJ028i64o0MxFAWW2L0ejV8E4IXKd5uY+7gDyD675/clPfhEuY9VBkSQnpv7eKhmsLCcABcBWm02z9gQSNW7aRk2Z9twgvKosTd7eUnwOyhe04DSlod57Plq5Rfg1Mw3jRKcc0atE7lgCsF/cBhfMWyzI/TAC7W/0HXNpynw4C2rRH/oPzO073JNOy37oCzdcS8AxxXsnzPDANJH1Tv3fILjmU8Y7n4N5qQ3gAEh6DG9BQMDTSBzxaLBUAFCDmR5WuohgHJXzKbh2XvQpo1ejMEbWcG1YFcSdRK1XiF0/hVbyq+CC2o2SnIqzS3THidt/DWuQiePx3r7GA7E0OQgjr+LXzaSpKZ9OGHnlEyV3H78+O7ocqofl4sodTKDBTpm8tSB9VcPMT+DjWV/3aGMAYbpFVru5a72xCWjFSphccmTKuSOyHXopz+9Un4mhfRjpXfphob74a/1LvOdFhLwwdtRrMVacA2r5mzycXfizdC/IzzmGxcRKmOvktbCrrzjh2L559XS4JcsAFBGBaZfoAcLxlqgl3lDe4RBdEioEHcgmOhePYZRTSWN3NBvds9hb9f8slZM0v5t3Vb9XKPrQZKcAxCOPoqETAuBiedANmqtwmEMA/q9aE5AaAI5CaXQAAAAA==","bB":"data:image/webp;base64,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","bN":"data:image/webp;base64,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","bR":"data:image/webp;base64,UklGRu4ZAABXRUJQVlA4WAoAAAAQAAAAvwAAvwAAQUxQSG8GAAABsMZq2/LG0Qd2JllnMAzFgYUyMzMzMzMzpSkzMzNaUUZWLMufrCjRqszMFJVba9B69ejRo/tH7M+fu8+Tf7sbERPg/d///+XWn5oFfXNX23q3g0465/zBO2698pbbLx+45oLjdu2cNmPGFCm9UJBo5bMvysdOjfohEHLOOSIiR5OdIwB4Mz0Vaa5vgZAgSRGWYljfiq2Gzfxn365b7/3ARGdd54ORsMii/rp63LfnbLle79ptoTnN6163BNWf9OspQZICYe96/MdQweQPXj5ubmBHunv/wm8AHJEjIcypI5xogOCMemYyQxwROeCL6PbDVg4smHn42wAgTlCVcFQdsyoNGapnAIzqTIAA+Xn6tb0HLBEI4n5Wxz/QQMF7Ybw5DnEFEAe0adf2CiqCOoUWxNsF3IjyrHiHC8epSjzWr5v/OAh1E86JdyJcchCsE+9pUF0gRL5qwZsi9THG07FuATWAsWOsv30hUh/L87r5Q+D6wOiLE46AG0A4LtZqINRPuMbT/RxQAoST42R+hDTkOT/OxZAEHI5SbvdEBJ8FMbpBaCDj7aYY035Dkg4bK7chXAKA9MZYD64RgnJrjM0hCQijV7kFyTDOi3E4qBEg9MW4QzgJTGSU6yaRRF4Lat0FadA6tdIfQRJgfDRNuem/IgmRJSvWKgkatG+tNcFIZDxULvM1OAEQjqgR/Nogwa21LgIlQXjSUz4cTUbwWlCtAw0v+dVSn0GSuV07fzgZMOZW2xTSGMEfqWorQpAk4xztvJtAiYg8WO08UGPAOLnaeeCEdlfvDHAiwKLzBq++/LKbfoM0CISBDTb81wprliGJCNZR74DEAEx8vwR/RUGDe9XbEpIUCwD+K4CJmCm5jHqrJweICP7TBT+H6q0M5cc99dt1EzyjX0Y3xu0GOOWu1i/8BKLaIfp5r6vmsKF+/nvQ3GE1/bwsWC9hdBhwmWr4sdmAPUF6EUYCA9bSzOEiz8Au3fayoOVHiFqEHSzwBoXUEl7JhNUgopTIK74JXkkth009G1cE68RuLDDCOx1OI2HM9az07wPrI4L1PTvTY2BthLCeZ+ms35iVIRzi2TqfWFQh3O4b420CFkUYQynP3HU0EYw0eQZvIaKFYCLjmXwvWI0PApsuBikBoRaT/AfAWjA6TQqGWPRY06T0K4ugx54mzYIocqJJq6ryjEnbKSJ43bfobLAiH4QWPQJR5Itmi8ZVWdRhUOoTRSCYZ9CcRZoQdjLonyLQ02F3gzYHqXKcQbvCKUK41aDTlVkY2HMvSBHGm2lzwjGwIiLlFnNaFkEUAaHNnBlgaMrY2JwVQcrsbc5a6lxuzl7KCB4xZwCsChCZU4SoIvg1bc1H6pRnGdP8mzIAVjamy0FZwXbGLIC2jBON2QmsDOFKY44HqfOwMdepwxhvMiXIg5UR/NhqSsu3+gh1mNJOIsqAsJopc+GgrcPWpmwMUodwuin7wqnDeNyU60HqAO/5hvgRRCFKGxL+CJVnGzIDGgvWMmQNiEKMUwzZB6zSg4ZcAFEpZ8hjYJVeS5vhRyoJyrPNaPpAJ8FcM+aUIQqhgo3NmA9Wam8z1oGDxoSLzNgTFZUYLwdWDMCpJPgoZcUtIJVAXzQZEeTBOrHMMaJZGEphXSO6oNfxRqylluAmIzZTC/KwEWerJfggtOFpiFoTGRP8kmJLukwIJ9QC0GNBy+XE0JpxXUa9mYPQ/oIm1fwDKwCrJoK3uxTzB8EE7R0WzVOr+QGwQH/CsrWVSg+DYKIA66nkP4YKjBTmVTXaBwQzGT+26NP2qxM7QLhVn1tAMFTIdWszEwxTCQ9oc7E1EMzQJfgEYgzLLrq0LzNHcI0ua4jAnLwum4Hs+TatyuYWLWtT5SyLZEVN/IftgWAtTdJFsDmE7VT5t0kHaZL5UcSgMzTpcLDoAk16YdJlmvRDMLWbD7boak3Ws8jhJk1WYhFzCHdo0loBEzPVZEVpMtemuEwY0KQNy2DuIjeoSeoZlB8fyj7/YjabHR4ezuUX5gvFkVyukJ9cKERRVCqVxkbHXnntlVdeGR8di0pRaTQaHR2LClFUKEalUrEURVFUKJaiyYVisZgvFEaGhoeGsgtHciO5XC6fG85msy8///yLjz1+9dXA2Zp4YWerH8QMJ6fCuKnq6Zqp2GEqfpiqHqZSqTAMw2ByWDuo6fue19MdqvI/zQIAVlA4IFgTAACwRwCdASrAAMAAPj0cjEQiIaGUOyzAIAPEsrdwYAAzMRQ4D645s/XfpAIx9/6r5/u4Q83Hmk6eZQNe0X4uPdetb+GYj+oLUj+V/hn+R/e/Qr/l+CPwo/xv737BH5d/U/O7ew81frvQF93fvff9alPhH2Af5x/YPRj/p+G/9v/6nsBfpP1Yv8LyE/WvsFqaz2ONZ7HGs9b01io+gscazm+sx6eMyGBiZ8DbTDUNX/a6DKetqhRa86fTVD9o+OX2SNg7Qy3opd4t+14ddniHbHzV4ZUA391T3HKVhEeU5NXlfNj/J4d6ZD6BDCCaOFoXYNIp6fpm2/rrn1Pk6p1sT6aZdak6c3h7wzbywq4Vz5dY0iNNWjBBL7ogbx/bvpvFOeajV+3cm3050usH7k3wWmHjpLtW0Kv0pjaWAYHr6KRZakWHpGD8OX9FGxMw7uKUYDqnf6yswnE0546Zd6SrEXvLCxBA+HS6mkDtRaDzA1uY07Lyh83HDD3SWAg9jO3COWXWO8kbD//C/fXHq3o0CjPUfcnQfSp4KEQPyDUc7pEK78Do4eGok3zImoPYCNlq1swPRbIHiyy+Qbx0PGWBhm5EPGiZR3nHyZR21eIO2lK9x9lsCeH8/fYQbm1R42SBiJhdXsDXCHk2YEh8Dc+txgJTLU9BjHkUcNyfrETN6lBh61lEKMNIT8CFeG/NMUW/FEz8UPRywxKKIQl7XZaKh9yPt5heB1zXA2zPx4cC6n7huxpMN5WA52OyIzIFTbLi8NQ8mvlVDqAA/vHGgAAyovyAyJQOeQAzb5+7GLhGd4WVlec/oNDbd9qfV8eke+2kCdyZkJIvFxQSP32FCONi7fW8V/LBEHJetY+BDOHG0ngtrYh7s4/XcoWA+lDQsg4PQF2aomdUgXpTpg4Kj9HdSI6G3Qgoz69a8KZBYfdfKUd+qeZuigVmm9sPoy0VaHuy+f4yG69zZl+9w9b7e4dJFTb3P8sQIWzyT9K+jLVaugn20mYrPBK7/G6x/xkUmvVzzJLpHPM3rWWlKsbXOd8WtEE5C+M8llw96+SkBrKv+EA7iiwPor+7sx2+XafJMkUh5OFglLT6ZYpL6BTxlYaejGVWHEKK2XYTG4nQrjZ0SrpGe/QThtEJLQlgMGB7DvPXpfpxdLDwY/u8yw+2f7QSbOaiZ7wS7/SsP+PlFAHts2hp4OrzxfAvSkBOPeUv42cogz2MLvgPnMbMswO0+MO/1fOZUEHZj8yojMuZl1ipWHc5veKb4LMud1Cd+4EMU4WRdrL6uDtLVmTwJ1LSSfwEX62pN/P0mkH+2b5SWqOKfU1LbGEqe72c4wPhKlqyVf4rOvd1VZ8Ih/noAAyQJOWhBVay7uMf7s5xw580OgEEYyG/qQtdZJnvRdTlT0N9W92RdO2VFenQzC1axGj4lrV8CC8RJBtZ/LGpCFt7Ibx1s60gW7yjEXGpe2lt3WaYoNIJOglbAmp2Pvx/IyH9I0S69fY3p5EcQW5OX1/ALw8yQU+FibI8TXBsrdrRuDfsBKMsHZzBnAtefT9y48rVscBfEeIO5luSOHOSpjf2KBne+TP7cVV+/uPmv4R32GHibItMTgyLUzOnMuiWLFGzmsDO70TM+Ni2MwD9JJbmVvtuFnuociq6DIa2hpAOBF7vKWk9y+25C4XYWGrhEEuzNUJc/nfnIfXwG8pUrE3VAYWfFPcRcDhzDSbLpm9vNhXIjyYPaOAhPdaP9Stcam/irU6RvsidGRvpTmuMc9OPx0AeN6V0Qlr/KxdIwtKOs4DGpDZ1KjOJlCjQ2HAwsWyPZ9oGM0+wRip26P/eybfNKDYc43xkPYaeyzmJwX/hIVLZG6X/LdksxBdBWFxHe1jvrsNsFeTTnShSDVOk+lMXioEyn33LybpAzE1MII1FIk8hfjwCH0fqhgbVqvuHOO6pEB3vkRUEJbLteXALUCoGaSv7sWwezG5P1AQV6HTpEGNC7hfKoa4WD625+XrHU7K2OOscPuk6zK4gbMIHfQi9WOqKmYFpa+LUhzGBmF8nVYywuml7W6NQf0MbXIo1C4gYlJveFVyejiE2Fyk8xBaLUmN0JuoU6pJSbvz2PjU1vL1K7daXoOPZEIS57lX3j9wAQd5m5G1esyaN7Lnj4PGlBHPanht2z3A8q79N/FaPnC2BY4PZqjhS64H6RTbtP/aKC0VxuPQf2WQbgDxPSnJCV9jCb+ptbByBCr0kK8gE5wRVFPLGezOU0/zah8qRnIpa+Cf+M5cAwB8o5GnO4MsBQAnM+wIpiBOFeCYG+HPOe4BJid5QIJg/DFtq6h8fVHvX0r51cGj+Nx8QyX29me1j1TK6PZ7u1IzZmkGp3N+VCGzV5byHj03ZVv2zyp5ilzxQJ/DydWMsmgeuMU2ltDoqH3W9yM3c8I3otLNIAjwCPeU+HipzfHtZFwcQmJLJwaxFtPJeyotcdjyLSCXX48sEAkYLyqXCBWVbqp4N2CALKfSCXs5TgeS7K/4gigKj41eBK8VX7F0CfW9gC+dS9v9NL9M+94jExLu5XDVqbzrEd8vUJsRqH1sftiHQzIzFZveH5eiqw619/xGcgbxAdkm86iaciikO+o+qpt2CszLY+xcft7Vq8sPPj0HXK0AaVFwTAo2s/QLJ2CpnM83jTsdzms5qW2e+Lx0nYj2k6XAprrh+mz+cIsGLOu1mKEo9iP13CKRSc1zjJB9OXgvii0gKOxPMGGKjch9Q5S8ZSRDiQkULlXwiZdBtQhFPdN6miB+UP4/zAt5pOhfIje2w0rPTRitFH9iuyw7+Yz254BgbTM3wMNAoz8ZZoGqIf24QSTARNAYZhNRm+EQ5ILPTUw3pFXMNhc7KQ071O+wTZ73HcTkGjlPkA+s5dXeitSwe8ghzPl5bFNxjXUL9VT03qQeCMwJzkexEzDVaga2nxrOq1+A3acAOKJ5e5DtkDbSGcQxk22vN/DsWiNsCxL6C0rfO30tdFVjnUbITSfuTOG28ECqWFk6i5mDRQMa28uMER1vjOjAudF4BU1ap/wjeouebbjCRrY3HQbGEoP8K0k4VWmdO4g45rKYH0xoVM7ClvH9FxR0i78U5jrHISe8/hcpSwt44FYo1T8iIafHcZX5pkZE0s/mmgXnI3gefmz5EFW0KlrCFQ7gUB7BJI8hBEns/jtV8vNxZZ4W7neqw49CTvpxXq/MCTV5LhskGRqqssJJ2rYr8RC4VWZK2xLXUABP3Mu884mDVNFTRob1tuFU+1q+S/EFC0uLvEIT9WckI1DBn15fyr73BaZCDjuI8eQ2KV/AI1ispTxngZkeQooO7l7WIMRZsbItnrK7Mqo6LAay/ixxnCwvXz0xx4FJ57CUqXlWWXg4+gyZ6y6yUFLRWDEHIvl8Z9+foHHeHQjHuzqh1QBBGdW1ztd2eeP5/UQOVlDV2yjpKKHLZJceIGX86TbIKCZBEjbWmutpqb/i5j9QqZcqKoOTnnw5qIJx71o/sJUO2Yi7MlOpFGGduvk8clgZKDOzxzWrnhCJpe/vk+mj7gh0+kHIIyBYId1h5deOq003MbYxLvxWWbqB7QSbGEKYqrMUZs9Nzc0I1SUY87fLB3xy4NBrHOTtrsmxsKTgXZU4ZBctsSfVqVvrYoCTj8RuFvpMuYe/SmqTvFepcNoWk9XOaX5Uvr/qUAy5OGyKm1cYKv60LwTPWr8zZcH5JtE8p8Rnku0Zjs7oY6Bg//yCV4OsEM5omJI9SmaLtlYNplSrskxUeVBk6JEcnSkWufNm+VUCQCrpySM0cXh9fLPnc+izy2hp53THZE5m7ltJ068/QeVGofG+JSnjZ2mpoZieHG6gjueuwW50fj+fXjxGhEvhYfbb6mraXKI2GeV+eQBukzt68jf/oMgR9TsDcF6M3mdefUUX0p0Ll/s0hrCZX5e6YblNoyKpCR3eS7b3JO6Ih9M/2XPvv/b+mp2XroZxpCBR5Kx0LiLMPFOnIqapPoexGF62o5DEyADrAyqhF2jrBpVbcIX6wFV9Ym2n++pN8XXK37kjNPdZujoXQhsk7DLUtTGSoYFPSLgrcqYMEXS7R8LlFrGySCP9U9DujzgwR5s0yOxvKhLszvhqOtpGz7/vEMNKTk+ZbXqXbU2Z9TJCk5nDFatq/63X9EANIniMPHgDGHXiVrR8swEE272ASYv5lcwPF9nY7VWVZU6dmO58MN6SsSTTfjpCba1R+o5LDN6CDPwMR5WLyH+HvheKNV/LavVQNaq8qdBdnfcc3j+hsmVoRmP5+RuLEkVJI6gCa/sW9oOj4ODikEjQRSQZBjS26Ns2eD/KRKknrIACdw9c7Sbo8tUg0w3dVeDfg5s9D+KhF0LDDr7gnq2kIsawe+9x8TgeP/EC+I49rKnYzv9hEyv0c+cHMA42Hz2j0ldJdSd2jv1DJ4qUjnYtJjjSINpUo6r69NmyRr4PcZQSyimjApIx8zSQtDd2jaEn9sYthnWwvQmtUN1zH3pDE4gbh+p8aj6VSURR9UHR9+gvZ/G0VbGNmHstQUsdylpWPyP1JcAxEvko9FrEdCSjtnVtzq6jIY7A3XfSTTCxraUZB4zKgnHKc5EfhqUmPl06OeTby1LrK5Gn5AMIQEpt5dczhCI6NhZ4foezzfr5L9e+FMkQNiysLJq736wcJMXl/TsivsapgEkVB5UCySpLrKXEfOtwvf39MHf+py9fLpgIxmuUTzqun89GFn0s7PZq7K6dXh+WcAqTfoPp/WG3pAKFIYEglvlGnhLQ+00ccGcNBazkZ3IAV25Y39pBUJp7jbnRjjJYptM1gleaU2VMZ6viLsxN+fvKe4+fnvZK6rsqyhtYidDkgchZEcoEZeIOWteXxrPKJGz+FNGQFcJHy0S1ghhGm/YHUKXBIUMiOYiijV/SWVJEOk71EQbdiXzk1GzuF0ZorytS0Sd3CGu9UVcoOVg1D/Lj46jZ9/jwXdK4Xxxec7Tm3shEFhP4frFnfsVAFhy32jXkdMyCvuGBn2rgR5tmVf2cLywo9vOswyjhcEn4Lcza8wEenImlFc9jhWNyxyFwK6OC5X/GW2gJTFmNcY0BNDQWqiSWy76QVKf8nQBfT1++QIDxoJ+1fQgyyLHZVgCXPjUJyl9tsdrQP18Gg/ccW7nrj5IdOcYWuuaGLs/KNp84nvhqpNHpCSGuHQcA6hWVzniwWa54ybtjUPDhHUGAO+sV9VUo1pAr4X07znqHx/z6FV7E+Eexm/3+HZnPsLySkOhVy9yF2zcWPvoUUHOemYIMd7WmktMHQGo0T3xFA/NCpt6VxzWaZr6YC+B/c8oWoQB/vot4lt7SKPVTsizma5FaQyq9cd4o/rIkBfywHJUMelU3WnKm8k62MTZf7zTJr73OgrJCaO8Xly0hMUupNflSUu1deb4jw0thhowGwRtkWrrZl/nrWvqJcpcMWh7VqOEl3Qt1QQ0x35VlfkYullgLZTO2JHLb/16ef/3U1bHRW++DohcrO7TG4PoJPD5uJxlgoQuxXT9FBwW7D7o43KjGIEaPkPWu8X6Lym1SyHS6XG3fkzMiM4qio4eQQ4Fpd2DqZAOQdGXHv6PnZ/nn0BKO29b8yeeGhHYU+hgi3+sNcZHrouMD7CcijiDOYt9OOfZxGfbvnk5mbKDuZsLld7JHJy+OWbliMZuFeH+vaCJGBqs7BYPCnpNqVh/pGaWoygQXdHiaBiPdmTCIGKNtBTIWxcSxA6RYkZnUDE7HC0i7eYaajFfGIMzrVzjKOdyK5eAYQdzsLzhVPQem8NPqJAoNA//WrAr89pTtI/4TD6JS/ft97aNgFudprStFVujtjU/c1/+coLSMioPpV7I0K2cNUdgvfpdiL1Rf1NHCfnXFh8qx/tKxUqF1ylGPLo8Zr2y58Dn8DNjbtyverZxVgYeLcVamEBzXPPE4NpH7TVTiXxBN0jEmm4DQY5ZW6G5wn1IVCAkQz15uLukv+9M52gQLMS3/U31VmB1dSGmrwzuFg7HC5uxEUwzIF3qMMFzW3sr2Iwoo9ezXWjgtvbk4J2olgvLKgs3qsM/0D+4q3JBvYTHyCaNMnhANjgW3eRIFEojwJWJx65ENxX5rQsNaiGA+nKUvV0KhgUTorOufLz/AUE7CaxeaHfdDdxnRfyzFSfnO/qToO/IGCQUvxWLGA3M3pGJg/rfq4dT81+F/VkLK/DXwP59E6m6UQKqA73/8OaG4Ecb4LDhfhBdUi1KWgF54Rs+HvSB41I664Bv7bqDaLfMAUWmHt1ll5GLRUa51laYN/e8qP82O0VLqdHtqZWP+1tlKbdDW5yEhL3sq34Q6qWwIBHmclmd/W3IW1qGQyVkWDMtrcGvb7PEXJwTZUtCn/piRW/xLUtzfvNxrL1dZDb8ea3tr5kVx7Mk7gfnmkFioyKUFb7XFUYUaVX80Yz59W/ypFU0YbiW52m9zWdOuLP+J/NXUXbe+75yAEcJZJ67uTkDDXMjXEgMHO8uVdGF7xbgNGwRKPCEnj/B/RVM5gyANP0h89iMjQkKfo+xgcgVy7QA3uZYaUeYdCW1pfL6btZqBJHvEaeOEhjU07MRLwUsOpGqyyFEVlDVLcTXXbxMxLuXKutAAAAA==","bP":"data:image/webp;base64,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","wK":"data:image/webp;base64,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","wQ":"data:image/webp;base64,UklGRjIdAABXRUJQVlA4WAoAAAAQAAAAvwAAvwAAQUxQSJUJAAAB8MZsu2un2baNOd2x6bikd2p676GT3ntDhJ6eADKop4CwTHpI770XBOm9dwulglKQZSGQZVmWtTQ0dOrQ8cP2HOdaawx+XldETID5v///l/QkTQolSXZEkgNmNz91z7xph/TLV/Wxs5bce++SK/ZJdyyG3NDCPrc+UZ+PvZ5pZe9d355VtuMwaAVJWCfO5YRkY7lWxSKSrneSm05NdhDGdhAC9gkRfjZAp/Z3CsDeASGfr94huIl09LTcVK8x3NIyOyx/rd0BmE4HegtbB/gd5ODobbm1X/SOpaWm8P0Snz1AUFH4ehq5ym2ACrt5jkdZC4SqljMidxWFukB7ZbbpdNSFaxkQtaqfBEoEL8tU1inUBs+J2sF0VJP1aZbjCS2w654kZlMBPbY1ZLlTj0D34Iilz24jtOh4ZJb3KWqkTIhY6VttebC8LEPFn4QeeFHEKn4imIcbMgzelg92Xxmxqo78XJNhSEd+rotY5S+5vJybYdj2fIBXRKzkiX+JPEzOUPlnHsDO0yKWPt6eB5HRGcz7FDWSUyJmphFq4JZ+WaYCerK5Omajt3RTDc+YrPUUNcjzSfhKytJEq/JdipZwbKb0O6fmONVol5SXlCYhqJnc/MzaxcuvOrBMxZy7jdABNpVmMqfQKkE66nQGjV/86kernn9ock2xNTSvf5O9tn93brlGxUdOyfJCk72iRURHuNgoJiPf72TvXb9OLSmm0tmWpBNAhOTfRyuYkygqDn+Xe5hDCB1uqVTov5akOAEgAN8dWjxVbzJHgL2CQt5W6mdW0ymAGG68Z1MUIBxl/PdtY45g38LO4cVS+RGF2SF8q8yv/E06+IBdo4ziCYSXCE8x/ruRjtkdO0YVR8V6Ono7Ppt4mcr3SYdMQMeuRvUcSjYRdo81/jWbndBX2L5XMSQPUqjoeIGfSa/czOxg92CdIz3A9uYa4588S6E/uLlfEZxEoSbQXeNnTPUF24kMdLxC51EiC/jgTkbzJDpqCh9PCq70W0CFjtM1jLmRku2lRKN/RyYwN8holv4KqFDsmII7cqsoCX4oVVmZjXBDNU6hMNO3u6kcRdHi/UmhXUlQGaxT+YzIJDxbIXmULtu7x6gsgqUubOegAqtevoVQEk7WqO7yANcrDMoBWei4TKPsF4oWOg8usNpfu0Bl8FaNowh6Sr3fGXTMDL5SqjBIhFrcdFGB7d7FPDyjcROdh/Ayv08ID/xdrbAn8/D36gI7sC0frygkzyo8lfjsTG/bubPCcDq9LY8X2PCt+XhBofJvwgPorvW5js5HeLrCnsjDv08V2LD2fNyp0EDxoeVkj+RNP9jbFIZR9P5eXGBVnwu1HU9VGE9LX+FHSbahnYAH2L4+8Sv7G6K2bVqBlS7IR4PCSooXwbps59LSv2uIn5lDp0Ty2AIzU9qh5PhS4lfyNxWF12VKviYU3BEKw7oFSra1ttAatgEqAHc3/rXU+SzNMoygN9h5pYKZR2WRR9NCM03UEU4yiscCCoDsnmU6xI/CRzRKNlB0eKQp+Jp2UTpc4yaKAi0vz5B8QiiAn5crmHkqQO6upPDM+JyFAuD2VHhVR/h12teuDirYVKtwEECVrQNMMV5CBz8KN9d41WwhNCjcua9ptNS0drjf4G3UEMfRpjhvIMWPwi9LfXZ2UMK1fZR8R1FxHOtV+R2F/kKebor19BwpzoeOdyUeJ9BRFfw96W13ClSEC33SdRR6woFsPdYU74B7u0nxoXC+xzItgsN7Ww6h8gcl2ZJVFPoK2TG/2hR1zanrCB86XpAp/ZaiZLmgl9J/CSXZXpltGS09Qa49vtwUfTqFgAcdT8xSlQOVhRvLexwKUH1Upul09ITkdjFBTF6l+EA4OsPuVKPlmB630anJ1CwTmaMXZ5lAju3yIrB9SF9TKGqCVcaYqr8pSqC7K8MICn1h2+pDUfsn4UPhD5V9LGQ+W1NjRtNRG9xc3sfu3YAX3ROloUjehR+FL5X09rrkAdzHmOa85HbtbUgbhd7OXW6CeQUV6Nic9KhuJfSEc0wVmEfkjuylqoVCb6BteDgG5jRoeXmP/SQ/H5ixlDw4Tu9RsoFCjfdLw5E8DlGgcIwx5nQ65jM39fc8PZMakzTRUhNzTEBPoNUAttYasyxP+Ra0lhkznY6a4C4hGdBBKFD4a3m6USQ/OeSFjuebSXRQkY/SkJj76TQofPd5Cov8fgdQU3ixCepRFBWCBIvcURmSawhLeTuVxbHoHXSEG9KwmJUQnXCD55rA7sPI0A4MTWkLJSbgOhPcG+liIjwhPMMJxEPYXh2etIURcVybhMesgMRkkgnwnowH6IaFqGQjJR6fmCDPpY2F8PwwjYBEArA1YUpbKHFwXGsCfS2icVio6ogogG2VoUo2EjEQLDHBvoAuBuBe4aoVxIBb03Cl6ynhs5xqAn55DBzrQlbdRYRO+EIaMnMvInC2CfpousCBnQPCVrYRCN0LJvAX0YVNeFzo6juBkIGtVaFLXmDQLFeY4I8NGoQHh68ix5BxU1n4zCq6cAlXmggeQhsucJ8YVLcSoQJ/TWNgHqILleP5JorHEaGS7vo4VDgGWvhqGgfzOCVMwFkmkofQhYmdA2PRr40I06smmk20IXI8PR5HQgIE5AbHo7yVCI9wfRoPsyFElleaiJ5DCQ4o+8Skv0OAWtKYpOso4WkyUZ1FFxrhwXE5nDY06K6Ky9B2ICzCdWlcSjZSwuL4eBKTZNjcToYW3bfukcai8uA7f2V4Qbl1ydHlUTju0a42SnhI4WdfPj88AmczB4JBFjrHyaFLr+sSEgy0kMILw5bcRWHYYTkmaBfRMfSQLdUBq+u2CB4dmwL2LIURFO4RrAaCUcDzwboREgXA1gYq/ZxxoOXZgdrDAXFwbArUQbSMo3BzaZimMhcJghVhWkMXC2FDmO6KyQFBSt+lxOPYIJX9ScRjSpBKf6DE45wgpevjAV4epORBulhIqF6gxOOyIJVuJOJxSZDKNsfkojBti8nFQSr9gc45Z3t1vVtN17u11jpnezprrXXWOuestdb1tNa6Xm3fQoGIc85Zx0lBStc5ht0xo5wUpGQeW9Y0Na9euWLFbaseemjt2jvXrF6+fPnyRT0XLpg/f8GCeQuXrbzr3jVNa+5c0Th/XuOyZY033djYOL9xcWPjosbFK5tXLblt9aqmpuZ7mlasWNXUvGbFosWLG2+aO3fO7DmzPuBH33629srxy+687gfuHSST7lxp+k6SJDHaiSnSssFl5eWJ6Vk52PwvvQBWUDggdhMAAPBLAJ0BKsAAwAA+PRqLRCIhoRN6VYwgA8S0t3PTMJV8goRc7Yf774T/jvz/+E/Lb2AMwfUXml+6/4v7ePebvZ+GmoL+O/0L/S/2r6t+QS2fzBfaT6p/wfEP/t/RL7B/7v3Af5T/Ov9Z+bHxV34f3D/i+wF/Mv7X/uP7v+Zn0sf1H/X/zP+j/cH2xfoP+U/8v+h+AX+Yf1j/i/3z98v9N87fsw9EH9kv/0Zj5tNptNptNptNptNptNmgM+XAl5MAVPj1LcOG32wvdJM4IdWO/cD60KwM5ObMLU9aulwGri3NHN5VucPHf2fq0wn0nCpIlZupexVXMCIhmBg/C3HZnylbXRFWdyrQj8FZcdCRHInc1aNy2l3CdbKULuZ+F0Q930cDO38ARp19Yq+wl8zy1yVO3arKqcxwfrxYne01m4Z94hl+bk8UedjytVjgS2oGW6nkLDx2XfFBCz++Qc4oQL4QCu5lp4sJnHQGc5u+N8h0aVX7WmCkGAVWkRnahFgHM7BK7nYlhxe3qNi+luY0nEVdZADnEbkhkSHlS7tNkDs3KuENe+hnTNFkLVMoLnx38gAX+3hibo5glgNidYnIwduOoLiF7RGJZxR+YVCbTh6tiqiERZey9KWuwrnskr5zPQJqb95eFngIf93dc3jlnrRTtHrJovD8Ch3E3uezBmaBw50Anx3faZCH+2t5nWn8H4GO9i2eK3HD+i73beVozcfkXh1YCG6NQtftPHz6VF1x4Zuq3+LrYLO2c9mxeoO2lumla78/tWQdwuN6YWuuozwddF1CHb3hN2hyWOlhYzKs6NCy3NrtvwAA/v6lNgAAAAAAwZ31+mYS/PnHK7qMpXg86wxC/O3rI5WzJKBsSi7Jrjf2qTc8at85qKLzW/XsVv+83OxV5x5++b6buAYkKto6NZYWyBTkh+2eDqeNl1nv4rXxxHmRtZx/M4d5WCfnuLK1udgIGKpcRbkfnZ498arpSulBSxP5Ub8Lq9Fgoj+tM9SL7n0y2oIxhKoMqQ/3AFcOuBZPN18pO0y2SUk+NjcmBDCEi3F+QbP4mdX2Qs+LlquFHLjWrILDWyKyBn+v8LSIacXRC5lVz9BgeIKEBkJjYZ+M/g8pCzjF4uqTfKVAAATxQ+x8GChAmtsmJbC2fPGdfbK6NEMSg8RKny9yurnPfy1Qdj8O/X5wKt4ZYaxAYmKNSEVuD1ZLgHjfaX9uD6az5pytj8gfzLekzo4T1IRM9uNSwYE+D+3by8pmmzngL3fJ8vplaTiSU9krs+fIPRMfOJC0T6B40TefTin0twWQpaLIdn/O/+Mahc0295PeyskMaJFT2zg/aQ1ggdN4eTvhFpHablZN9H6cD6zX1ghZy3lUhN1Yfu0xLnwM9/v9w2OJJwEEK7uzdObZR9LgzGqIQcpGNLzGRffH26O/lRlbbANa2XcN6oYl58qImJOgazmVyQmOvuyKgi2DTqa862CJOwij8FarsoXQRn4D6O06fMivBcQiTXpsnEjqnt79Dsl2Nw8YLPdIMGZY/fYqpTvbd3PhHlP1T31WMu9CVpfKJBq+aOlKAo/p5WoTxcaiukYvOwpx6RRCxRhJNt/PTDtisLxKdek7oHS4EP/g8/3J6xwmgAXaocdVqBmYUClQoHIWFzsbPujMXphljzwC+2wOiSJtdjKedItKrd5oLRhbDm70Gs3xiyLwXn4qX/FRmMdbjUBA54WD3cn8BXt6Ue9X4kk2FKD16XFjBHCxOIF6wysygkxaXNXqo6LR7r9jHlVzm5bz6LDti2aBPz//ePl0oiIl2CU3Z3+Hx4fcmkOj2S5jCxtt0KDcyqZtTu36+ExhfXisoVRv+B5fk6u7JBO5zmXihlHwtfEurPaeg7j9U9LEnNbNI7hksJcqpll5bdyFAAU+LmiEwn9UAb7798n2KeTkEeKXJcyKuFnJrIpfhtp7/EY1xS4qrPUvV3X2FfFEO8eKxtptTVfhnkco1HFSxGZwffzlzA5TSuAXvBcMQJdx9lbwrxeWvWXS5kfvCfjdAurmSvSGdjTUAktCCdDlHkv7GuxFV2+dEWlEfndM8M4Gj4cqsL/7jg4dVCDwYuYhTa43zez2N8FINQI3/olhw7pkd0IogLt5+F0LyJE+if8VtrHe2V/fFqthlUWZdUVc6d0dg5fZya+fndQ4f/Tbr9euiMSzGwei6deRpEVML20vCUpoRMa3eSqNVPJsFn+Pw8zUPb9as1KuVBG3JYk1z56d0GrjZFgRcr6kaBi/IqS0DF4d7JvNeHGiZg7tV7hXlOWMhGRqN1HMTWZXigxuSpPejyfYui2HJi/zAHiiIv31p+Jp6ZCyLhTlXbr2RnJpIKqfIoIoj5TjN92kJSJditwZ4C3hW8JIRAMT6g6LO1VVaeNHECr2PNNBlVQ6nI2krwp+bjEua6rGmzw5YLfRfqd/ET+W7C76rvTNQNcgjhV/ESHgT+wD2xxFDZjdP6sXpp7uXyscIQIa6o4PON5uX1Wu2X8VdZn4oxwp0h+fkd1PHZOL3aQ8mh6kU60CBqp3bk6NS3Msu0r6OBe2FmV5kRioe+0XGkhz5ieg4dV8hpK51TSFU8CMV3ePTMWFexNuZgWx/MnnhXurTO9tBOPCa3b1HFq52x3hzfRnu/Z5sPakROnSGac7LqEih0VkU2duKxtRqz+PmFudsXw7+wWf4ZHrQ5DGPmH0TPYUf1fIpEK4f11xzATeDaYMspP2nwCqGukmJkMwJClXn+G157S6lpHNoFML2IIMct7zRKQ0qIM+nfAgBqpo6d11OspsLEycmTw0WBDYvcUaj/5zYzsmiDP41YciDNV0ZmO4Vpml5LrF6rUGuaA0rIZJR8aDbqslZQJSxbgJiLuRUqduyViM7E5u63BwU5sXan03MqOPHIukVzHVBOdYXRqV/ceaStZaFJ6TUqL1FDdezJjnmiTOWf9DvtNRaTXr9v4TO8BvHs3HVYf4U7ReaBzP4oFEvPOFg4EbU3wA0Whlfqhx/hA0InAAhIx6pm3XE33hVL+NmsksbWyy/HPm4qrP35FOGNztomkIMIw9Jp7I4279F5L9vzdyU1/xUwq+o0oCli7c76bXOLBpbhPScz5vy5PmduE5l2ypIUPFhnTEoMFUcZGze89XI0WH4uLskCDuicfsjb/6Ri8L4qUJ43Fym0swOFB5dh2AaEmYtfiy014q0pPMMPv4O7ALDkqAytE4EA9pW517Y2YdNXmVlSO7URYNS/xzP9hsP4jGtc+8rOdx8L8nw1apVZ/UV2NikbGlfr7QjkjWijiVEWGTks5lWMJi36iMhvpW7KDuRR0HjlSn9AeftmirO9xsSlC4A/ZvIP4JVn8MFltjSnT4jiOLCey3/R1mPHW3WS4kAqvZGPEabtUQ2WmnmmTw1aGRb03fIIeuLiZtkr4uUArewSMRk8MwhMpV+o7x9lbWlI/VVA8w44r8BzK9DClW1qgxKndBjDqhFbeVF+noddPEdTu1BnODwz5ihglRio73eCV6SdMndl1TORkqb8lBD48c2Ai2Y15QZaFyXh9cnqyAiVjuFY2y3Fevv4QiAk9nM5tcTheYrOqbEP2eO7pmxfMzceruCpqsnbYFML+cuQSXepK4NMzZDRPVcFLqmKN2Q3bQi5EV2otiHIpTYfV3BFKuCGQbZ1xrSJnLZPY4eS9ozyLLOGEc8gRpfKLqV5jVoWwnXXvhmNNw+G6HMOCLn0bJtoImo9qpfdAjFVmohzGflJZKHPwx5H8t0PHN0byIZf00vs0PdREDumAOB+cqK67zfSeSCAX0OyaOj5ZmljogRqieeYXOcRqJfqKDbDjQgsZrFwWH/sJgtZSDjmS/Rms43PcPCEjNPfZgt0MRzGe/iOne4emVSeFKhpNqWq1llFROWzLFO2XEFvAk1Ks0bdE2SgGb3Wzal1deH2avnNSOznvse3/Iko2pcqcBTp0QjRsjko8PbGXMF6gy0O2zL6GuT1nw2Ng5ZgAbs9XSvUK8skI4mZTmdoEBNnBguAyg00R2haBVL9N615+dvl1FvioqlGOlG0lHW0gqbid22u9q+PfgZwDhsc0VNLb+/yJg7gMZrC7bpSNpG84Y+odVUZ1gIPbEFm0qpg0p7CEziHZve1A6B3YgoCnbTicupo0UDBufxGSg2zyhL0w1eTkVC18U0WuLGV3/nJnbGKpN0+ylM00rYuKCrXx7Zgar22vc/kJhRz1Xi5kdZDwO22QmqLymzKxBX+0bkYqi5wQZeuJNVTpqAbobwsSiF1I7iHnfDdNca5XH+wIuOREgKcf2P3U7YScAyLOkHEny36ClHtd76pzMTBdWVMxgwSI6M8hHVaVy7dKqmb7ChvwSEvjQWl2J5QbAsk7toQxk2Rxy24ETHJd+VfFPK2Tu7W7gxGZOwM55tMt4a3PnieFDayppTXur6z0XQ5JqbOEaMBSNsUWTpTDKiJRV1DJCRbyh/ZXSHQdIaxtkasUvSCWW8vwvD9IeQ7thR8RYcySkrtueu47alXV8ONdUoxMaz7vXILebBchjYm/QnefcUNjuYtiHoSQLvO59wyG8StSnOvyxfRGBs1CTEqw0LKY1AO/+fWv9fl3b7iYb0hsRoshiw/oxYEHFYDz2X6hhhJvpGXTA3OPwefRsWER3TGhelztyFU9SkL7rdWtanC9kdNp7ygkCDNCdLU8BMrJAIS3cwQ1IUdbLXON8q3phhxuMdWLW6wmWTDJ5LC/Pp0HRt9Sf0vM7Q4/domEmgLlJD9Qr/Osn6QRiMPqu3LooxI667W5aeklkapjkkZV/pPD3dieyWXGVAvc0OSs8e9by6LQBfTWcEYGSfYs4MGRS8Vqgn55o3OGh8Txb/Njf2QAILR1jpKO1fRzKp7f669L4nNwJ9uwOkVC0tqxpTWMapVyLD53MLiUp/dht0h2iZG2QynlwS6J+Z0HNXE1VMl1r3w5zvjb7kNFkpc6H9SK0zgAovDrER7r/V9Myg+kmWW2OTQ2/n0p5D5tYYzhFmNhnaxcLe3z9yBpsBydVOEh9oPpAL2BKcmLVNT6t86Yr5IUJoCdJMDl0T94wtMZJLKiiAYTiNgwMKE3Zp8fXp61GJ6gf6TlWTSmDYf29rFwG6YoRtJjfSP4Ao+tVS2mV99ZvKJZ+Xgcs6cjSfgCIbVZmMnr3kBd/BozK0gU84GMqQq4u+XBJpyrDQ398eZ4PkenelDWt6KXY/8nVvpYWnx3jC8tm3v9f2fXTV/n5r4n5gmFjvFNMfVxYA5PufktUMYgr6cw0pynvDjXgiV24Ovj+aGTSl0oJ7xzNhD08Zzh535g9RQZuo0Kwu7H7NAsoCM3Ff2IVKZNZKMvMSKHm4bBW2ecvci+d1n3ORcQr7sVdIPCOAeSNXhjBE3qADccBCyunwxMvlNCuENBAf8toMA1/eVWNe2Y5TfxIgg3IRkAKnibxv7GAq7/lfz0H4T17v8P8gNgt3iCL8U5wArU2lV/wd+StiKnnlLtH2E+9STJhA4+SoV/RdCHRG9JjExJGKx/Q/57WLColtoAFhQYrAklyNtY38VTbTFfmcalKuStr/glw2Ty57YB1fFZL7csNUuEbl09OFVTrnzudA4POIydpBfSNxF7z9M8Oph9iSbPGKcbTS6VmiURfeRE0jCVLuUBRlRRgIa6KsQp+m16N6OFFMDk5udDep03m/imh7VpMpLD1+K7/ruZA5fnOP/Ig3G09a5xOKWHneJ9Pa/P1Iswg1+JUAW3lOWGkqDRNrldsads5+8vRZ1di2OuL8NLUZu7VYTWlHFwAhzpU9tr7azicunPktmUcPlteDcjH5YYOKnRWIp1EFIJnNjCoaLttKMPpsgLR6+vT4cQ5eyIM5PGYAWocNGGbcWDmh+AC47gvrgLK6sR2LfrsN1QadRFK+oPBBLWkuMNy/TXebya/0QUA3NW9jGw2eKMWufTh17vin18RLP2v3ejNalh5TCQLegKWZzZNJPwofnsLazfjxp0vUIoVrZ5qFC5NvLCsIymLK+tm9TpKQQM9gdIqPtTzMnX2QsYq5gvCgJvjkbB+MpI45TrQ7KdPqex72EN9f2iCmCHqKqvU8Ot2hKNtvquuvjUiQ1X0ntLAAxzTKAUbAWRfzlJs2rvDXATtvQ7B3QFHZOVlL11xzBbVBxInpK5qlNS0FhHmVO/8zhXH4fyOkcNgXt0OJl5n9sH8fSCCUG38WNUeuDPdClHT8GSX7rratjBLNH5WhAOIXfymWOpImfBoS08vnGRjTcTIhGgVyX/9ZhSmkgdFeOQRvPoR9YLZJ8K7lNzs76IMaFRtzi4kaD35Kjc4I/OtbskKaL5z19Gnj0m3T+ur3Pnsm3I4OJr3vXOqedGmr/CQQ21HPNrSGggQV9Fo0FLXLDKXB7vDNNkJSGhgfPZjVq7QfTVJwFUu0WRHhD/ItSvdIoYuXTzGV0d6//gpYMs12Vf1JFCmHS6/krW//XEQlF0DrZPLm/dLB+7ZvCLUMB70vXc0kwUN9hqifPP84vcABxXFY1v6t9/0/XLm0n1mTFH93ze9JqV9GlXrfZcJcrRDsoRztpKpUfhebCcRxLGcyWR0DNSmTwCYsx1UcT4Y8ut/pZyWKTxlndTxAQBB/9rWh4f7n93LSlyBwBFwAAAA","wB":"data:image/webp;base64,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","wN":"data:image/webp;base64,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","wR":"data:image/webp;base64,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","wP":"data:image/webp;base64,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"}};

;
/* Board and pieces: one look for every board on the site, picked once and kept on this device. Shared by TimeSkipChess and
   Chess Atlas (the Atlas copies this file, like gicons.js). The board and the pieces are chosen apart, so any set goes on
   any board. Boards: Tan (the tournament board, the default), Blue marble (made here, in this browser), Cream & slate (from
   CasualHero's piece sheets), Crimson (crimson and charcoal squares ruled in gold lines, made here). Pieces: Staunton (the site's own), Classic (cburnett, by Colin M.L. Burnett,
   GPL-2.0+ / CC BY-SA 3.0), Icy (Classic in frosted blue and slate), Gold marble and Ruby (made by CasualHero, piecesets.js).
   The old looks (tournament, classic, marble, goldmarble, ruby) still name a board and a set together.
   A site hands over its live piece map with bind(map): the map's entries are swapped in place, so every place that reads
   it (and redraws after on()) shows the new set. Canvas boards paint with paint()/paintSq(); square elements read the CSS
   variables --sq-l, --sq-d and --sq-tex (a picture of the whole board, positioned per square from --f and --r). */
window.TSC_SKIN=(function(){
 const KEY='tsc_board_look',CB=window.TSC_CBURNETT||{},L0='#f0d9b5',D0='#b58863';
 const BOARDS=[
  {id:'tan',name:'Tan',note:'Tournament',l:L0,d:D0},
  {id:'blue',name:'Blue marble',note:'Made in your browser',l:'#dfe8ee',d:'#7f9db6',marble:true},
  {id:'slate',name:'Cream & slate',note:'Made for the new sets',l:'#ead3a9',d:'#55514b'},
  {id:'crimson',name:'Crimson',note:'Ruled in gold',l:'#d2314d',d:'#303030',grid:'#efe380'}];
 const PIECES=[   // Classic is the first visit's set (saved='classic' below)
  {id:'own',name:'Staunton',note:'The site’s own'},
  {id:'classic',name:'Classic',note:'Flat and crisp'},
  {id:'frost',name:'Icy',note:'Frosted blue'},
  {id:'marble',name:'Gold marble',note:'By CasualHero'},
  {id:'ruby',name:'Ruby',note:'By CasualHero'}];
 // the old looks: a board and a set together (kept so a saved choice and a link still mean the same)
 const LOOKS={tournament:['tan','own'],classic:['tan','classic'],marble:['blue','frost'],goldmarble:['slate','marble'],ruby:['slate','ruby']};
 const idOf=(b,p)=>Object.keys(LOOKS).find(k=>LOOKS[k][0]===b&&LOOKS[k][1]===p)||b+'/'+p;
 const parse=id=>{const v=LOOKS[id]||String(id||'').split('/');return [BOARDS.find(x=>x.id===v[0])||BOARDS[0],PIECES.find(x=>x.id===v[1])||PIECES[0]];};
 // the classic set in icy colours: white pieces frosted glass, black pieces slate, outlines deep blue
 const frost={};for(const k in CB){let s=atob(CB[k].split(',')[1]);
  s=k[0]==='w'?s.replace(/#fff\b/gi,'#f3f8fb').replace(/#000\b/gi,'#22384b'):s.replace(/stroke="#000"/gi,'stroke="#243a4d"').replace(/#000\b/gi,'#4d6984').replace(/#(fff|ececec)\b/gi,'#d3e1ec').replace('<svg ','<svg fill="#4d6984" ');
  frost[k]='data:image/svg+xml;base64,'+btoa(s);}
 const PS=window.TSC_PIECESETS||{},SETS={classic:CB,frost,marble:PS.marble,ruby:PS.ruby};
 let live=null,own=null,cur=null,tex=null,mtex=null,gtex=null;const fns=[];
 /* The marble: smooth value noise, twisted into veins (sin of a turbulent field), on a light and a dark ground. Made once,
    when the look is first chosen, as one picture of the whole board so the veins run on across the squares. */
 function marble(look){const N=768,c=document.createElement('canvas');c.width=c.height=N;const x=c.getContext('2d'),im=x.createImageData(N,N),D=im.data;
  const G=64,rnd=new Float32Array((G+1)*(G+1));let s=20261206;for(let i=0;i<rnd.length;i++){s=(s*1103515245+12345)&0x7fffffff;rnd[i]=s/0x7fffffff;}
  const sm=t=>t*t*(3-2*t),nz=(u,v)=>{u=((u%G)+G)%G;v=((v%G)+G)%G;const i=u|0,j=v|0,fu=sm(u-i),fv=sm(v-j),a=rnd[j*(G+1)+i],b=rnd[j*(G+1)+i+1],c2=rnd[(j+1)*(G+1)+i],d=rnd[(j+1)*(G+1)+i+1];return a+(b-a)*fu+(c2-a)*fv+(a-b-c2+d)*fu*fv;};
  const turb=(u,v)=>{let t=0,a=1,f=1;for(let o=0;o<5;o++){t+=a*nz(u*f,v*f);a*=.5;f*=2;}return t/1.94;};
  const hex=h=>[1,3,5].map(i=>parseInt(h.slice(i,i+2),16)),Lc=hex(look.l),Dc=hex(look.d),Q=N/8;
  for(let y=0;y<N;y++)for(let X=0;X<N;X++){const u=X/N*4,v=y/N*4,t=turb(u,v),vein=Math.abs(Math.sin((u*1.1+v*.7+t*4.2)*Math.PI)),
   w=Math.pow(1-vein,16)*.42+Math.pow(1-vein,70)*.3,cloud=(turb(u*.7+9,v*.7+3)-.5)*.16,dark=((X/Q|0)+(y/Q|0))%2===1,base=dark?Dc:Lc,
   k=(y*N+X)*4,tone=dark?-38:-52;
   for(let ch=0;ch<3;ch++)D[k+ch]=Math.max(0,Math.min(255,base[ch]*(1+cloud)+tone*w*(ch===2?.6:1)));D[k+3]=255;}
  x.putImageData(im,0,0);return c;}
 // the gold-ruled board: the squares with a fine line on every edge, one picture of the whole board like the marble
 function ruled(look){const N=768,Q=N/8,c=document.createElement('canvas');c.width=c.height=N;const x=c.getContext('2d');
  for(let r=0;r<8;r++)for(let f=0;f<8;f++){x.fillStyle=(r+f)%2?look.d:look.l;x.fillRect(f*Q,r*Q,Q,Q);}
  x.strokeStyle=look.grid;x.lineWidth=N/320;x.beginPath();for(let i=0;i<=8;i++){const v=Math.min(N-x.lineWidth/2,Math.max(x.lineWidth/2,i*Q));x.moveTo(v,0);x.lineTo(v,N);x.moveTo(0,v);x.lineTo(N,v);}x.stroke();return c;}
 const texOf=b=>b.marble?(mtex||(mtex=marble(b))):b.grid?(gtex||(gtex=ruled(b))):null;
 function apply(id){const [b,p]=parse(id);cur={id:idOf(b.id,p.id),board:b.id,pieces:p.id,l:b.l,d:b.d};tex=texOf(b);
  if(live&&own){const src=p.id==='own'?own:SETS[p.id];for(const k in own)live[k]=src&&src[k]||own[k];}
  const r=document.documentElement.style;r.setProperty('--sq-l',cur.l);r.setProperty('--sq-d',cur.d);r.setProperty('--sq-tex',tex?'url('+tex.toDataURL('image/jpeg',.9)+')':'none');
  document.documentElement.dataset.look=cur.id;}
 const S={
  boards:BOARDS,pieces:PIECES,looks:LOOKS,
  get id(){return cur.id;},get board(){return cur.board;},get pieceSet(){return cur.pieces;},get l(){return cur.l;},get d(){return cur.d;},
  // the site's piece map (code -> image URL); its first contents are the site's own set
  bind(map){live=map;own=Object.assign({},map);apply(cur.id);return S;},
  on(fn){fns.push(fn);},
  // a look (an old look's id, or board/pieces), a board, or a set; the other half stays as it is
  set(id){apply(id);try{localStorage.setItem(KEY,cur.id);}catch(e){}for(const f of fns)try{f(cur.id);}catch(e){console.error(e);}},
  setBoard(b){S.set(b+'/'+cur.pieces);},setPieces(p){S.set(cur.board+'/'+p);},
  // a whole board, X,Y top-left, B wide; the colour order is the same either way up, so flipping needs nothing
  paint(x,X,Y,B){if(tex)x.drawImage(tex,0,0,tex.width,tex.height,X,Y,B,B);else for(let r=0;r<8;r++)for(let f=0;f<8;f++){x.fillStyle=(r+f)%2?cur.d:cur.l;x.fillRect(X+f*B/8,Y+r*B/8,B/8+.5,B/8+.5);}},
  // one square: f,r counted from the top-left square as drawn (0..7), at X,Y, q wide
  paintSq(x,f,r,X,Y,q){if(tex){const t=tex.width/8;x.drawImage(tex,f*t,r*t,t,t,X,Y,q,q);}else{x.fillStyle=(r+f)%2?cur.d:cur.l;x.fillRect(X,Y,q,q);}},
  // a small preview: a corner of the board with a few pieces, for the picker
  preview(bid,pid,n){const b=BOARDS.find(x=>x.id===bid),c=document.createElement('canvas');c.width=c.height=n;const x=c.getContext('2d'),q=n/4,t=texOf(b);
   for(let r=0;r<4;r++)for(let f=0;f<4;f++){if(t){const s=t.width/8;x.drawImage(t,(f+2)*s,(r+2)*s,s,s,f*q,r*q,q,q);}else{x.fillStyle=(r+f)%2?b.d:b.l;x.fillRect(f*q,r*q,q,q);}}
   const set=pid==='own'?own:SETS[pid],pcs=[['bN',1,0],['bP',2,1],['wP',1,2],['wB',2,3]];
   if(set)for(const[k,f,r]of pcs){const i=new Image();i.onload=()=>x.drawImage(i,f*q,r*q,q,q);i.src=set[k];}
   return c;},
  // the picker: the boards, then the piece sets, each shown with the other half as chosen; opened from a site's own button
  open(){let d=document.getElementById('skinDlg');
   if(!d){d=document.createElement('dialog');d.id='skinDlg';d.setAttribute('aria-labelledby','skinT');
    d.innerHTML='<div class="sk-dlg"><button type="button" class="sk-x" aria-label="Close">&times;</button><h2 id="skinT" tabindex="-1">Board and pieces</h2><p class="sk-n">Every board on the site uses them. Any set goes on any board. Kept on this device.</p>'+
     '<h3 id="skB">Board</h3><div class="sk-l sk-b" role="radiogroup" aria-labelledby="skB"></div><h3 id="skP">Pieces</h3><div class="sk-l sk-p" role="radiogroup" aria-labelledby="skP"></div></div>';
    const st=document.createElement('style');st.textContent='#skinDlg{border:1px solid var(--line,#3a4048);border-radius:14px;padding:0;background:var(--panel,#161b20);color:var(--text,#e6e6e3);max-width:min(600px,94vw)}#skinDlg::backdrop{background:#0006}'+
     '.sk-dlg{padding:20px 22px 22px;position:relative}.sk-dlg h2{margin:0 0 4px;font:800 18px system-ui;outline:none}.sk-dlg h3{margin:14px 0 8px;font:700 11px system-ui;letter-spacing:.14em;text-transform:uppercase;opacity:.7}.sk-n{margin:0 0 4px;font-size:13px;opacity:.75}.sk-x{position:absolute;right:12px;top:10px;border:0;background:none;font-size:22px;color:inherit;opacity:.7;cursor:pointer}'+
     '.sk-l{display:grid;grid-template-columns:repeat(5,1fr);gap:8px}.sk-l button{appearance:none;border:2px solid transparent;border-radius:10px;padding:5px 5px 7px;background:none;color:inherit;cursor:pointer;font:inherit;text-align:center;transition:border-color .12s}'+
     '.sk-l button:hover{border-color:#8888}.sk-l button[aria-checked=true]{border-color:var(--accent,#e8b34a)}.sk-l canvas{width:100%;aspect-ratio:1;border-radius:6px;display:block;margin-bottom:5px}.sk-l b{display:block;font-size:13px}.sk-l small{display:block;font-size:11px;opacity:.65;line-height:1.25}'+
     '@media(max-width:520px){.sk-l{grid-template-columns:repeat(3,1fr);gap:6px}.sk-l small{display:none}}';
    document.head.appendChild(st);document.body.appendChild(d);
    d.addEventListener('click',e=>{if(e.target===d||e.target.closest('.sk-x'))return d.close();const b=e.target.closest('[data-board],[data-pieces]');if(!b)return;
     if(b.dataset.board)S.setBoard(b.dataset.board);else S.setPieces(b.dataset.pieces);fill();});}
   function tile(box,attr,it,bid,pid){const b=document.createElement('button');b.type='button';b.dataset[attr]=it.id;b.setAttribute('role','radio');b.setAttribute('aria-checked',String(attr==='board'?cur.board===it.id:cur.pieces===it.id));
    b.appendChild(S.preview(bid,pid,128));b.insertAdjacentHTML('beforeend','<b>'+it.name+'</b><small>'+it.note+'</small>');box.appendChild(b);}
   // each tile shows its choice with the other half as it stands, so the previews change with every pick
   function fill(){const B=d.querySelector('.sk-b'),P=d.querySelector('.sk-p');B.textContent='';P.textContent='';
    for(const b of BOARDS)tile(B,'board',b,b.id,cur.pieces);for(const p of PIECES)tile(P,'pieces',p,cur.board,p.id);}
   fill();d.showModal();d.querySelector('#skinT').focus();}
 };
 // Classic became the default on 2026-12-10: a Staunton look kept from before then is moved to Classic once (a choice made
 // after that, Staunton included, stays)
 let saved='classic';try{saved=localStorage.getItem(KEY)||saved;if(!localStorage.getItem(KEY+'_v2')){if(saved==='tournament')saved='classic';localStorage.setItem(KEY,saved);localStorage.setItem(KEY+'_v2','1');}}catch(e){}
 apply(saved);
 return S;})();

/* Menus, shared by both sites: a button with data-dd="id" opens the list with that id under it (.dd, hidden until then).
   One menu is open at a time; a click on an item runs it and closes the menu, a click outside or Escape closes it, and the
   arrow keys move through it. A menu marked data-keep stays open while you use it (switches and sliders). Icon-only
   buttons put in a menu get their name written beside the icon, from their aria-label or title. */
(function(){
 const st=document.createElement('style');
 st.textContent='.ddw{position:relative;display:inline-flex}'+
  '.dd{position:absolute;top:calc(100% + 6px);right:0;z-index:60;min-width:220px;display:flex;flex-direction:column;gap:1px;padding:6px;'+
   'background:var(--panel2,var(--panel));border:1px solid var(--line2,var(--line));border-radius:12px;box-shadow:0 16px 44px #0009;animation:ddIn .12s ease-out}'+
  '.dd[hidden]{display:none!important}.dd.left{right:auto;left:0}'+
  '.dd>button,.dd>a,.dd>label{appearance:none;display:flex!important;align-items:center;gap:10px;width:100%;box-sizing:border-box;margin:0!important;padding:8px 10px!important;'+
   'border:0!important;border-radius:8px!important;background:none!important;box-shadow:none!important;color:var(--text)!important;font:500 13.5px "Segoe UI",system-ui,sans-serif!important;'+
   'text-align:left;text-decoration:none;cursor:pointer;white-space:nowrap;min-height:0!important;height:auto!important}'+
  '.dd>button:hover,.dd>a:hover,.dd>button:focus-visible,.dd>a:focus-visible{background:color-mix(in srgb,var(--text) 9%,transparent)!important;outline:none}'+
  '.dd>button[aria-pressed=true]::after{content:"\\2713";margin-left:auto;color:var(--accent)}'+
  '.dd>button[data-short]{font-size:0!important;gap:0!important}.dd>button[data-short] .ddl{font-size:13.5px}.dd>button>span:not(.chev),.dd>a>span{display:inline!important}.dd .dot{position:static!important;margin-left:auto}'+
  '.dd>button svg{flex:none;width:16px;height:16px}.dd .ddsep{height:1px;margin:5px 4px;background:var(--line)}'+
  '.dd .ddh{padding:6px 10px 4px;font:600 10.5px "Segoe UI",system-ui,sans-serif;letter-spacing:.08em;text-transform:uppercase;color:var(--muted)}'+
  '[data-dd] .chev{display:inline-block;margin-left:6px;opacity:.7;font-size:.8em;transition:transform .12s}[data-dd][aria-expanded=true] .chev{transform:rotate(180deg)}'+
  '@keyframes ddIn{from{opacity:0;transform:translateY(-4px)}}@media(prefers-reduced-motion:reduce){.dd{animation:none}}';
 document.head.appendChild(st);
 const trig=d=>document.querySelector('[data-dd="'+d.id+'"]');
 const close=d=>{if(d.hidden)return;d.hidden=true;const b=trig(d);if(b)b.setAttribute('aria-expanded','false');};
 const items=d=>[...d.querySelectorAll('button,a[href],input,select')].filter(x=>!x.disabled&&!x.hidden&&x.offsetParent);
 const label=d=>{for(const b of d.querySelectorAll(':scope>button,:scope>a')){if(b.querySelector('.ddl'))continue;
   const vis=[...b.childNodes].some(n=>n.nodeType===3?n.textContent.trim():n.nodeType===1&&!/^(svg|img|i)$/i.test(n.tagName)&&n.textContent.trim()&&getComputedStyle(n).display!=='none');
   const short=vis&&b.textContent.trim().length<=3&&(b.getAttribute('aria-label')||b.title);   // "?" or "Fit": a bar's shorthand, spelled out in a menu
   if(short)b.dataset.short='';
   if(!vis||short){const s=document.createElement('span');s.className='ddl';s.textContent=(b.getAttribute('aria-label')||b.title||'').replace(/\s*\(.*\)$/,'');b.appendChild(s);}}};
 document.addEventListener('click',e=>{const path=e.composedPath(),up=sel=>path.find(n=>n.matches&&n.matches(sel));   // the path as it was when clicked: an item may redraw itself first
  const b=up('[data-dd]'),inDd=up('.dd');
  for(const d of document.querySelectorAll('.dd:not([hidden])')){if(b&&b.dataset.dd===d.id)continue;
   if(d!==inDd||(up('button,a')&&!d.hasAttribute('data-keep')))close(d);}
  if(b){const d=document.getElementById(b.dataset.dd);if(!d)return;if(!d.hidden){close(d);return;}
   label(d);d.hidden=false;b.setAttribute('aria-expanded','true');if(e.detail===0){const f=items(d)[0];if(f)f.focus({preventScroll:true});}}});
 document.addEventListener('keydown',e=>{const d=[...document.querySelectorAll('.dd:not([hidden])')].pop();if(!d)return;
  if(e.key==='Escape'){close(d);const b=trig(d);if(b)b.focus();e.preventDefault();e.stopPropagation();return;}
  if(e.key==='ArrowDown'||e.key==='ArrowUp'){const l=items(d),i=l.indexOf(document.activeElement);if(!l.length)return;e.preventDefault();
   l[(i+(e.key==='ArrowDown'?1:-1)+l.length)%l.length].focus();}},true);
 window.TSC_DD={close:id=>{const d=document.getElementById(id);if(d)close(d);},closeAll:()=>document.querySelectorAll('.dd:not([hidden])').forEach(close)};
})();

/* Aurora, shared by both sites (dark only): green pools drifting over black, very slowly, behind the page. It is one fixed layer of soft
   colour pools that turns once every four minutes. Only the finished layer turns (a transform), so the page never redraws
   for it, with or without a graphics card. Still for anyone who asks for less motion, and paused while the tab is hidden. */
(function(){
 // each pool fades on a bell curve (no rim, no peak) and the pools overlap widely, so they melt into one another
 const pool=([x,y,rgb,r])=>'radial-gradient('+r+'% '+r+'% at '+x+'% '+y+'%,'+[1,.91,.7,.45,.24,.1,.04,0].map((a,i)=>'rgba('+rgb+','+a+') '+Math.min(100,i*15)+'%').join()+')';
 const st=document.createElement('style');
 st.textContent='html.aurora body::before{content:"";position:fixed;left:50%;top:50%;width:150vmax;height:150vmax;margin:-75vmax 0 0 -75vmax;z-index:-1;pointer-events:none;opacity:.05;'+
  'background:'+[[30,32,'31,157,92',48],[72,60,'15,107,62',52],[40,76,'31,157,92',40]].map(pool).join()+';'+
  'will-change:transform;animation:aurora 240s linear infinite}'+
  'html.aurora body::after{content:"";position:fixed;inset:0;z-index:-1;pointer-events:none;opacity:.05;background:url("data:image/svg+xml,%3Csvg xmlns=%22http://www.w3.org/2000/svg%22 width=%22180%22 height=%22180%22%3E%3Cfilter id=%22n%22%3E%3CfeTurbulence type=%22fractalNoise%22 baseFrequency=%22.85%22 numOctaves=%222%22 stitchTiles=%22stitch%22/%3E%3CfeColorMatrix values=%220 0 0 0 .5 0 0 0 0 .5 0 0 0 0 .5 0 0 0 1.4 -.4%22/%3E%3C/filter%3E%3Crect width=%22100%25%22 height=%22100%25%22 filter=%22url(%23n)%22/%3E%3C/svg%3E") 0 0/180px 180px}'+   // a still grain over the colour: dark gradients band into visible steps, the grain blends them
  '@keyframes aurora{to{transform:rotate(1turn)}}@media(prefers-reduced-motion:reduce){html.aurora body::before{animation:none}}'+
  'html.aurora.hid body::before{animation-play-state:paused}'+
  'html.aurora{background:var(--bg,#0b0c0e)}html.aurora body{background:transparent!important}';   // the page black sits under the colour, the body above it is see-through
 document.head.appendChild(st);
 const on=()=>{const h=document.documentElement,dark=h.classList.contains('dark')||!document.getElementById('tTheme');h.classList.toggle('aurora',dark);};   // the Atlas has a light theme (its tTheme switch); TimeSkipChess is always dark
 on();document.addEventListener('DOMContentLoaded',on);new MutationObserver(on).observe(document.documentElement,{attributes:true,attributeFilter:['class','data-theme']});
 document.addEventListener('visibilitychange',()=>document.documentElement.classList.toggle('hid',document.hidden));
})();


;
/* Move-grade icons in the classic game-review style: a white symbol on a coloured circle. Drawn as our own vector
   shapes so they look identical in the page (SVG) and on the canvas boards. */
const TSC_GI=(function(){
 'use strict';
 const COL={win:'#81b64c',mated:'#e0322b',flag:'#e0322b',resign:'#e0322b',draw:'#8a8f96',brilliant:'#26c2a3',great:'#749bbf',best:'#81b64c',excellent:'#81b64c',good:'#95b776',book:'#d5a47d',inaccuracy:'#f7c631',mistake:'#ffa459',miss:'#ff7769',blunder:'#fa412d'};
 const STAR='M10 3.2l2.05 4.3 4.7.6-3.45 3.25.88 4.65L10 13.75 5.82 16l.88-4.65L3.25 8.1l4.7-.6z';
 const THUMB='M3.4 9.4h2.5v6.8H3.4z M7 16.2V9.4l2.6-5.1c1 0 1.9.9 1.7 2.1l-.4 2.4h4c1.1 0 1.8 1 1.5 2l-1.2 4.2c-.2.7-.9 1.2-1.6 1.2z';
 const BOOK='M3 5.3c2.4-.9 4.8-.7 7 .8 2.2-1.5 4.6-1.7 7-.8v10c-2.4-.9-4.8-.7-7 .8-2.2-1.5-4.6-1.7-7-.8z';
 const G={brilliant:{t:'!!'},great:{t:'!'},best:{f:STAR},excellent:{f:THUMB},good:{s:'M5 10.4l3.1 3.1 6.9-7'},book:{f:BOOK,line:'M10 6.4v9.4'},
  inaccuracy:{t:'?!'},mistake:{t:'?'},miss:{s:'M6.2 6.2l7.6 7.6M13.8 6.2l-7.6 7.6'},blunder:{t:'??'},
  // end of game, on the kings: crown for the winner; # (checkmate), clock (time) or flag (resigned) for the loser; ½ for a draw
  win:{f:'M4.2 14.2h11.6l1.1-7.4-3.7 2.9L10 4.6 6.8 9.7 3.1 6.8z M4.4 15.3h11.2v1.6H4.4z'},mated:{t:'#'},draw:{t:'½'},
  flag:{s:'M10 4.2a5.8 5.8 0 1 1-.01 0zM10 6.8v3.4l2.3 1.5',sw:1.8},resign:{f:'M6.6 4.2h8.2l-2 3 2 3H6.6z',s:'M5.6 3.6v13',sw:1.8}};
 function svg(c,cls){const g=G[c],col=COL[c];if(!g)return '';
  let inner='<circle cx="10" cy="10" r="10" fill="'+col+'"/>';
  if(g.t)inner+='<text x="10" y="'+(g.t.length>1?14:14.6)+'" text-anchor="middle" font-family="Segoe UI,system-ui,sans-serif" font-weight="800" font-size="'+(g.t.length>1?10.5:13)+'" letter-spacing="'+(g.t.length>1?'-0.6':'0')+'" fill="#fff">'+g.t+'</text>';
  if(g.f)inner+='<path d="'+g.f+'" fill="#fff"/>';
  if(g.line)inner+='<path d="'+g.line+'" stroke="'+col+'" stroke-width="1.3" fill="none"/>';
  if(g.s)inner+='<path d="'+g.s+'" stroke="#fff" stroke-width="'+(g.sw||2.6)+'" stroke-linecap="round" stroke-linejoin="round" fill="none"/>';
  return '<svg class="gi'+(cls?' '+cls:'')+'" viewBox="0 0 20 20" aria-hidden="true" focusable="false">'+inner+'</svg>';}
 // Canvas version: circle of radius r centred on (cx, cy).
 function draw(ctx,c,cx,cy,r){const g=G[c];if(!g)return;ctx.save();
  ctx.beginPath();ctx.arc(cx,cy,r,0,6.2832);ctx.fillStyle=COL[c];ctx.fill();
  ctx.translate(cx-r,cy-r);ctx.scale(r/10,r/10);
  if(g.t){ctx.fillStyle='#fff';ctx.font='800 '+(g.t.length>1?10.5:13)+'px "Segoe UI",system-ui,sans-serif';ctx.textAlign='center';ctx.textBaseline='alphabetic';ctx.fillText(g.t,10,g.t.length>1?14:14.6);}
  if(g.f){ctx.fillStyle='#fff';ctx.fill(new Path2D(g.f));}
  if(g.line){ctx.strokeStyle=COL[c];ctx.lineWidth=1.3;ctx.stroke(new Path2D(g.line));}
  if(g.s){ctx.strokeStyle='#fff';ctx.lineWidth=g.sw||2.6;ctx.lineCap='round';ctx.lineJoin='round';ctx.stroke(new Path2D(g.s));}
  ctx.restore();}
 // Square fills: a Brilliant move's square turns teal, a checkmated king's square the same treatment in red,
 // and on a draw (stalemate, repetition...) both kings' squares in grey.
 const SQ={brilliant:'#2bbfa1',mated:'#d8342c',draw:'#8a8f96'};
 return {COL,SQ,svg,draw};
})();

;
/* The grading rules, shared: TimeSkipChess's board (app.js) and TimeSkipChess for Discord (its grade.js, through the
   site.js bundle) both use this one file, so a move gets the same grade and a game the same accuracy everywhere.
   Pure rules only: the searches themselves stay with each page's own Stockfish. Needs Chess (vendor/chess.js). */
const TSC_GRADE=(function(){
'use strict';
// how deep a review searches. Checked against Lichess's server analysis and native Stockfish 19 at depth 22 on real
// games: depth 12 left accuracy 3 points off on average (7 at worst) and missed tactics; 16 is within about 1.
const REV_D=16;
/* A few sharp middlegames make a depth-16 search explode (one took 3.5 minutes in the browser, against 1-3 seconds for
   a normal position). A node limit stops those, and unlike a time limit it gives the same answer every time on any
   machine: the engine stops at whichever comes first, depth or nodes. The checks of close calls (depth 17) get the same. */
const REV_NODES=6e6,REV_GO='depth '+REV_D+' nodes '+REV_NODES,CONF_D=17,CONF_GO='depth '+CONF_D+' nodes '+(REV_NODES*2);
// winning chances (0-100) for the side to move, from a Stockfish line (Lichess's curve)
const WIN=l=>l.type==='mate'?(l.val>0?100:0):50+50*(2/(1+Math.exp(-.00368208*l.val))-1);
// big scores squashed so +30 and +40 are not 10 pawns apart in a decided game
function squash(v){const a=Math.abs(v),c=Math.min(a,1500)+Math.max(0,Math.min(a,9000)-1500)*0.25;return v<0?-c:c;}
/* Forced mates: a slower mate (or, for the side being mated, a sooner one) costs 1 move Excellent, 2-3 Good, more
   Inaccuracy; letting a mate go while still 15 pawns up is an Inaccuracy. */
function mateClass(B,P){const k=x=>x===1?'excellent':x<=3?'good':'inaccuracy';
 if(B.m!=null&&B.m>0){if(P.m!=null&&P.m>B.m)return k(P.m-B.m);if(P.m==null&&P.cp>=1500)return 'inaccuracy';return null;}
 if(B.m!=null&&B.m<0&&P.m!=null&&P.m<0&&P.m>B.m)return k(P.m-B.m);
 return null;}
// the grade from the drop in winning chances (Chess.com's bands: 2, 5, 10, 20)
const byDrop=d=>d<=0.5?'best':d<=2?'excellent':d<=5?'good':d<=10?'inaccuracy':d<=20?'mistake':'blunder';
/* In a decided game the winning-chances curve is flat (hanging the queen at -9 is "3% to 0%"), so the pawns thrown away
   count too (2.5 pawns or more is a mistake), capped at mistake since the result does not change. Under 2 pawns is search
   noise at those scores: a +16 that comes back as +14 is not an inaccuracy. */
const decidedDrop=(rawDrop,cpLoss,decided)=>decided&&cpLoss>=2?Math.max(rawDrop,Math.min(19.5,cpLoss*4)):rawDrop;
// Great: the only good move (20+ points better than the second best), in a game that is still open, and not a return to
// a position already seen
/* Miss: a mistake or blunder that answers the opponent's mistake or blunder without punishing it, while the mover had
   the better of it (60%+ with the best move), as Chess.com counts it. A move's grade on the board, in a review and on
   the Future Sight cards all go through this one rule, so a move never shows Blunder in one place and Miss in another.
   prev: the grade of the move before it (null when there is none). */
const missOf=(cls,wBest,prev)=>(cls==='mistake'||cls==='blunder')&&wBest>=60&&(prev==='mistake'||prev==='blunder'||prev==='miss')?'miss':cls;
/* Book from master games: a move is theory when masters play it as a real choice there, in 20 or more games and in at
   least 5% of the master games from that position. A rare sideline that happens to reach 20 games is graded like any
   other move, so a review is not a wall of Book. Used by TimeSkipChess's board and Future Sight cards and by Chess
   Atlas's move grades. moves: [[uci, games], ...] for the position; returns the move's games, or 0 when not Book. */
const BOOK_GAMES=20,BOOK_SHARE=0.05;
function masterBookOf(moves,u){let all=0,me=0;for(const [x,g] of moves){all+=g;if(x===u)me=g;}return me>=BOOK_GAMES&&me>=all*BOOK_SHARE?me:0;}
const isGreat=(isBest,gap,wBest,over,rep)=>isBest&&gap>=20&&wBest>=15&&wBest<=92&&!over&&!rep;

/* Threefold repetition. key: board, side to move, castling and en passant (chess.js keeps the en passant square only
   when a capture is possible, as the rules and Lichess do). Times the position after move u came up before, given the
   positions before each move up to and including the one u is played from (0: new; 2: this is the third time, a draw). */
const key=f=>f.split(' ').slice(0,4).join(' ');
function repeats(fensUpTo,u){if(!fensUpTo||!fensUpTo.length)return 0;const before=fensUpTo[fensUpTo.length-1],q=Chess.Pos.fromFEN(before),m=Chess.findMove(q,u);if(!m)return 0;q.make(m);
 const k=key(q.toFEN());let n=0;for(const f of fensUpTo)if(key(f)===k)n++;return n;}

/* Endgame tablebase: seven pieces or fewer, the Lichess tablebase (free, no key) knows the exact result of every move.
   Its move list is best first, each move's category seen from the opponent's side. The fifty-move rule counts: a win
   that comes too late (cursed) is a draw. */
const TB=new Map(),pieces=f=>(f.split(' ')[0].match(/[a-z]/gi)||[]).length;
function tb(fen){const k=key(fen);if(TB.has(k))return TB.get(k);
 const p=fetch('https://tablebase.lichess.ovh/standard?fen='+encodeURIComponent(k+' 0 1')).then(r=>{if(!r.ok)throw new Error('tablebase '+r.status);return r.json();});
 p.catch(()=>TB.delete(k));TB.set(k,p);return p;}
const tbValue=c=>['win','maybe-win'].includes(c)?100:['loss','maybe-loss'].includes(c)?0:50;
// the grade from a tablebase answer: keeping the result is right (the fastest win Best, a slower one Excellent); turning a
// win into a draw or a draw into a loss is a blunder. rep 2: the move repeats a position for the third time, a draw.
function tbVerdict(t,u,rep){if(!t||!t.moves||!t.moves.length)return null;const tm=t.moves.map(x=>({u:x.uci,w:100-tbValue(x.category)})),me=tm.find(x=>x.u===u),top=tm[0];
 if(!me&&rep<2)return null;const wp=rep>=2?50:me.w,keepers=tm.filter(x=>x.w===top.w).length;
 const cls=wp<top.w?'blunder':u===top.u?(keepers===1&&tm.length>1&&top.w>=50?'great':'best'):top.w===50?'best':'excellent';
 return {wBest:top.w,wPlay:wp,drop:top.w-wp,cls,best:top.u,category:t.category};}

/* Accuracy, exactly as Lichess computes it (lila AccuracyPercent.gameAccuracy; checked against Lichess's own numbers on
   50 analysed games: 99 of 100 sides match to the whole percent, the other is 0.5 off). From the winning chances after
   every move (scores capped at 10 pawns, a forced mate counts as 10 pawns), each move's accuracy comes from how much the
   mover's chances fell (+1 for the uncertainty of any analysis). A side's accuracy is the average of two means: one
   weighted by how sharp the game was around the move (the spread of the chances in a window of moves), and the harmonic
   mean, so one blunder counts without erasing a good game. gs: per move {side, wPlay (mover's chances after it)}. */
const W_CAP=50+50*(2/(1+Math.exp(-0.00368208*1000))-1),wCap=w=>Math.max(100-W_CAP,Math.min(W_CAP,w));
function moveAccs(gs,startW){const W=[wCap(startW)];for(const g of gs)W.push(wCap(g.side>0?g.wPlay:100-g.wPlay));
 const n=gs.length,ws=Math.max(2,Math.min(8,Math.floor(n/10))),win=[];
 for(let k=0;k<Math.min(ws,W.length)-2;k++)win.push(W.slice(0,ws));
 if(W.length<=ws)win.push(W.slice());else for(let k=0;k+ws<=W.length;k++)win.push(W.slice(k,k+ws));
 const sd=x=>{const m=x.reduce((a,b)=>a+b,0)/x.length;return Math.sqrt(x.reduce((a,b)=>a+(b-m)*(b-m),0)/x.length);};
 return gs.map((g,i)=>{const b=g.side>0?W[i]:100-W[i],a=g.side>0?W[i+1]:100-W[i+1];
  const acc=a>=b?100:Math.max(0,Math.min(100,103.1668100711649*Math.exp(-0.04354415386753951*(b-a))-3.166924740191411+1));
  return {a:acc,w:Math.max(0.5,Math.min(12,sd(win[Math.min(i,win.length-1)])))};});}
// the start: Lichess's +0.15 for the normal start, else Stockfish's verdict on the set-up position (White's chances)
const accStart=(g0,std)=>std||!g0?50+50*(2/(1+Math.exp(-0.00368208*15))-1):(g0.side>0?g0.wBest:100-g0.wBest);
function accOf(list){list=list.filter(x=>x&&x.a!=null);if(!list.length)return null;const ws=list.reduce((s,x)=>s+x.w,0),wm=list.reduce((s,x)=>s+x.a*x.w,0)/ws,hm=list.length/list.reduce((s,x)=>s+1/Math.max(1,x.a),0);return (wm+hm)/2;}
// both sides' accuracy for a whole game (null for a side with no moves)
function gameAccuracy(gs,std){const MA=moveAccs(gs,accStart(gs[0],std)),of=sd=>accOf(gs.map((g,i)=>g.side===sd?MA[i]:null));return {w:of(1),b:of(-1),moves:MA};}

/* A search stopped by its time limit leaves MultiPV lines from two depths: the top lines from the unfinished
   depth, the rest from the one before. Mixing them can list one move twice (so a board showed 3 moves, not 4)
   and puts scores from different depths side by side. Use the deepest finished depth, with the newer top lines in front. */
// j: {byD: depth -> lines by MultiPV slot, bnd: bound-only reports, lines: newest per slot, multipv}
function mergeLines(j){const ds=Object.keys(j.byD).map(Number).sort((a,b)=>b-a);if(!ds.length)return [];
 const cnt=d=>j.byD[d].filter(Boolean).length,want=Math.max(...ds.map(cnt));
 const full=ds.find(d=>cnt(d)===want&&j.byD[d].slice(0,want).every(Boolean));if(full==null){const seen=new Set();return j.lines.filter(l=>l&&!seen.has(l.pv[0])&&seen.add(l.pv[0]));}
 const out=[],seen=new Set(),add=l=>{if(l&&l.pv&&l.pv[0]&&!seen.has(l.pv[0])&&out.length<want){seen.add(l.pv[0]);out.push(l);}};
 const newer=ds.filter(d=>d>full)[ds.filter(d=>d>full).length-1];   // the first unfinished depth just above the finished one
 if(newer!=null){const nl=j.byD[newer];for(let k=0;k<nl.length&&nl[k];k++)add(nl[k]);}
 for(const l of j.byD[full])add(l);
 // Busy machine: a line may only ever have been reported as a bound. Fill up from older depths, then bound lines.
 if(out.length<j.multipv){const n0=out.length;const top=j.multipv;const more=[];for(const d of ds)for(const l of j.byD[d])if(l)more.push(l);more.push(...j.bnd.slice().reverse());
  for(const l of more){if(out.length>=top)break;if(l&&l.pv&&l.pv[0]&&!seen.has(l.pv[0])){seen.add(l.pv[0]);out.push(l);}}}
 return out;}
return {REV_D,REV_NODES,REV_GO,CONF_D,CONF_GO,WIN,squash,mateClass,byDrop,decidedDrop,missOf,BOOK_GAMES,BOOK_SHARE,masterBookOf,isGreat,key,repeats,tb,pieces,tbValue,tbVerdict,W_CAP,wCap,moveAccs,accStart,accOf,gameAccuracy,mergeLines};
})();
if(typeof module!=='undefined')module.exports=TSC_GRADE;

;
/* Written by tools_wikibooks.py on 2026-12-07: the 1925 Wikibooks "Chess Opening Theory"
   pages with real prose, as moves from the start (SAN, no check signs). TSC_WIKIBOOKS.page(san) gives the page for
   a game's moves: its own if the book has one, else the deepest page on the way there (or null). */
const TSC_WIKIBOOKS=(function(){
 const HAS=new Set("Na3|Nc3|Nc3 Nc6|Nc3 Nf6|Nc3 b5|Nc3 c5|Nc3 c6|Nc3 d5|Nc3 d5 e4|Nc3 e5|Nc3 f5|Nf3|Nf3 Nf6|Nf3 Nf6 c4|Nf3 Nf6 g3|Nf3 c5|Nf3 c5 g3 Nc6 Bg2|Nf3 d5|Nf3 d5 c4|Nf3 d5 c4 dxc4|Nf3 d5 g3|Nf3 d5 g3 c5 Bg2 Nc6 O-O|Nf3 d5 g3 c5 Bg2 Nc6 d4|Nf3 e5|Nf3 f5|Nf3 f5 e4|Nf3 f5 e4 fxe4|Nf3 f5 g3|Nh3|Nh3 Nh6|Nh3 d5|Nh3 e5|a3|a3 a6|a3 e5|a3 e5 b3 d5 c3 Nf6 d3 Nc6 e3 Bd6 f3 O-O g3|a3 e5 h3|a3 e5 h3 d5|a4|a4 b5 axb5|a4 d5|a4 d5 e4|a4 e5 Ra3|a4 e5 h4|b3|b3 Nf6|b3 c5|b3 d5|b3 d5 Bb2|b3 e5|b3 e5 Bb2 Nc6 d4|b4|b4 c6|b4 e5|b4 e5 Bb2|b4 e5 Bb2 Bxb4|b4 e6|b4 e6 Bb2 Nf6 b5 a6 a4 axb5|c3|c3 c5|c3 e5|c4|c4 Na6|c4 Nc6|c4 Nf6|c4 Nf6 Nc3|c4 Nf6 Nc3 e6|c4 Nf6 Nc3 g6|c4 Nh6|c4 a5|c4 a6|c4 b5|c4 c5|c4 c5 Nc3 Nc6|c4 c5 Nc3 Nc6 g3 g6 Bg2 Bg7 Nf3 Nf6 O-O O-O d4|c4 c5 Nf3|c4 c5 b4|c4 c6|c4 e5|c4 e5 Nc3|c4 e5 Nc3 Nc6|c4 e5 Nc3 Nf6|c4 e5 Nc3 Nf6 Nf3 e4 Ng5 c6|c4 e5 Nc3 Nf6 g3|c4 e5 g3|c4 e6|c4 f5|c4 f6|c4 g5|d3|d3 e5|d4|d4 Na6|d4 Nc6|d4 Nc6 d5|d4 Nf6|d4 Nf6 Bf4|d4 Nf6 Bf4 d5|d4 Nf6 Bf4 d5 e3|d4 Nf6 Bf4 d5 e3 e6 Nf3|d4 Nf6 Bf4 e6|d4 Nf6 Bf4 e6 e3|d4 Nf6 Bf4 e6 e3 b6|d4 Nf6 Bf4 e6 e3 d5|d4 Nf6 Bf4 e6 e3 d5 Nd2|d4 Nf6 Bf4 e6 e3 d5 Nd2 c5|d4 Nf6 Bf4 e6 e3 d5 Nd2 c5 c3|d4 Nf6 Bf4 e6 e3 d5 Nd2 c5 c3 Nc6|d4 Nf6 Bf4 e6 e3 d5 Nd2 c5 c3 Nc6 Ngf3|d4 Nf6 Bg5|d4 Nf6 Bg5 Ne4|d4 Nf6 Nc3|d4 Nf6 Nc3 d5|d4 Nf6 Nc3 d5 Bf4|d4 Nf6 Nc3 d5 Bf4 e6|d4 Nf6 Nc3 d5 Bg5|d4 Nf6 Nc3 d5 e4|d4 Nf6 Nd2|d4 Nf6 Nd2 e5|d4 Nf6 Nf3|d4 Nf6 Nf3 c5|d4 Nf6 Nf3 d5|d4 Nf6 Nf3 d5 Bg5|d4 Nf6 Nf3 d5 Bg5 c5|d4 Nf6 Nf3 d5 Bg5 e6 e3|d4 Nf6 Nf3 d5 e3|d4 Nf6 Nf3 e6 Bf4|d4 Nf6 Nf3 e6 Bg5|d4 Nf6 Nf3 e6 Bg5 d5|d4 Nf6 b4|d4 Nf6 c4|d4 Nf6 c4 Nc6|d4 Nf6 c4 Nc6 Nc3|d4 Nf6 c4 Nc6 Nf3|d4 Nf6 c4 Nc6 Nf3 e6|d4 Nf6 c4 c5|d4 Nf6 c4 c5 Nf3|d4 Nf6 c4 c5 d5|d4 Nf6 c4 c5 d5 Ne4|d4 Nf6 c4 c5 d5 b5|d4 Nf6 c4 c5 d5 b5 cxb5|d4 Nf6 c4 c5 d5 b5 cxb5 a6|d4 Nf6 c4 c5 d5 b5 cxb5 a6 bxa6|d4 Nf6 c4 c5 d5 b5 cxb5 a6 bxa6 Bxa6|d4 Nf6 c4 c5 d5 b5 cxb5 a6 bxa6 g6|d4 Nf6 c4 c5 d5 b5 g4|d4 Nf6 c4 c5 d5 e6|d4 Nf6 c4 d6|d4 Nf6 c4 e5|d4 Nf6 c4 e5 d5|d4 Nf6 c4 e5 dxe5|d4 Nf6 c4 e5 dxe5 Ne4|d4 Nf6 c4 e5 dxe5 Ne4 Nf3|d4 Nf6 c4 e5 dxe5 Ne4 Qc2|d4 Nf6 c4 e5 dxe5 Ne4 a3|d4 Nf6 c4 e5 dxe5 Ng4|d4 Nf6 c4 e5 dxe5 Ng4 Bf4|d4 Nf6 c4 e5 dxe5 Ng4 Bf4 Nc6 Nf3 Bb4 Nbd2|d4 Nf6 c4 e5 dxe5 Ng4 Bf4 Nc6 Nf3 Bb4 Nbd2 Qe7 a3 Ngxe5 Nxe5 Nxe5 e3 Bxd2 Qxd2 d6|d4 Nf6 c4 e5 dxe5 Ng4 Bf4 Nc6 Nf3 Bb4 Nbd2 Qe7 e3 Ngxe5 Nxe5 Nxe5 Be2|d4 Nf6 c4 e5 dxe5 Ng4 Bf4 Nc6 Nf3 Bb4 Nc3|d4 Nf6 c4 e5 dxe5 Ng4 Bf4 g5|d4 Nf6 c4 e5 dxe5 Ng4 Nf3|d4 Nf6 c4 e5 dxe5 Ng4 Nf3 Nc6|d4 Nf6 c4 e5 dxe5 Ng4 e3 Nxe5 Nh3|d4 Nf6 c4 e5 dxe5 Ng4 e4|d4 Nf6 c4 e6|d4 Nf6 c4 e6 Nc3|d4 Nf6 c4 e6 Nc3 Bb4|d4 Nf6 c4 e6 Nc3 Bb4 Bg5|d4 Nf6 c4 e6 Nc3 Bb4 Bg5 h6|d4 Nf6 c4 e6 Nc3 Bb4 Bg5 h6 Bh4|d4 Nf6 c4 e6 Nc3 Bb4 Bg5 h6 Bh4 c5|d4 Nf6 c4 e6 Nc3 Bb4 Bg5 h6 Bh4 c5 d5|d4 Nf6 c4 e6 Nc3 Bb4 Qc2|d4 Nf6 c4 e6 Nc3 Bb4 Qc2 d5|d4 Nf6 c4 e6 Nc3 Bb4 Qc2 d5 a3 Bxc3 bxc3|d4 Nf6 c4 e6 Nc3 Bb4 a3|d4 Nf6 c4 e6 Nc3 Bb4 a3 Bxc3|d4 Nf6 c4 e6 Nc3 Bb4 e3|d4 Nf6 c4 e6 Nc3 Bb4 f3|d4 Nf6 c4 e6 Nf3|d4 Nf6 c4 e6 Nf3 Bb4|d4 Nf6 c4 e6 Nf3 b6|d4 Nf6 c4 e6 Nf3 b6 Bf4|d4 Nf6 c4 e6 Nf3 b6 g3|d4 Nf6 c4 e6 g3|d4 Nf6 c4 e6 g3 Bb4|d4 Nf6 c4 e6 g4|d4 Nf6 c4 g6|d4 Nf6 c4 g6 Nc3|d4 Nf6 c4 g6 Nc3 Bg7|d4 Nf6 c4 g6 Nc3 Bg7 Nf3|d4 Nf6 c4 g6 Nc3 Bg7 e4|d4 Nf6 c4 g6 Nc3 Bg7 e4 O-O|d4 Nf6 c4 g6 Nc3 Bg7 e4 d6|d4 Nf6 c4 g6 Nc3 Bg7 e4 d6 Nf3|d4 Nf6 c4 g6 Nc3 Bg7 e4 d6 Nf3 O-O|d4 Nf6 c4 g6 Nc3 Bg7 e4 d6 Nf3 O-O Be2|d4 Nf6 c4 g6 Nc3 Bg7 e4 d6 Nf3 O-O Be2 e5 O-O Nc6|d4 Nf6 c4 g6 Nc3 Bg7 e4 d6 Nf3 O-O Be2 e5 O-O Nc6 d5 Ne7|d4 Nf6 c4 g6 Nc3 Bg7 e4 d6 Nf3 O-O Be2 e5 O-O Nc6 d5 Ne7 b4|d4 Nf6 c4 g6 Nc3 Bg7 e4 d6 f3|d4 Nf6 c4 g6 Nc3 Bg7 e4 d6 f3 O-O Be3|d4 Nf6 c4 g6 Nc3 Bg7 e4 d6 f3 O-O Be3 c5|d4 Nf6 c4 g6 Nc3 Bg7 e4 d6 f3 O-O Be3 e5|d4 Nf6 c4 g6 Nc3 Bg7 e4 d6 f4|d4 Nf6 c4 g6 Nc3 d5|d4 Nf6 c4 g6 Nc3 d5 cxd5|d4 Nf6 c4 g6 Nc3 d5 cxd5 Nxd5 Na4|d4 Nf6 c4 g6 Nc3 d5 cxd5 Nxd5 e4|d4 Nf6 c4 g6 Nc3 d5 cxd5 Nxd5 e4 Nxc3|d4 Nf6 c4 g6 Nc3 d5 cxd5 Nxd5 e4 Nxc3 bxc3 Bg7 Bc4|d4 Nf6 c4 g6 Nc3 d5 cxd5 Nxd5 e4 Nxc3 bxc3 Bg7 Bc4 c5|d4 Nf6 c4 g6 Nc3 d5 cxd5 Nxd5 e4 Nxc3 bxc3 Bg7 Nf3|d4 Nf6 c4 g6 Nc3 d5 cxd5 Nxd5 e4 Nxc3 bxc3 Bg7 Nf3 c5|d4 Nf6 c4 g6 Nc3 d5 cxd5 Nxd5 e4 Nxc3 bxc3 Bg7 Nf3 c5 Bb5|d4 Nf6 c4 g6 Nf3|d4 Nf6 c4 g6 Nf3 Bg7|d4 Nf6 c4 g6 f3|d4 Nf6 c4 g6 f3 d5|d4 Nf6 c4 g6 h4|d4 Nf6 e4|d4 Nf6 f3|d4 Nf6 g4|d4 Nh6|d4 a5|d4 a6|d4 b5|d4 b6|d4 c5|d4 c6|d4 c6 Bf4 d6|d4 d5|d4 d5 Bf4|d4 d5 Bf4 c5|d4 d5 Bf4 h5|d4 d5 Bg5|d4 d5 Bg5 e6|d4 d5 Kd2|d4 d5 Kd2 Kd7|d4 d5 Kd2 Nc6 Ke3|d4 d5 Nc3|d4 d5 Nc3 Bf5|d4 d5 Nc3 Nf6 Nf3|d4 d5 Nc3 Nf6 Nf3 Nc6|d4 d5 Nc3 Nf6 Nf3 e5|d4 d5 Nc3 c6|d4 d5 Nf3|d4 d5 Nf3 Nf6 Bf4|d4 d5 Qd3|d4 d5 c4|d4 d5 c4 Bf5|d4 d5 c4 Nc6|d4 d5 c4 Nc6 Nc3|d4 d5 c4 Nc6 Nf3|d4 d5 c4 Nf6|d4 d5 c4 Nf6 cxd5|d4 d5 c4 c5|d4 d5 c4 c5 cxd5|d4 d5 c4 c5 cxd5 Nf6|d4 d5 c4 c6|d4 d5 c4 c6 Nc3|d4 d5 c4 c6 Nc3 Nf6|d4 d5 c4 c6 Nc3 Nf6 Nf3 e6|d4 d5 c4 c6 Nc3 Nf6 Nf3 e6 Bg5|d4 d5 c4 c6 Nc3 Nf6 Nf3 e6 Bg5 dxc4|d4 d5 c4 c6 Nc3 Nf6 Nf3 e6 Bg5 dxc4 e4 b5 e5 h6|d4 d5 c4 c6 Nc3 Nf6 Nf3 e6 Bg5 dxc4 e4 b5 e5 h6 Bh4|d4 d5 c4 c6 Nc3 Nf6 Nf3 e6 Bg5 dxc4 e4 b5 e5 h6 Bh4 g5|d4 d5 c4 c6 Nc3 Nf6 Nf3 e6 Bg5 dxc4 e4 b5 e5 h6 Bh4 g5 Nxg5|d4 d5 c4 c6 Nc3 Nf6 Nf3 e6 Bg5 dxc4 e4 b5 e5 h6 Bh4 g5 Nxg5 hxg5 Bxg5|d4 d5 c4 c6 Nc3 Nf6 Nf3 e6 Bg5 dxc4 e4 b5 e5 h6 Bh4 g5 Nxg5 hxg5 Bxg5 Nbd7|d4 d5 c4 c6 Nc3 Nf6 Nf3 e6 Bg5 dxc4 e4 b5 e5 h6 Bh4 g5 Nxg5 hxg5 Bxg5 Nbd7 g3|d4 d5 c4 c6 Nc3 Nf6 Nf3 e6 Bg5 h6 Bh4|d4 d5 c4 c6 Nc3 Nf6 Nf3 e6 Bg5 h6 Bh4 dxc4 e4|d4 d5 c4 c6 Nc3 Nf6 Nf3 e6 Bg5 h6 Bh4 dxc4 e4 g5|d4 d5 c4 c6 Nc3 Nf6 Nf3 e6 Bg5 h6 Bh4 dxc4 e4 g5 Bg3 b5|d4 d5 c4 c6 Nc3 Nf6 Nf3 e6 e3|d4 d5 c4 c6 Nc3 Nf6 Nf3 e6 e3 Nbd7|d4 d5 c4 c6 Nc3 Nf6 Nf3 e6 e3 Nbd7 Bd3|d4 d5 c4 c6 Nc3 Nf6 Nf3 e6 e3 Nbd7 Bd3 dxc4 Bxc4|d4 d5 c4 c6 Nc3 Nf6 Nf3 e6 e3 Nbd7 Bd3 dxc4 Bxc4 b5|d4 d5 c4 c6 Nc3 Nf6 Nf3 e6 e3 Nbd7 Bd3 dxc4 Bxc4 b5 Bd3|d4 d5 c4 c6 Nc3 Nf6 Nf3 e6 e3 Nbd7 Bd3 dxc4 Bxc4 b5 Bd3 a6|d4 d5 c4 c6 Nc3 Nf6 Nf3 e6 e3 Nbd7 Bd3 dxc4 Bxc4 b5 Bd3 a6 e4|d4 d5 c4 c6 Nc3 Nf6 Nf3 e6 e3 Nbd7 Bd3 dxc4 Bxc4 b5 Bd3 a6 e4 c5|d4 d5 c4 c6 Nc3 Nf6 Nf3 e6 e3 Nbd7 Bd3 dxc4 Bxc4 b5 Bd3 a6 e4 c5 e5|d4 d5 c4 c6 Nc3 Nf6 Nf3 e6 e3 Nbd7 Bd3 dxc4 Bxc4 b5 Bd3 a6 e4 c5 e5 cxd4|d4 d5 c4 c6 Nc3 Nf6 Nf3 e6 e3 Nbd7 Bd3 dxc4 Bxc4 b5 Bd3 a6 e4 c5 e5 cxd4 Nxb5|d4 d5 c4 c6 Nc3 Nf6 Nf3 e6 e3 Nbd7 Bd3 dxc4 Bxc4 b5 Bd3 a6 e4 c5 e5 cxd4 Nxb5 Ng4|d4 d5 c4 c6 Nc3 Nf6 Nf3 e6 e3 Nbd7 Bd3 dxc4 Bxc4 b5 Bd3 a6 e4 c5 e5 cxd4 Nxb5 Nxe5|d4 d5 c4 c6 Nc3 Nf6 Nf3 e6 e3 Nbd7 Bd3 dxc4 Bxc4 b5 Bd3 a6 e4 c5 e5 cxd4 Nxb5 axb5 exf6|d4 d5 c4 c6 Nc3 Nf6 Nf3 e6 e3 Nbd7 Bd3 dxc4 Bxc4 b5 Bd3 a6 e4 c5 e5 cxd4 Nxb5 axb5 exf6 gxf6|d4 d5 c4 c6 Nc3 dxc4|d4 d5 c4 c6 Nc3 dxc4 e3|d4 d5 c4 c6 Nc3 dxc4 e3 b5|d4 d5 c4 c6 Nc3 dxc4 e3 b5 Nxb5|d4 d5 c4 c6 Nc3 dxc4 e3 b5 Nxb5 cxb5|d4 d5 c4 c6 Nc3 dxc4 e3 b5 Nxb5 cxb5 Qf3|d4 d5 c4 c6 Nc3 dxc4 e3 b5 a4|d4 d5 c4 c6 Nc3 dxc4 e4|d4 d5 c4 c6 Nc3 e5|d4 d5 c4 c6 Nf3|d4 d5 c4 c6 Nf3 Nf6|d4 d5 c4 c6 Nf3 Nf6 Nc3|d4 d5 c4 c6 Nf3 Nf6 Nc3 a6|d4 d5 c4 c6 Nf3 Nf6 Nc3 a6 c5|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 Ne5|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 Ne5 Nbd7 Nxc4 Nb6|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 Ne5 Nbd7 Nxc4 Nb6 Ne5|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 Ne5 Nbd7 Nxc4 Nb6 Ne5 a5 e3|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 Ne5 Nbd7 Nxc4 Qc7|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 Ne5 Nbd7 Nxc4 Qc7 g3|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 Ne5 Nbd7 Nxc4 Qc7 g3 e5|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 Ne5 Nbd7 Nxc4 Qc7 g3 e5 dxe5 Nxe5|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 Ne5 Nbd7 Nxc4 Qc7 g3 e5 dxe5 Nxe5 Bf4|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 Ne5 Nbd7 Nxc4 Qc7 g3 e5 dxe5 Nxe5 Bf4 Nfd7|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 Ne5 Nbd7 Nxc4 Qc7 g3 e5 dxe5 Nxe5 Bf4 Nfd7 Bg2|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 Ne5 Nbd7 Nxc4 Qc7 g3 e5 dxe5 Nxe5 Bf4 Nfd7 Bg2 f6|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 Ne5 Nbd7 Nxc4 Qc7 g3 e5 dxe5 Nxe5 Bf4 Nfd7 Bg2 g5|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 Ne5 Nbd7 Nxc4 Qc7 g3 e5 dxe5 Nxe5 Bf4 Nfd7 Bg2 g5 Ne3|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 Ne5 e6|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 Ne5 e6 f3|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 Ne5 e6 f3 Bb4|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 Ne5 e6 f3 Bb4 e4|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 Nh4|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 e3|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 e3 Na6|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 e3 e6|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 e3 e6 Bxc4|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 e3 e6 Bxc4 Bb4 O-O|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 e3 e6 Bxc4 Bb4 O-O Nbd7|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 e3 e6 Bxc4 Bb4 O-O Nbd7 Qe2|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 e3 e6 Bxc4 Bb4 O-O Nbd7 Qe2 Bg6|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 e3 e6 Bxc4 Bb4 O-O Nbd7 Qe2 Bg6 e4|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 e3 e6 Bxc4 Bb4 O-O O-O|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 e3 e6 Bxc4 Bb4 O-O O-O Qe2|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 e3 e6 Bxc4 Bb4 O-O O-O Qe2 Bg6|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 e3 e6 Bxc4 Bb4 O-O O-O Qe2 Nbd7|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 e3 e6 Bxc4 Bb4 O-O O-O Qe2 Nbd7 e4|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 e3 e6 Bxc4 Bb4 O-O O-O Qe2 Nbd7 e4 Bg6|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bf5 e3 e6 Bxc4 Bb4 O-O O-O Qe2 Nbd7 e4 Bg6 Bd3 Bh5 e5|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Bg4|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 a4 Na6|d4 d5 c4 c6 Nf3 Nf6 Nc3 dxc4 e4|d4 d5 c4 c6 Nf3 Nf6 Nc3 g6|d4 d5 c4 c6 Nf3 Nf6 Qc2|d4 d5 c4 c6 Nf3 Nf6 cxd5|d4 d5 c4 c6 Nf3 Nf6 e3|d4 d5 c4 c6 Nf3 Nf6 e3 Bf5|d4 d5 c4 c6 Nf3 Nf6 e3 Bg4|d4 d5 c4 c6 cxd5|d4 d5 c4 c6 cxd5 cxd5|d4 d5 c4 c6 cxd5 cxd5 Nc3|d4 d5 c4 c6 cxd5 cxd5 Nc3 Nf6|d4 d5 c4 c6 cxd5 cxd5 Nc3 Nf6 f3|d4 d5 c4 dxc4|d4 d5 c4 dxc4 Nc3|d4 d5 c4 dxc4 Nf3 Nf6 Nc3|d4 d5 c4 dxc4 Nf3 Nf6 e3 e6|d4 d5 c4 dxc4 Nf3 Nf6 e3 e6 Bxc4|d4 d5 c4 dxc4 Nf3 Nf6 e3 e6 Bxc4 c5|d4 d5 c4 dxc4 Nf3 Nf6 e3 e6 Bxc4 c5 O-O|d4 d5 c4 dxc4 Nf3 Nf6 e3 e6 Bxc4 c5 O-O a6|d4 d5 c4 dxc4 e3|d4 d5 c4 dxc4 e4|d4 d5 c4 dxc4 e4 b5|d4 d5 c4 dxc4 e4 b5 a4|d4 d5 c4 dxc4 e4 b5 a4 c6|d4 d5 c4 dxc4 e4 b5 a4 c6 axb5 cxb5|d4 d5 c4 dxc4 e4 b5 a4 c6 axb5 cxb5 Nc3|d4 d5 c4 dxc4 e4 e5|d4 d5 c4 e5|d4 d5 c4 e6|d4 d5 c4 e6 Nc3|d4 d5 c4 e6 Nc3 Be7|d4 d5 c4 e6 Nc3 Nf6|d4 d5 c4 e6 Nc3 Nf6 Bg5 Be7|d4 d5 c4 e6 Nc3 Nf6 Bg5 Be7 e3 O-O Nf3 Nbd7|d4 d5 c4 e6 Nc3 Nf6 Bg5 Be7 e3 O-O Nf3 h6|d4 d5 c4 e6 Nc3 Nf6 Bg5 Be7 e3 O-O Nf3 h6 Bh4 Ne4|d4 d5 c4 e6 Nc3 Nf6 Bg5 Be7 e3 O-O Nf3 h6 Bh4 b6|d4 d5 c4 e6 Nc3 Nf6 Bg5 Nbd7|d4 d5 c4 e6 Nc3 Nf6 Nf3 Be7|d4 d5 c4 e6 Nc3 Nf6 Nf3 Be7 Bf4|d4 d5 c4 e6 Nc3 Nf6 Nf3 Be7 Bf4 O-O e3|d4 d5 c4 e6 Nc3 Nf6 Nf3 Be7 Bf4 O-O e3 c5|d4 d5 c4 e6 Nc3 Nf6 Nf3 Be7 Bf4 O-O e3 c5 dxc5|d4 d5 c4 e6 Nc3 Nf6 Nf3 Be7 Bf4 O-O e3 c5 dxc5 Bxc5|d4 d5 c4 e6 Nc3 Nf6 Nf3 Be7 Bf4 O-O e3 c5 dxc5 Bxc5 Qc2 Nc6 a3|d4 d5 c4 e6 Nc3 Nf6 Nf3 Be7 Bf4 O-O e3 c5 dxc5 Bxc5 Qc2 Nc6 a3 Qa5|d4 d5 c4 e6 Nc3 Nf6 Nf3 c5|d4 d5 c4 e6 Nc3 Nf6 Nf3 dxc4|d4 d5 c4 e6 Nc3 Nf6 Nf3 dxc4 e4|d4 d5 c4 e6 Nc3 Nf6 Nf3 dxc4 e4 Bb4|d4 d5 c4 e6 Nc3 Nf6 cxd5|d4 d5 c4 e6 Nc3 Nf6 cxd5 exd5|d4 d5 c4 e6 Nc3 c5|d4 d5 c4 e6 Nc3 c5 cxd5|d4 d5 c4 e6 Nc3 c5 cxd5 cxd4|d4 d5 c4 e6 Nc3 c6|d4 d5 c4 e6 Nc3 c6 Nf3|d4 d5 c4 e6 Nc3 c6 Nf3 dxc4|d4 d5 c4 e6 Nc3 c6 e4|d4 d5 c4 e6 Nc3 c6 e4 dxe4 Nxe4 Bb4|d4 d5 c4 e6 Nc3 c6 e4 dxe4 Nxe4 Bb4 Bd2|d4 d5 c4 e6 Nc3 c6 e4 dxe4 Nxe4 Bb4 Bd2 Qxd4|d4 d5 c4 e6 Nc3 c6 e4 dxe4 Nxe4 Bb4 Bd2 Qxd4 Bxb4|d4 d5 c4 e6 Nc3 c6 e4 dxe4 Nxe4 Bb4 Bd2 Qxd4 Bxb4 Qxe4|d4 d5 c4 e6 Nc3 f5|d4 d5 c4 e6 Nf3|d4 d5 c4 e6 Nf3 Nf6|d4 d5 c4 e6 g3|d4 d5 e3 Nf6 c4 dxc4 Bxc4 Nc6|d4 d5 e4|d4 d5 e4 c5|d4 d5 e4 dxe4|d4 d5 e4 dxe4 Bc4 Nc6 Qh5|d4 d5 e4 dxe4 Nc3|d4 d5 e4 dxe4 Nc3 Bf5|d4 d5 e4 dxe4 Nc3 Nf6|d4 d5 e4 dxe4 Nc3 c5|d4 d5 e4 dxe4 Nc3 e5|d4 d5 e4 dxe4 Nc3 f5|d4 d5 f4|d4 d5 g4|d4 d6|d4 d6 c4 e5|d4 e5|d4 e5 Nf3|d4 e5 Nf3 e4 Ne5|d4 e5 Nf3 e4 Nfd2|d4 e5 Nf3 e4 Ng1|d4 e5 d5|d4 e5 dxe5|d4 e5 dxe5 Bc5|d4 e5 dxe5 d6|d4 e5 dxe5 f6|d4 e5 dxe5 f6 exf6|d4 e5 e3|d4 e6|d4 e6 c4|d4 e6 c4 Bb4|d4 e6 c4 b6|d4 f5|d4 f5 Bg5|d4 f5 Bg5 Nc6|d4 f5 Bg5 g6|d4 f5 Bg5 h6|d4 f5 Nc3|d4 f5 Nh3|d4 f5 Qd3|d4 f5 c4 Nf6|d4 f5 c4 Nf6 Nc3|d4 f5 c4 Nf6 Nc3 b6|d4 f5 c4 g6|d4 f5 c4 g6 Nc3|d4 f5 c4 g6 Nc3 Nh6|d4 f5 e4|d4 f5 f3|d4 f5 g3|d4 f5 g3 Nf6|d4 f5 g3 Nf6 Bg2|d4 f5 g3 Nf6 Bg2 g6|d4 f5 g4|d4 f5 h3|d4 f5 h3 Nf6|d4 f5 h4|d4 f6|d4 g5|d4 g5 Bxg5|d4 g5 Bxg5 f6|d4 g6|d4 g6 c4|d4 h5|d4 h6|e3|e3 d5|e3 d5 Nf3|e3 e5|e3 e5 e4|e4|e4 Na6|e4 Nc6|e4 Nc6 Bb5|e4 Nc6 Nc3|e4 Nc6 Nf3|e4 Nc6 Nf3 d6|e4 Nc6 Nf3 f5|e4 Nc6 d4|e4 Nc6 d4 d5 Nc3|e4 Nc6 d4 d5 Nc3 a6|e4 Nc6 d4 d5 Nc3 a6 exd5 Nb4|e4 Nc6 d4 d5 Nc3 a6 exd5 Nb4 Bc4|e4 Nc6 d4 d5 Nc3 a6 exd5 Nb4 Bc4 Nf6|e4 Nc6 d4 d5 Nc3 dxe4 d5|e4 Nc6 d4 d5 Nc3 dxe4 d5 Ne5|e4 Nc6 d4 d5 e5|e4 Nc6 d4 e5|e4 Nf6|e4 Nf6 Bc4|e4 Nf6 Bc4 Nxe4|e4 Nf6 Bc4 Nxe4 Bxf7 Kxf7 Qh5|e4 Nf6 Bc4 Nxe4 Bxf7 Kxf7 Qh5 Ke6|e4 Nf6 Bc4 Nxe4 Bxf7 Kxf7 Qh5 Ke6 Qg4|e4 Nf6 Bc4 Nxe4 Bxf7 Kxf7 Qh5 Kf6|e4 Nf6 Bc4 Nxe4 Bxf7 Kxf7 Qh5 Kf6 Qf3|e4 Nf6 Bc4 Nxe4 Bxf7 Kxf7 Qh5 Kg8|e4 Nf6 Bc4 Nxe4 Bxf7 Kxf7 Qh5 Kg8 Qd5|e4 Nf6 Bc4 Nxe4 Bxf7 Kxf7 Qh5 Kg8 Qd5 e6|e4 Nf6 Bc4 Nxe4 Bxf7 Kxf7 Qh5 g6|e4 Nf6 Bc4 Nxe4 Bxf7 Kxf7 Qh5 g6 Qd5|e4 Nf6 Nc3|e4 Nf6 Nc3 d5|e4 Nf6 Nc3 d5 e5|e4 Nf6 e5|e4 Nf6 e5 Nd5|e4 Nf6 e5 Nd5 Na3|e4 Nf6 e5 Nd5 Nc3|e4 Nf6 e5 Nd5 c4|e4 Nf6 e5 Nd5 c4 Nb6|e4 Nf6 e5 Nd5 c4 Nb6 a4|e4 Nf6 e5 Nd5 c4 Nb6 d4|e4 Nf6 e5 Nd5 c4 Nf4|e4 Nf6 e5 Nd5 d4|e4 Nf6 e5 Nd5 d4 b5|e4 Nf6 e5 Nd5 d4 b5 Bxb5 c5|e4 Nf6 e5 Nd5 d4 b5 Bxb5 c5 dxc5 Qa5|e4 Nf6 e5 Nd5 d4 b5 Bxb5 c5 dxc5 Qa5 Nd2|e4 Nf6 e5 Nd5 d4 d6|e4 Nf6 e5 Nd5 d4 d6 Nf3|e4 Nf6 e5 Nd5 d4 d6 Nf3 Bg4|e4 Nf6 e5 Nd5 d4 d6 Nf3 dxe5|e4 Nf6 e5 Nd5 d4 d6 Nf3 dxe5 Nxe5|e4 Nf6 e5 Nd5 d4 d6 c4|e4 Nf6 e5 Nd5 d4 d6 c4 Nb6|e4 Nf6 e5 Nd5 d4 d6 c4 Nb6 exd6|e4 Nf6 e5 Nd5 d4 d6 c4 Nb6 exd6 cxd6|e4 Nf6 e5 Nd5 d4 d6 c4 Nb6 exd6 cxd6 Nc3|e4 Nf6 e5 Nd5 d4 d6 c4 Nb6 f4|e4 Nf6 e5 Nd5 d4 d6 c4 Nb6 f4 dxe5 fxe5|e4 Nf6 e5 Nd5 d4 d6 c4 Nb6 f4 dxe5 fxe5 Nc6|e4 Nf6 e5 Nd5 d4 d6 c4 Nb6 f4 dxe5 fxe5 Nc6 Be3|e4 Nf6 e5 Nd5 g3|e4 Nf6 e5 Ne4|e4 Nf6 e5 Ng8|e4 Nh6|e4 a5|e4 a6|e4 a6 Bc4|e4 a6 c4|e4 a6 d4 b5|e4 a6 d4 b5 Nf3|e4 a6 d4 b5 Nf3 Bb7 Bd3|e4 a6 d4 b5 c4|e4 a6 d4 b5 c4 Bb7|e4 a6 d4 b5 c4 Bb7 Nc3 b4|e4 a6 d4 b5 c4 Bb7 Nc3 b4 Qb3|e4 b5|e4 b5 Bxb5|e4 b5 Bxb5 Bb7 Nc3 f5|e4 b6|e4 b6 d4|e4 b6 d4 Ba6|e4 b6 d4 Bb7 Bd3 f5 exf5 Bxg2 Qh5 g6|e4 c5|e4 c5 Bc4|e4 c5 Bc4 d6 c3 Nc6|e4 c5 Ke2|e4 c5 Nc3|e4 c5 Nc3 Nc6|e4 c5 Nc3 Nc6 f4|e4 c5 Nc3 Nc6 g3|e4 c5 Nc3 a6|e4 c5 Nc3 d6|e4 c5 Nf3|e4 c5 Nf3 Nc6|e4 c5 Nf3 Nc6 Bb5|e4 c5 Nf3 Nc6 Bb5 g6|e4 c5 Nf3 Nc6 Nc3|e4 c5 Nf3 Nc6 a3|e4 c5 Nf3 Nc6 b4|e4 c5 Nf3 Nc6 c3|e4 c5 Nf3 Nc6 d4|e4 c5 Nf3 Nc6 d4 cxd4|e4 c5 Nf3 Nc6 d4 cxd4 Nxd4|e4 c5 Nf3 Nc6 d4 cxd4 Nxd4 Nf6|e4 c5 Nf3 Nc6 d4 cxd4 Nxd4 Nf6 Nc3|e4 c5 Nf3 Nc6 d4 cxd4 Nxd4 Nf6 Nc3 e5|e4 c5 Nf3 Nc6 d4 cxd4 Nxd4 Nf6 Nc3 e5 Ndb5|e4 c5 Nf3 Nc6 d4 cxd4 Nxd4 Nf6 Nc3 e5 Ndb5 d6|e4 c5 Nf3 Nc6 d4 cxd4 Nxd4 Nf6 Nc3 e5 Ndb5 d6 Bg5|e4 c5 Nf3 Nc6 d4 cxd4 Nxd4 Nf6 Nc3 e5 Ndb5 d6 Bg5 a6|e4 c5 Nf3 Nc6 d4 cxd4 Nxd4 d5|e4 c5 Nf3 Nc6 d4 cxd4 Nxd4 e5|e4 c5 Nf3 Nc6 d4 cxd4 Nxd4 e5 Nb5|e4 c5 Nf3 Nc6 d4 cxd4 Nxd4 e5 Nb5 d6|e4 c5 Nf3 Nc6 d4 cxd4 Nxd4 g6|e4 c5 Nf3 Nc6 d4 cxd4 Nxd4 g6 Nc3|e4 c5 Nf3 Nc6 d4 cxd4 Nxd4 g6 Nc3 Bg7 Be3 Nf6|e4 c5 Nf3 Nc6 d4 cxd4 Nxd4 g6 Nc3 Bg7 Be3 Nf6 Bc4|e4 c5 Nf3 Nc6 d4 cxd4 Nxd4 g6 Nc3 Bg7 Be3 Nf6 Bc4 O-O|e4 c5 Nf3 Nc6 d4 cxd4 Nxd4 g6 c4|e4 c5 Nf3 Nc6 d4 cxd4 Nxd4 g6 c4 Bg7|e4 c5 Nf3 Nf6|e4 c5 Nf3 a6|e4 c5 Nf3 a6 c3|e4 c5 Nf3 a6 c4|e4 c5 Nf3 b6|e4 c5 Nf3 d5|e4 c5 Nf3 d6|e4 c5 Nf3 d6 Bb5|e4 c5 Nf3 d6 Bc4|e4 c5 Nf3 d6 Nc3|e4 c5 Nf3 d6 d4|e4 c5 Nf3 d6 d4 Nf6 dxc5|e4 c5 Nf3 d6 d4 cxd4|e4 c5 Nf3 d6 d4 cxd4 Nxd4|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 Nc6|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 Nc6 Bc4|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 Nc6 Bg5|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Bc4|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Be2|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Be3|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Be3 Ng4|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Be3 b5|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Be3 e5|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Be3 e5 Nb3|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Be3 e5 Nb3 Be6|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Be3 e5 Nb3 Be6 f3|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Be3 e6|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Be3 e6 g4|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Bg5|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Bg5 Nbd7|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Bg5 e6|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Bg5 e6 Qf3|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Bg5 e6 f4|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Bg5 e6 f4 Be7|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Bg5 e6 f4 Qb6|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Bg5 e6 f4 Qb6 Qd2|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Bg5 e6 f4 Qb6 Qd2 Qxb2|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Bg5 e6 f4 Qb6 Qd2 Qxb2 Rb1|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Bg5 e6 f4 Qb6 Qd2 Qxb2 Rb1 Qa3|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Bg5 e6 f4 b5|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Bg5 e6 f4 b5 e5|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Bg5 e6 f4 b5 e5 dxe5|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Bg5 e6 f4 b5 e5 dxe5 fxe5|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Bg5 e6 f4 b5 e5 dxe5 fxe5 Qc7|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Bg5 e6 f4 b5 e5 dxe5 fxe5 Qc7 exf6|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Bg5 e6 f4 b5 e5 dxe5 fxe5 Qc7 exf6 Qe5|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Bg5 e6 f4 b5 e5 dxe5 fxe5 Qc7 exf6 Qe5 Be2|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Bg5 e6 f4 b5 e5 dxe5 fxe5 Qc7 exf6 Qe5 Be2 Qxg5|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Bg5 e6 f4 b5 e5 dxe5 fxe5 Qc7 exf6 Qe5 Be2 Qxg5 O-O|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Bg5 e6 f4 b5 e5 dxe5 fxe5 Qc7 exf6 Qe5 Be2 Qxg5 O-O Qe5|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Bg5 e6 f4 b5 e5 dxe5 fxe5 Qc7 exf6 Qe5 Be2 Qxg5 O-O Qe5 Kh1|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 a6 Rg1|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 e5|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 e5 Bb5 Nbd7|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 e6|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 e6 Bc4|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 e6 Be3|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 e6 g4|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 e6 g4 h6|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 g6|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 g6 Bc4|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 g6 Bc4 Bg7|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 g6 Be3|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 g6 Be3 Bg7|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 g6 Be3 Bg7 f3|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 g6 Be3 Bg7 f3 Nc6|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 g6 Be3 Bg7 f3 O-O|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 g6 Be3 Bg7 f3 O-O Qd2|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 g6 Be3 Bg7 f3 O-O Qd2 Nc6|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 g6 Be3 Bg7 f3 O-O Qd2 Nc6 Bc4|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 g6 Be3 Bg7 f3 O-O Qd2 Nc6 Bc4 Bd7|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 g6 Be3 Bg7 f3 O-O Qd2 Nc6 Bc4 Bd7 O-O-O|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 g6 Be3 Bg7 f3 O-O Qd2 Nc6 Bc4 Bd7 O-O-O Rc8|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 g6 Be3 Bg7 f3 O-O Qd2 Nc6 Bc4 Bd7 O-O-O Rc8 Bb3|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 g6 Be3 Ng4|e4 c5 Nf3 d6 d4 cxd4 Nxd4 Nf6 Nc3 g6 f4|e4 c5 Nf3 d6 d4 cxd4 Qxd4|e4 c5 Nf3 d6 d4 cxd4 c3|e4 c5 Nf3 e5|e4 c5 Nf3 e6|e4 c5 Nf3 e6 b3|e4 c5 Nf3 e6 d4|e4 c5 Nf3 e6 d4 cxd4|e4 c5 Nf3 e6 d4 cxd4 Nxd4 Nc6|e4 c5 Nf3 e6 d4 cxd4 Nxd4 Nc6 Nb5|e4 c5 Nf3 e6 d4 cxd4 Nxd4 Nc6 Nb5 d6|e4 c5 Nf3 e6 d4 cxd4 Nxd4 Nc6 Nb5 d6 c4|e4 c5 Nf3 e6 d4 cxd4 Nxd4 Nc6 Nb5 d6 c4 Nf6|e4 c5 Nf3 e6 d4 cxd4 Nxd4 Nc6 Nb5 d6 c4 Nf6 N1c3|e4 c5 Nf3 e6 d4 cxd4 Nxd4 Nc6 Nb5 d6 c4 Nf6 N1c3 a6|e4 c5 Nf3 e6 d4 cxd4 Nxd4 Nc6 Nb5 d6 c4 Nf6 N1c3 a6 Na3|e4 c5 Nf3 e6 d4 cxd4 Nxd4 Nc6 Nb5 d6 c4 Nf6 N1c3 a6 Na3 d5|e4 c5 Nf3 e6 d4 cxd4 Nxd4 Nc6 Nc3 Nf6|e4 c5 Nf3 e6 d4 cxd4 Nxd4 Nf6|e4 c5 Nf3 e6 d4 cxd4 Nxd4 Qb6|e4 c5 Nf3 e6 d4 cxd4 Nxd4 a6|e4 c5 Nf3 f5|e4 c5 Nf3 g6|e4 c5 Nf3 g6 c4|e4 c5 Nf3 g6 d4|e4 c5 Nf3 g6 d4 cxd4|e4 c5 Nf3 g6 d4 cxd4 Nxd4|e4 c5 Qh5|e4 c5 a3|e4 c5 a3 Nc6 b4|e4 c5 b3|e4 c5 b4|e4 c5 b4 cxb4|e4 c5 b4 cxb4 a3|e4 c5 b4 cxb4 a3 d5|e4 c5 c3|e4 c5 c3 Nf6|e4 c5 c3 Nf6 e5|e4 c5 c3 Nf6 e5 Nd5|e4 c5 c3 Nf6 e5 Nd5 d4|e4 c5 c3 Nf6 e5 Ng8|e4 c5 c3 d5|e4 c5 c3 d5 exd5|e4 c5 c3 d5 exd5 Nf6|e4 c5 c4|e4 c5 d4|e4 c5 d4 cxd4|e4 c5 d4 cxd4 Nf3|e4 c5 d4 cxd4 Qxd4|e4 c5 d4 cxd4 c3|e4 c5 d4 cxd4 c3 d3|e4 c5 d4 cxd4 c3 dxc3|e4 c5 d4 cxd4 c3 dxc3 Nxc3|e4 c5 d4 cxd4 c3 dxc3 Nxc3 Nc6|e4 c5 d4 cxd4 c3 dxc3 Nxc3 Nc6 Nf3|e4 c5 d4 cxd4 c3 dxc3 Nxc3 Nc6 Nf3 d6|e4 c5 d4 cxd4 c3 dxc3 Nxc3 Nc6 Nf3 d6 Bc4|e4 c5 d4 cxd4 c3 dxc3 Nxc3 Nc6 Nf3 e6|e4 c5 d4 cxd4 c3 dxc3 Nxc3 Nc6 Nf3 g6|e4 c5 d4 cxd4 c3 dxc3 bxc3|e4 c5 e5|e4 c5 f4|e4 c5 f4 d5|e4 c6|e4 c6 Bc4|e4 c6 Bc4 d5|e4 c6 Bc4 d5 Bb3|e4 c6 Nc3|e4 c6 Nc3 d5|e4 c6 Nc3 d5 Nf3 Bg4|e4 c6 Nc3 d5 Nf3 Nf6|e4 c6 Nc3 d5 Nf3 Nf6 e5 Ne4|e4 c6 Nc3 d5 Qf3|e4 c6 Nf3|e4 c6 Nf3 d5|e4 c6 b3|e4 c6 c4|e4 c6 c4 d5 exd5 Qxd5|e4 c6 c4 d5 exd5 cxd5 cxd5|e4 c6 c4 d5 exd5 cxd5 cxd5 Nf6|e4 c6 c4 d5 exd5 cxd5 cxd5 Nf6 Qa4|e4 c6 d3|e4 c6 d3 d5|e4 c6 d3 d5 Nf3|e4 c6 d3 d5 Nf3 dxe4|e4 c6 d3 d5 Nf3 dxe4 Ng5|e4 c6 d3 d5 Nf3 dxe4 Ng5 exd3 Bxd3|e4 c6 d3 d5 Nf3 dxe4 Ng5 exd3 Bxd3 Nf6|e4 c6 d3 d5 Nf3 dxe4 Ng5 exd3 Bxd3 h6|e4 c6 d3 d5 Nf3 dxe4 Ng5 exd3 Bxd3 h6 Nxf7|e4 c6 d4|e4 c6 d4 Na6|e4 c6 d4 Na6 Bxa6|e4 c6 d4 d5|e4 c6 d4 d5 Bd3|e4 c6 d4 d5 Bd3 dxe4|e4 c6 d4 d5 Bd3 dxe4 Bxe4|e4 c6 d4 d5 Bd3 dxe4 Bxe4 Nf6|e4 c6 d4 d5 Bd3 dxe4 Bxe4 Nf6 Bf3|e4 c6 d4 d5 Bd3 dxe4 Bxe4 Nf6 Bf3 Bf5|e4 c6 d4 d5 Bd3 dxe4 Bxe4 Nf6 Bf3 Bf5 g4|e4 c6 d4 d5 Nc3|e4 c6 d4 d5 Nc3 dxe4|e4 c6 d4 d5 Nc3 dxe4 Bc4|e4 c6 d4 d5 Nc3 dxe4 Nxe4|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Bf5|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Bf5 Ng3|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Bf5 Ng3 Bg6 Nf3 Nd7|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Bf5 Ng3 Bg6 h4|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Bf5 Ng3 Bg6 h4 Nd7|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Bf5 Ng3 Bg6 h4 h5|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Bf5 Ng3 Bg6 h4 h6|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Bf5 Ng3 Bg6 h4 h6 Nf3|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Bf5 Ng3 Bg6 h4 h6 Nf3 Nd7|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Bf5 Ng3 Bg6 h4 h6 Nf3 Nd7 h5 Bh7|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Bf5 Ng3 Bg6 h4 h6 Nf3 Nd7 h5 Bh7 Bd3|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Bf5 Ng3 Bg6 h4 h6 Nf3 Nd7 h5 Bh7 Bd3 Bxd3|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Bf5 Ng3 Bg6 h4 h6 Nf3 Nd7 h5 Bh7 Bd3 Bxd3 Qxd3|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Bf5 Ng3 Bg6 h4 h6 Nf3 Nd7 h5 Bh7 Bd3 Bxd3 Qxd3 Qc7|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Bf5 Ng3 Bg6 h4 h6 Nf3 Nd7 h5 Bh7 Bd3 Bxd3 Qxd3 e6|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Bf5 Ng3 Bg6 h4 h6 Nf3 Nd7 h5 Bh7 Bd3 Bxd3 Qxd3 e6 Bd2|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Bf5 Ng3 Bg6 h4 h6 Nf3 Nd7 h5 Bh7 Bd3 Bxd3 Qxd3 e6 Bd2 Ngf6|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Bf5 Ng3 Bg6 h4 h6 Nf3 Nd7 h5 Bh7 Bd3 Bxd3 Qxd3 e6 Bd2 Ngf6 O-O-O|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Bf5 Ng3 Bg6 h4 h6 Nf3 Nd7 h5 Bh7 Bd3 Bxd3 Qxd3 e6 Bd2 Ngf6 O-O-O Be7|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Bf5 Ng3 Bg6 h4 h6 Nf3 Nd7 h5 Bh7 Bd3 Bxd3 Qxd3 e6 Bd2 Qc7|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Bf5 Ng3 Bg6 h4 h6 Nf3 e6|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Bf5 Ng3 Bg6 h4 h6 h5|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Bf5 Ng5 Bg6 N1f3|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Bf5 Ng5 Bg6 N1f3 h6 Ne6|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Bf5 Ng5 Bg6 N1f3 h6 Ne6 fxe6|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Bf5 Ng5 Bg6 N1f3 h6 Ne6 fxe6 Ne5|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Bf5 Ng5 Bg6 N1f3 h6 Ne6 fxe6 Ne5 Bf7|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Bf5 Ng5 Bg6 N1f3 h6 Ne6 fxe6 Ne5 Bf7 Bc4|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Bf5 Ng5 Bg6 N1f3 h6 Ne6 fxe6 Ne5 Bf7 Bc4 b5|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Nd7|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Nd7 Ng5|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Nd7 Ng5 h6|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Nd7 Ng5 h6 Ne6|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Nd7 Qe2|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Nd7 Qe2 Ngf6|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Nf6|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Nf6 Ng5|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Nf6 Ng5 h6|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Nf6 Ng5 h6 Nxf7|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Nf6 Nxf6|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Nf6 Nxf6 exf6|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Nf6 Nxf6 gxf6|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Nf6 Qd3|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Nf6 Qd3 e5|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Qc7|e4 c6 d4 d5 Nc3 dxe4 Nxe4 Qd5|e4 c6 d4 d5 Nc3 dxe4 Nxe4 e5|e4 c6 d4 d5 Nc3 dxe4 Nxe4 e6|e4 c6 d4 d5 Nc3 dxe4 Nxe4 f6|e4 c6 d4 d5 Nc3 dxe4 Nxe4 g6|e4 c6 d4 d5 Nc3 dxe4 Nxe4 h6|e4 c6 d4 d5 Nd2|e4 c6 d4 d5 Nd2 Qb6|e4 c6 d4 d5 e5|e4 c6 d4 d5 e5 Bf5|e4 c6 d4 d5 e5 Bf5 Bd3|e4 c6 d4 d5 e5 Bf5 Bd3 Bxd3 Qxd3|e4 c6 d4 d5 e5 Bf5 Bd3 Bxd3 Qxd3 Nd7|e4 c6 d4 d5 e5 Bf5 Bd3 Bxd3 Qxd3 e6|e4 c6 d4 d5 e5 Bf5 Bd3 Bxd3 Qxd3 e6 Be3|e4 c6 d4 d5 e5 Bf5 Nc3|e4 c6 d4 d5 e5 Bf5 Nc3 e6|e4 c6 d4 d5 e5 Bf5 Nc3 e6 g4 Bg6 Nge2 c5 h4|e4 c6 d4 d5 e5 Bf5 Nc3 e6 g4 Bg6 Nge2 c5 h4 h5|e4 c6 d4 d5 e5 Bf5 Nc3 e6 g4 Bg6 Nge2 c5 h4 h5 Nf4 Bh7 Nxh5 Nc6 dxc5|e4 c6 d4 d5 e5 Bf5 Nc3 e6 g4 Bg6 Nge2 c5 h4 h5 Nf4 Bh7 Nxh5 Nc6 dxc5 Bxc5|e4 c6 d4 d5 e5 Bf5 Nd2|e4 c6 d4 d5 e5 Bf5 Nf3|e4 c6 d4 d5 e5 Bf5 Nf3 e6|e4 c6 d4 d5 e5 Bf5 Nf3 e6 Be2|e4 c6 d4 d5 e5 Bf5 Nf3 e6 Be2 Bb4|e4 c6 d4 d5 e5 Bf5 Nf3 e6 Be2 Bg4|e4 c6 d4 d5 e5 Bf5 Nf3 e6 Be2 a6|e4 c6 d4 d5 e5 Bf5 g4|e4 c6 d4 d5 e5 Bf5 h4|e4 c6 d4 d5 e5 Bf5 h4 h5|e4 c6 d4 d5 e5 c5|e4 c6 d4 d5 e5 c5 Nf3|e4 c6 d4 d5 e5 c5 c3|e4 c6 d4 d5 e5 c5 c3 Nc6|e4 c6 d4 d5 e5 c5 c3 Nc6 Bb5|e4 c6 d4 d5 e5 c5 c3 Nc6 Nf3|e4 c6 d4 d5 e5 c5 c3 Nc6 Nf3 cxd4 cxd4|e4 c6 d4 d5 e5 c5 c3 Nc6 Nf3 cxd4 cxd4 Bg4|e4 c6 d4 d5 e5 c5 c3 Nc6 Nf3 cxd4 cxd4 Bg4 Be2 e6 O-O Nge7|e4 c6 d4 d5 e5 c5 c3 cxd4|e4 c6 d4 d5 e5 c5 dxc5 Nc6|e4 c6 d4 d5 e5 c5 dxc5 e6 Be3 Nh6|e4 c6 d4 d5 e5 c5 dxc5 e6 Be3 Nh6 Bxh6|e4 c6 d4 d5 exd5|e4 c6 d4 d5 exd5 cxd5|e4 c6 d4 d5 exd5 cxd5 Bd3 Nc6|e4 c6 d4 d5 exd5 cxd5 Bd3 Nc6 c3|e4 c6 d4 d5 exd5 cxd5 Bd3 Nc6 c3 Nf6|e4 c6 d4 d5 exd5 cxd5 Bd3 Nc6 c3 Nf6 Bf4 Bg4 Qb3 Qd7|e4 c6 d4 d5 exd5 cxd5 Bd3 Nc6 c3 Nf6 Bf4 Bg4 Qb3 Qd7 Nd2 e6|e4 c6 d4 d5 exd5 cxd5 Bd3 Nc6 c3 Nf6 Bf4 Bg4 Qb3 Qd7 Nd2 e6 Ngf3|e4 c6 d4 d5 exd5 cxd5 Bd3 Nc6 c3 Nf6 Bf4 Bg4 Qb3 Qd7 Nd2 e6 Ngf3 Bd6 Bxd6 Qxd6|e4 c6 d4 d5 exd5 cxd5 Bd3 Nc6 c3 Nf6 Bf4 Bg4 Qb3 Qd7 Nd2 e6 Ngf3 Bd6 Bxd6 Qxd6 Qxb7|e4 c6 d4 d5 exd5 cxd5 Bd3 Nc6 c3 Qc7|e4 c6 d4 d5 exd5 cxd5 Bd3 Nc6 c3 Qc7 h3|e4 c6 d4 d5 exd5 cxd5 c4 Nf6|e4 c6 d4 d5 exd5 cxd5 c4 Nf6 Nc3|e4 c6 d4 d5 exd5 cxd5 c4 Nf6 Nc3 Nc6|e4 c6 d4 d5 exd5 cxd5 c4 Nf6 Nc3 Nc6 Bg5|e4 c6 d4 d5 exd5 cxd5 c4 Nf6 Nc3 Nc6 Bg5 dxc4|e4 c6 d4 d5 exd5 cxd5 c4 Nf6 Nc3 Nc6 Bg5 dxc4 Bxc4|e4 c6 d4 d5 exd5 cxd5 c4 Nf6 Nc3 Nc6 Nf3|e4 c6 d4 d5 exd5 cxd5 c4 Nf6 Nc3 Nc6 Nf3 Bg4|e4 c6 d4 d5 exd5 cxd5 c4 Nf6 Nc3 Nc6 Nf3 Bg4 cxd5 Nxd5|e4 c6 d4 d5 exd5 cxd5 c4 Nf6 Nc3 Nc6 Nf3 Bg4 cxd5 Nxd5 Qb3 Bxf3|e4 c6 d4 d5 exd5 cxd5 c4 Nf6 Nc3 Nc6 Nf3 Bg4 cxd5 Nxd5 Qb3 Bxf3 gxf3|e4 c6 d4 d5 exd5 cxd5 c4 Nf6 Nc3 Nc6 Nf3 Bg4 cxd5 Nxd5 Qb3 Bxf3 gxf3 e6 Qxb7 Nxd4|e4 c6 d4 d5 exd5 cxd5 c4 Nf6 Nc3 Nc6 Nf3 Bg4 cxd5 Nxd5 Qb3 Bxf3 gxf3 e6 Qxb7 Nxd4 Bb5 Nxb5|e4 c6 d4 d5 exd5 cxd5 c4 Nf6 Nc3 Nc6 Nf3 Bg4 cxd5 Nxd5 Qb3 Bxf3 gxf3 e6 Qxb7 Nxd4 Bb5 Nxb5 Qc6 Ke7|e4 c6 d4 d5 f3|e4 c6 d4 d5 f3 dxe4|e4 c6 d4 d5 f3 dxe4 fxe4 e5|e4 c6 d4 d5 f3 dxe4 fxe4 e5 Nf3 Bg4|e4 c6 d4 d5 f3 dxe4 fxe4 e5 Nf3 Bg4 Bc4 Nd7 O-O|e4 c6 d4 d5 f3 dxe4 fxe4 e5 Nf3 Bg4 Bc4 Nd7 O-O Ngf6|e4 c6 d4 d5 f3 dxe4 fxe4 e5 Nf3 Bg4 Bc4 Nd7 O-O Ngf6 dxe5|e4 c6 d4 d5 f3 dxe4 fxe4 e5 Nf3 Bg4 Bc4 Nd7 c3|e4 c6 d4 d5 f3 e6 Nc3|e4 c6 d4 d5 f3 e6 Nc3 Bb4|e4 c6 d4 d5 f3 e6 Nc3 Bb4 Bf4|e4 c6 d4 d5 f3 e6 Nc3 Bb4 Bf4 Ne7 Qd3|e4 c6 d4 d5 f3 e6 Nc3 Bb4 Ne2 Ne7|e4 c6 d4 d5 f3 e6 Nc3 Bb4 Ne2 Ne7 a3|e4 d5|e4 d5 Nf3|e4 d5 Nf3 dxe4|e4 d5 Nf3 dxe4 Ng5|e4 d5 Nf3 dxe4 Ng5 Bf5|e4 d5 Nf3 dxe4 Ng5 Bf5 Nc3|e4 d5 Nf3 dxe4 Ng5 Nf6|e4 d5 d3|e4 d5 e5|e4 d5 exd5|e4 d5 exd5 Nf6|e4 d5 exd5 Nf6 c4|e4 d5 exd5 Nf6 c4 e6|e4 d5 exd5 Nf6 c4 e6 dxe6|e4 d5 exd5 Nf6 d4|e4 d5 exd5 Nf6 d4 Bg4|e4 d5 exd5 Qxd5|e4 d5 exd5 Qxd5 Ke2|e4 d5 exd5 Qxd5 Nc3|e4 d5 exd5 Qxd5 Nc3 Qa5|e4 d5 exd5 Qxd5 Nc3 Qa5 b4|e4 d5 exd5 Qxd5 Nc3 Qa5 b4 Qb6|e4 d5 exd5 Qxd5 Nc3 Qa5 b4 Qxb4|e4 d5 exd5 Qxd5 Nc3 Qa5 b4 Qxb4 Nb5|e4 d5 exd5 Qxd5 Nc3 Qa5 b4 Qxb4 Nb5 Qa5|e4 d5 exd5 Qxd5 Nc3 Qa5 b4 Qxb4 Nb5 Qa5 Bc4|e4 d5 exd5 Qxd5 Nc3 Qa5 b4 Qxb4 Nb5 Qa5 Bc4 c6|e4 d5 exd5 Qxd5 Nc3 Qa5 b4 Qxb4 Nb5 Qa5 Bc4 c6 Bxf7|e4 d5 exd5 Qxd5 Nc3 Qa5 b4 Qxb4 Nb5 Qa5 Bc4 c6 Bxf7 Kxf7 Qh5|e4 d5 exd5 Qxd5 Nc3 Qc6|e4 d5 exd5 Qxd5 Nc3 Qc6 Bb5|e4 d5 exd5 Qxd5 Nc3 Qd6|e4 d5 exd5 Qxd5 Nc3 Qd8|e4 d5 exd5 Qxd5 c4|e4 d5 exd5 c6|e4 d6|e4 d6 Bb5|e4 d6 d4|e4 d6 d4 Nf6|e4 d6 d4 Nf6 Nc3|e4 d6 d4 Nf6 Nc3 Nbd7|e4 d6 d4 Nf6 Nc3 c6|e4 d6 d4 Nf6 Nc3 e5|e4 d6 d4 Nf6 Nc3 e5 Nf3 Nbd7|e4 d6 d4 Nf6 Nc3 g6|e4 d6 d4 Nf6 Nc3 g6 Be2|e4 d6 d4 Nf6 Nc3 g6 Bg5|e4 d6 d4 Nf6 Nc3 g6 Bg5 Bg7|e4 d6 d4 Nf6 Nc3 g6 Bg5 Bg7 e5 dxe5 dxe5 Qxd1 Rxd1 Ng4|e4 d6 d4 Nf6 Nc3 g6 Bg5 Bg7 e5 dxe5 dxe5 Qxd1 Rxd1 Ng4 h3|e4 d6 d4 Nf6 Nc3 g6 f4|e4 d6 d4 Nf6 Nc3 g6 f4 Bg7|e4 d6 d4 Nf6 Nc3 g6 f4 Bg7 Nf3|e4 d6 d4 Nf6 Nc3 g6 f4 Bg7 Nf3 O-O|e4 d6 d4 Nf6 Nc3 g6 f4 Bg7 Nf3 c5|e4 d6 d4 Nf6 Nc3 g6 f4 Bg7 Nf3 c5 dxc5|e4 d6 d4 Nf6 Nc3 g6 f4 Bg7 Nf3 c5 dxc5 Qa5|e4 d6 d4 Nf6 Nf3|e4 d6 d4 f5|e4 e5|e4 e5 Ba6 Nxa6|e4 e5 Ba6 bxa6|e4 e5 Bb5|e4 e5 Bb5 Bc5 b4|e4 e5 Bb5 c6 Ba4|e4 e5 Bc4|e4 e5 Bc4 Bc5|e4 e5 Bc4 Bc5 Nf3|e4 e5 Bc4 Bc5 Qg4|e4 e5 Bc4 Bc5 Qh5|e4 e5 Bc4 Bc5 Qh5 Kf8|e4 e5 Bc4 Bc5 Qh5 Nf6|e4 e5 Bc4 Bc5 Qh5 Qe7|e4 e5 Bc4 Be7|e4 e5 Bc4 Nc6|e4 e5 Bc4 Ne7|e4 e5 Bc4 Nf6|e4 e5 Bc4 Nf6 d3|e4 e5 Bc4 Nf6 d4|e4 e5 Bc4 Nf6 d4 exd4|e4 e5 Bc4 Nf6 d4 exd4 Nf3|e4 e5 Bc4 Nf6 f3|e4 e5 Bc4 Nf6 f3 d5|e4 e5 Bc4 Nf6 f3 d5 exd5|e4 e5 Bc4 Nf6 f4|e4 e5 Bc4 Nf6 f4 Nxe4|e4 e5 Bc4 Nf6 f4 Nxe4 d3|e4 e5 Bc4 Nf6 f4 Nxe4 fxe5|e4 e5 Bc4 Nf6 f4 Nxe4 fxe5 Qh4|e4 e5 Bc4 Nf6 f4 Nxe4 fxe5 Qh4 Ke2|e4 e5 Bc4 Nf6 f4 Nxe4 fxe5 Qh4 Kf1|e4 e5 Bc4 Nf6 f4 Nxe4 fxe5 Qh4 g3|e4 e5 Bc4 Qg5|e4 e5 Bc4 Qh4|e4 e5 Bc4 b5|e4 e5 Bc4 b6|e4 e5 Bc4 d5|e4 e5 Bc4 d6|e4 e5 Bc4 f5|e4 e5 Bc4 g6|e4 e5 Ke2|e4 e5 Ke2 Ke7|e4 e5 Nc3|e4 e5 Nc3 Bb4|e4 e5 Nc3 Bb4 d4|e4 e5 Nc3 Bc5|e4 e5 Nc3 Bc5 Na4|e4 e5 Nc3 Bc5 Qg4|e4 e5 Nc3 Nc6|e4 e5 Nc3 Nc6 Bc4|e4 e5 Nc3 Nc6 f4|e4 e5 Nc3 Nc6 f4 exf4|e4 e5 Nc3 Nc6 f4 exf4 d4|e4 e5 Nc3 Nf6 Bc4|e4 e5 Nc3 Nf6 Bc4 Bb4|e4 e5 Nc3 Nf6 Bc4 Nxe4|e4 e5 Nc3 Nf6 Bc4 Nxe4 Bxf7|e4 e5 Nc3 Nf6 Bc4 Nxe4 Nxe4|e4 e5 Nc3 Nf6 Bc4 Nxe4 Qh5|e4 e5 Nc3 Nf6 Bc4 Nxe4 Qh5 Nd6|e4 e5 Nc3 Nf6 Bc4 Nxe4 Qh5 Nd6 Bb3|e4 e5 Nc3 Nf6 Bc4 Nxe4 Qh5 Nd6 Bb3 Be7|e4 e5 Nc3 Nf6 Bc4 Nxe4 Qh5 Nd6 Bb3 Nc6|e4 e5 Nc3 Nf6 Bc4 Nxe4 Qh5 Nd6 Bb3 Nc6 Nb5|e4 e5 Nc3 Nf6 Bc4 Nxe4 Qh5 Nd6 Bb3 Nc6 Nb5 g6 Qf3 f5 Qd5 Qe7 Nxc7 Kd8 Nxa8 b6|e4 e5 Nc3 Nf6 Bc4 Nxe4 Qh5 Nd6 Qxe5|e4 e5 Nc3 Nf6 f4|e4 e5 Nc3 Nf6 f4 d5|e4 e5 Nc3 Nf6 f4 d5 fxe5 Nxe4|e4 e5 Nc3 Nf6 f4 d5 fxe5 Nxe4 d3|e4 e5 Nc3 Nf6 f4 d5 fxe5 Nxe4 d3 Qh4|e4 e5 Nc3 d6|e4 e5 Nc3 d6 f4|e4 e5 Nc3 f5|e4 e5 Ne2|e4 e5 Nf3|e4 e5 Nf3 Bb4 Nxe5 Nc6 Nf3|e4 e5 Nf3 Bc5|e4 e5 Nf3 Bc5 Nxe5|e4 e5 Nf3 Bc5 Nxe5 Bxf2|e4 e5 Nf3 Bc5 Nxe5 Nc6|e4 e5 Nf3 Bc5 Nxe5 Qh4|e4 e5 Nf3 Bc5 Nxe5 f6|e4 e5 Nf3 Nc6|e4 e5 Nf3 Nc6 Bb5|e4 e5 Nf3 Nc6 Bb5 Bb4|e4 e5 Nf3 Nc6 Bb5 Bc5|e4 e5 Nf3 Nc6 Bb5 Bc5 Nxe5|e4 e5 Nf3 Nc6 Bb5 Bc5 O-O|e4 e5 Nf3 Nc6 Bb5 Bc5 c3|e4 e5 Nf3 Nc6 Bb5 Bc5 c3 Nf6|e4 e5 Nf3 Nc6 Bb5 Bc5 c3 d5|e4 e5 Nf3 Nc6 Bb5 Bc5 c3 f5|e4 e5 Nf3 Nc6 Bb5 Na5|e4 e5 Nf3 Nc6 Bb5 Nb4|e4 e5 Nf3 Nc6 Bb5 Nb8|e4 e5 Nf3 Nc6 Bb5 Nce7|e4 e5 Nf3 Nc6 Bb5 Nd4|e4 e5 Nf3 Nc6 Bb5 Nd4 Nxd4|e4 e5 Nf3 Nc6 Bb5 Nd4 Nxd4 exd4|e4 e5 Nf3 Nc6 Bb5 Nd4 Nxd4 exd4 Bc4|e4 e5 Nf3 Nc6 Bb5 Nd4 Nxd4 exd4 O-O|e4 e5 Nf3 Nc6 Bb5 Nf6|e4 e5 Nf3 Nc6 Bb5 Nf6 O-O|e4 e5 Nf3 Nc6 Bb5 Nf6 O-O Bc5|e4 e5 Nf3 Nc6 Bb5 Nf6 O-O Bc5 c3|e4 e5 Nf3 Nc6 Bb5 Nf6 O-O Ng4|e4 e5 Nf3 Nc6 Bb5 Nf6 O-O Nxe4|e4 e5 Nf3 Nc6 Bb5 Nf6 O-O Nxe4 d4|e4 e5 Nf3 Nc6 Bb5 Nf6 O-O Nxe4 d4 Nd6|e4 e5 Nf3 Nc6 Bb5 Nf6 O-O Nxe4 d4 Nd6 Bxc6 dxc6 dxe5 Nf5 Qxd8 Kxd8|e4 e5 Nf3 Nc6 Bb5 Nf6 O-O Nxe4 d4 a6|e4 e5 Nf3 Nc6 Bb5 Nf6 d3|e4 e5 Nf3 Nc6 Bb5 Nf6 d3 Bc5|e4 e5 Nf3 Nc6 Bb5 Nf6 d3 Ne7|e4 e5 Nf3 Nc6 Bb5 Nf6 d3 Ne7 Nxe5|e4 e5 Nf3 Nc6 Bb5 Nf6 d3 Ne7 Nxe5 c6|e4 e5 Nf3 Nc6 Bb5 Nge7|e4 e5 Nf3 Nc6 Bb5 Qe7|e4 e5 Nf3 Nc6 Bb5 Qf6|e4 e5 Nf3 Nc6 Bb5 Qf6 d4|e4 e5 Nf3 Nc6 Bb5 a6|e4 e5 Nf3 Nc6 Bb5 a6 Ba4|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Bd6|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nd4|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Be7|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Be7 Bxc6|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Be7 Qe2|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Be7 Re1|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Be7 Re1 b5 Bb3|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Be7 Re1 b5 Bb3 O-O|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Be7 Re1 b5 Bb3 O-O a4|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Be7 Re1 b5 Bb3 O-O c3|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Be7 Re1 b5 Bb3 O-O c3 d5|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Be7 Re1 b5 Bb3 O-O c3 d5 exd5 Nxd5 Nxe5|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Be7 Re1 b5 Bb3 O-O c3 d5 exd5 Nxd5 Nxe5 Nxe5 Rxe5|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Be7 Re1 b5 Bb3 O-O c3 d5 exd5 Nxd5 Nxe5 Nxe5 Rxe5 c6|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Be7 Re1 b5 Bb3 O-O c3 d5 exd5 Nxd5 Nxe5 Nxe5 Rxe5 c6 d4|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Be7 Re1 b5 Bb3 O-O c3 d5 exd5 Nxd5 Nxe5 Nxe5 Rxe5 c6 d4 Bd6|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Be7 Re1 b5 Bb3 O-O c3 d5 exd5 Nxd5 Nxe5 Nxe5 Rxe5 c6 d4 Bd6 Re1 Qh4|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Be7 Re1 b5 Bb3 O-O c3 d5 exd5 Nxd5 Nxe5 Nxe5 Rxe5 c6 d4 Bd6 Re1 Qh4 g3 Qh3|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Be7 Re1 b5 Bb3 O-O c3 d5 exd5 Nxd5 Nxe5 Nxe5 Rxe5 c6 d4 Bd6 Re1 Qh4 g3 Qh3 Be3|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Be7 Re1 b5 Bb3 O-O c3 d5 exd5 Nxd5 Nxe5 Nxe5 Rxe5 c6 d4 Bd6 Re1 Qh4 g3 Qh3 Re4|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Be7 Re1 b5 Bb3 O-O c3 d5 exd5 Nxd5 Nxe5 Nxe5 Rxe5 c6 d4 Bd6 Re1 Qh4 g3 Qh3 Re4 g5|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Be7 Re1 b5 Bb3 O-O c3 d5 exd5 e4|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Be7 Re1 b5 Bb3 O-O h3|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Be7 Re1 b5 Bb3 d6|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Be7 Re1 b5 Bb3 d6 c3|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Be7 Re1 b5 Bb3 d6 c3 O-O|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Be7 Re1 b5 Bb3 d6 c3 O-O h3|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Be7 Re1 b5 Bb3 d6 c3 O-O h3 Bb7|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Be7 Re1 b5 Bb3 d6 c3 O-O h3 Bb7 d4 Re8 a4|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Be7 Re1 b5 Bb3 d6 c3 O-O h3 Na5|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Be7 Re1 b5 Bb3 d6 d4|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4 Re1|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4 d4|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4 d4 b5|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4 d4 b5 Bb3|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4 d4 b5 Bb3 d5|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4 d4 b5 Bb3 d5 dxe5|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4 d4 b5 Bb3 d5 dxe5 Be6|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4 d4 b5 Bb3 d5 dxe5 Be6 Nbd2|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4 d4 b5 Bb3 d5 dxe5 Be6 c3|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4 d4 b5 d5|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4 d4 exd4|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4 d4 exd4 Re1|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4 d4 exd4 Re1 d5|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4 d4 exd4 Re1 d5 Bg5|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4 d4 exd4 Re1 d5 Bg5 Be7|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4 d4 exd4 Re1 d5 Nxd4|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4 d4 exd4 Re1 d5 Nxd4 Bd6|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4 d4 exd4 Re1 d5 Nxd4 Bd6 Nxc6|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4 d4 exd4 Re1 d5 Nxd4 Bd6 Nxc6 Bxh2|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4 d4 exd4 Re1 d5 Nxd4 Bd6 Nxc6 Bxh2 Kh1|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4 d4 exd4 Re1 d5 Nxd4 Bd6 Nxc6 Bxh2 Kh1 Qh4|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4 d4 exd4 Re1 d5 Nxd4 Bd6 Nxc6 Bxh2 Kh1 Qh4 Rxe4|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4 d4 exd4 Re1 d5 Nxd4 Bd6 Nxc6 Bxh2 Kh1 Qh4 Rxe4 dxe4|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4 d4 exd4 Re1 d5 Nxd4 Bd6 Nxc6 Bxh2 Kh1 Qh4 Rxe4 dxe4 Qd8 Qxd8|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4 d4 exd4 Re1 d5 Nxd4 Bd6 Nxc6 Bxh2 Kh1 Qh4 Rxe4 dxe4 Qd8 Qxd8 Nxd8|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4 d4 exd4 Re1 d5 Nxd4 Bd6 Nxc6 Bxh2 Kh1 Qh4 Rxe4 dxe4 Qd8 Qxd8 Nxd8 Kxd8|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4 d4 exd4 Re1 d5 Nxd4 Bd6 Nxc6 Bxh2 Kh1 Qh4 Rxe4 dxe4 Qd8 Qxd8 Nxd8 Kxd8 Kxh2|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4 d4 exd4 Re1 d5 Nxd4 Bd6 Nxc6 Bxh2 Kh1 Qh4 Rxe4 dxe4 Qd8 Qxd8 Nxd8 Kxd8 Kxh2 Be6|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4 d4 exd4 Re1 d5 Nxd4 Bd6 f3|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O Nxe4 d4 exd4 Re1 d5 c4|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O b5 Bb3|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O b5 Bb3 Bb7|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 O-O b5 Bb3 Bc5|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 c3|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 d3|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 Nf6 d4|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 b5|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 b5 Bb3|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 b5 Bb3 Na5|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 b5 Bb3 Na5 Bxf7|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 d6|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 d6 c3|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 d6 d4|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 d6 h3|e4 e5 Nf3 Nc6 Bb5 a6 Ba4 f5|e4 e5 Nf3 Nc6 Bb5 a6 Bxc6|e4 e5 Nf3 Nc6 Bb5 a6 Bxc6 dxc6|e4 e5 Nf3 Nc6 Bb5 a6 Bxc6 dxc6 Nxe5|e4 e5 Nf3 Nc6 Bb5 a6 Bxc6 dxc6 O-O|e4 e5 Nf3 Nc6 Bb5 a6 Bxc6 dxc6 O-O Bg4|e4 e5 Nf3 Nc6 Bb5 a6 Bxc6 dxc6 O-O Bg4 h3 h5|e4 e5 Nf3 Nc6 Bb5 a6 Bxc6 dxc6 O-O f6|e4 e5 Nf3 Nc6 Bb5 a6 Bxc6 dxc6 O-O f6 d4|e4 e5 Nf3 Nc6 Bb5 a6 Bxc6 dxc6 d4 exd4|e4 e5 Nf3 Nc6 Bb5 d5|e4 e5 Nf3 Nc6 Bb5 d6|e4 e5 Nf3 Nc6 Bb5 d6 d4|e4 e5 Nf3 Nc6 Bb5 f5|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 Nf6|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 Nf6 Nxf6|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 Nf6 Nxf6 Qxf6|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 Nf6 Nxf6 Qxf6 Qe2|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 Nf6 Nxf6 Qxf6 Qe2 Be7|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 Nf6 Nxf6 Qxf6 Qe2 Be7 Bxc6|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 Nf6 Nxf6 Qxf6 Qe2 Be7 Bxc6 dxc6|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 Nf6 Nxf6 Qxf6 Qe2 Be7 Bxc6 dxc6 Nxe5|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 Nf6 Nxf6 Qxf6 Qe2 Be7 Bxc6 dxc6 Nxe5 Bf5|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 Nf6 Qe2|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 Nf6 Qe2 d5|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 Nf6 Qe2 d5 Nxf6|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 Nf6 Qe2 d5 Nxf6 gxf6|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 Nf6 Qe2 d5 Nxf6 gxf6 d4|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5 Nxe5 dxe4|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5 Nxe5 dxe4 Nxc6|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5 Nxe5 dxe4 Nxc6 Qd5 c4|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5 Nxe5 dxe4 Nxc6 Qd5 c4 Qd6|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5 Nxe5 dxe4 Nxc6 Qd5 c4 Qd6 Nxa7|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5 Nxe5 dxe4 Nxc6 Qd5 c4 Qd6 Nxa7 Bd7|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5 Nxe5 dxe4 Nxc6 Qd5 c4 Qd6 Nxa7 Bd7 Bxd7|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5 Nxe5 dxe4 Nxc6 Qd5 c4 Qd6 Nxa7 Bd7 Bxd7 Qxd7|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5 Nxe5 dxe4 Nxc6 Qd5 c4 Qd6 Nxa7 Bd7 Bxd7 Qxd7 Qh5|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5 Nxe5 dxe4 Nxc6 Qd5 c4 Qd6 Nxa7 Bd7 Bxd7 Qxd7 Qh5 g6 Qe5|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5 Nxe5 dxe4 Nxc6 Qd5 c4 Qd6 Nxa7 Bd7 Bxd7 Qxd7 Qh5 g6 Qe5 Kf7|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5 Nxe5 dxe4 Nxc6 Qd5 c4 Qd6 Nxa7 Bd7 Bxd7 Qxd7 Qh5 g6 Qe5 Kf7 Nb5|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5 Nxe5 dxe4 Nxc6 Qd5 c4 Qd6 Nxa7 Bd7 Bxd7 Qxd7 Qh5 g6 Qe5 Kf7 Nb5 c6|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5 Nxe5 dxe4 Nxc6 Qd5 c4 Qd6 Nxa7 Bd7 Bxd7 Qxd7 Qh5 g6 Qe5 Kf7 Nb5 c6 Qd4|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5 Nxe5 dxe4 Nxc6 Qd5 c4 Qd6 Nxa7 Bd7 Qh5|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5 Nxe5 dxe4 Nxc6 Qd5 c4 Qd6 Nxa7 Bd7 Qh5 g6 Bxd7|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5 Nxe5 dxe4 Nxc6 Qg5|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5 Nxe5 dxe4 Nxc6 Qg5 Qe2|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5 Nxe5 dxe4 Nxc6 Qg5 Qe2 Nf6|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5 Nxe5 dxe4 Nxc6 Qg5 Qe2 Nf6 Nxa7|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5 Nxe5 dxe4 Nxc6 Qg5 Qe2 Nf6 Nxa7 Bd7 Bxd7|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5 Nxe5 dxe4 Nxc6 Qg5 Qe2 Nf6 Nxa7 Bd7 Bxd7 Nxd7|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5 Nxe5 dxe4 Nxc6 Qg5 Qe2 Nf6 Nxa7 Bd7 Bxd7 Nxd7 f4|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5 Nxe5 dxe4 Nxc6 Qg5 Qe2 Nf6 Nxa7 Kd8 Nxc8 Qxg2|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5 Nxe5 dxe4 Nxc6 Qg5 Qe2 Nf6 f4|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5 Nxe5 dxe4 Nxc6 Qg5 Qe2 Nf6 f4 Qxf4|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5 Nxe5 dxe4 Nxc6 Qg5 Qe2 Nf6 f4 Qxf4 Ne5|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5 Nxe5 dxe4 Nxc6 Qg5 Qe2 Nf6 f4 Qxf4 Ne5 c6 d4 Qh4 g3 Qh3|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5 Nxe5 dxe4 Nxc6 Qg5 Qe2 Nf6 f4 Qxf4 Ne5 c6 d4 Qh4 g3 Qh3 Bc4|e4 e5 Nf3 Nc6 Bb5 f5 Nc3 fxe4 Nxe4 d5 Nxe5 dxe4 Nxc6 Qg5 Qe2 Nf6 f4 Qxf4 Ne5 c6 d4 Qh4 g3 Qh3 Bc4 Be6|e4 e5 Nf3 Nc6 Bb5 f5 d3|e4 e5 Nf3 Nc6 Bb5 f5 d3 fxe4 dxe4|e4 e5 Nf3 Nc6 Bb5 f5 d3 fxe4 dxe4 Nf6|e4 e5 Nf3 Nc6 Bb5 f5 d3 fxe4 dxe4 Nf6 O-O|e4 e5 Nf3 Nc6 Bb5 f5 d3 fxe4 dxe4 Nf6 O-O d6|e4 e5 Nf3 Nc6 Bb5 f5 d3 fxe4 dxe4 Nf6 O-O d6 Nc3|e4 e5 Nf3 Nc6 Bb5 f5 d4|e4 e5 Nf3 Nc6 Bb5 f5 exf5|e4 e5 Nf3 Nc6 Bb5 f6|e4 e5 Nf3 Nc6 Bb5 f6 O-O Bc5 c3|e4 e5 Nf3 Nc6 Bb5 g5|e4 e5 Nf3 Nc6 Bb5 g6|e4 e5 Nf3 Nc6 Bb5 h6|e4 e5 Nf3 Nc6 Bc4|e4 e5 Nf3 Nc6 Bc4 Bc5|e4 e5 Nf3 Nc6 Bc4 Bc5 Bxf7|e4 e5 Nf3 Nc6 Bc4 Bc5 Bxf7 Kxf7|e4 e5 Nf3 Nc6 Bc4 Bc5 Bxf7 Kxf7 Nxe5|e4 e5 Nf3 Nc6 Bc4 Bc5 Bxf7 Kxf7 Nxe5 Nxe5|e4 e5 Nf3 Nc6 Bc4 Bc5 Bxf7 Kxf7 Nxe5 Nxe5 Qh5|e4 e5 Nf3 Nc6 Bc4 Bc5 O-O Nf6 d4|e4 e5 Nf3 Nc6 Bc4 Bc5 O-O Nf6 d4 exd4|e4 e5 Nf3 Nc6 Bc4 Bc5 b4|e4 e5 Nf3 Nc6 Bc4 Bc5 b4 Bb6|e4 e5 Nf3 Nc6 Bc4 Bc5 b4 Bb6 b5|e4 e5 Nf3 Nc6 Bc4 Bc5 b4 Bb6 b5 Na5|e4 e5 Nf3 Nc6 Bc4 Bc5 b4 Bb6 b5 Na5 Nxe5|e4 e5 Nf3 Nc6 Bc4 Bc5 b4 Bb6 b5 Na5 Nxe5 Nh6|e4 e5 Nf3 Nc6 Bc4 Bc5 b4 Bb6 b5 Na5 Nxe5 Qg5|e4 e5 Nf3 Nc6 Bc4 Bc5 b4 Bb6 b5 Na5 Nxe5 Qg5 Nxf7 Qxg2|e4 e5 Nf3 Nc6 Bc4 Bc5 b4 Bxb4 c3|e4 e5 Nf3 Nc6 Bc4 Bc5 b4 Bxb4 c3 Ba5|e4 e5 Nf3 Nc6 Bc4 Bc5 b4 Bxb4 c3 Ba5 d4 Nf6 dxe5|e4 e5 Nf3 Nc6 Bc4 Bc5 b4 Bxb4 c3 Ba5 d4 Nf6 dxe5 Ng4 Bg5|e4 e5 Nf3 Nc6 Bc4 Bc5 b4 Bxb4 c3 Ba5 d4 Nf6 dxe5 Ng4 Bg5 f6 exf6 gxf6 Bh4|e4 e5 Nf3 Nc6 Bc4 Bc5 b4 Bxb4 c3 Ba5 d4 Nf6 dxe5 Nxe4 Qd5|e4 e5 Nf3 Nc6 Bc4 Bc5 b4 Bxb4 c3 Ba5 d4 b5|e4 e5 Nf3 Nc6 Bc4 Bc5 b4 Bxb4 c3 Bc5|e4 e5 Nf3 Nc6 Bc4 Bc5 b4 Bxb4 c3 Bd6|e4 e5 Nf3 Nc6 Bc4 Bc5 b4 d5|e4 e5 Nf3 Nc6 Bc4 Bc5 c3|e4 e5 Nf3 Nc6 Bc4 Bc5 c3 Nf6 d3|e4 e5 Nf3 Nc6 Bc4 Bc5 c3 Nf6 d4|e4 e5 Nf3 Nc6 Bc4 Bc5 c3 Nf6 d4 exd4|e4 e5 Nf3 Nc6 Bc4 Bc5 c3 Nf6 d4 exd4 O-O|e4 e5 Nf3 Nc6 Bc4 Bc5 c3 Nf6 d4 exd4 b4|e4 e5 Nf3 Nc6 Bc4 Bc5 c3 Nf6 d4 exd4 b4 Bb6|e4 e5 Nf3 Nc6 Bc4 Bc5 c3 Nf6 d4 exd4 b4 Be7|e4 e5 Nf3 Nc6 Bc4 Bc5 c3 Nf6 d4 exd4 cxd4|e4 e5 Nf3 Nc6 Bc4 Bc5 c3 Nf6 d4 exd4 cxd4 Bb4|e4 e5 Nf3 Nc6 Bc4 Bc5 c3 Nf6 d4 exd4 cxd4 Bb4 Kf1|e4 e5 Nf3 Nc6 Bc4 Bc5 c3 Nf6 d4 exd4 cxd4 Bb4 Nc3 Nxe4 O-O|e4 e5 Nf3 Nc6 Bc4 Bc5 d3|e4 e5 Nf3 Nc6 Bc4 Bc5 d3 Nf6 Nc3|e4 e5 Nf3 Nc6 Bc4 Bc5 d3 f5|e4 e5 Nf3 Nc6 Bc4 Bc5 d3 f5 Ng5|e4 e5 Nf3 Nc6 Bc4 Bc5 d3 f5 Ng5 f4|e4 e5 Nf3 Nc6 Bc4 Bc5 d3 f5 Ng5 f4 Bf7|e4 e5 Nf3 Nc6 Bc4 Bc5 d4|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Bxd4|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4 Nxe5|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4 Nxe5 Qe7 Bxf7|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4 Nxe5 Qe7 Bxf7 Kf8|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4 Nxe5 Qe7 Bxf7 Kf8 Bxg8|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4 Nxe5 Qe7 Nxf7|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4 Nxe5 Qe7 Nxf7 Qxe4|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4 Nxe5 Qe7 Nxf7 Qxe4 Kf1 Qxc2|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4 Nxe5 Qe7 Nxf7 d5|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4 Nxe5 Qe7 Nxf7 d5 Bxd5|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4 Nxe5 Qe7 Nxf7 d5 Bxd5 Nf6|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4 Nxe5 Qe7 Nxf7 d5 Bxd5 Nf6 Bg5|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4 Nxe5 Qe7 Nxf7 d5 Bxd5 Nf6 Bg5 O-O|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4 Nxe5 Qe7 Nxf7 d5 Bxd5 Nf6 Bg5 O-O Ne5 Be6|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4 Nxe5 Qe7 Nxf7 d5 Bxd5 Nf6 Bg5 O-O Ne5 Be6 Bxe6|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4 Nxe5 Qe7 Nxf7 d5 Bxd5 Nf6 Bg5 O-O Ne5 Be6 c3|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4 Nxe5 Qe7 Nxf7 d5 Bxd5 Nf6 Bg5 O-O Ne5 Be6 c3 Nc6|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4 Nxe5 Qe7 Nxf7 d5 Bxd5 Nf6 Nxh8|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4 Nxe5 Qe7 Nxf7 d5 Bxd5 Nf6 Nxh8 Bg4|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4 Nxe5 Qe7 Nxf7 d5 Bxd5 Nf6 Nxh8 Bg4 Bf7|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4 Nxe5 Qe7 Nxf7 d5 Bxd5 Nf6 Nxh8 Bg4 Bf7 Kf8|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4 Nxe5 Qe7 Nxf7 d5 Bxd5 Nf6 Nxh8 Bg4 Bf7 Kf8 Qd3 Be2|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4 Nxe5 Qe7 Nxf7 d5 Bxd5 Nf6 Nxh8 Bg4 Bf7 Kf8 f3|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4 Nxe5 Qe7 Nxf7 d5 Bxd5 Nf6 Nxh8 Bg4 Bf7 Kf8 f3 Nxe4|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4 Nxe5 Qe7 Nxf7 d5 Bxd5 Nf6 Nxh8 Bg4 Bf7 Kf8 f3 Nxe4 Be3|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4 Nxe5 Qe7 Nxf7 d5 Bxd5 Nf6 Nxh8 Bg4 Bf7 Kf8 f3 Nxe4 fxg4|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4 Nxe5 Qe7 Nxf7 d5 Bxd5 Nf6 Nxh8 Bg4 Qd3 Nxd5|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4 Nxe5 Qe7 Nxf7 d5 Bxd5 Nf6 Nxh8 Bg4 f3|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4 Nxe5 Qe7 Nxf7 d5 Bxd5 Nf6 Nxh8 Bg4 f3 Nxd5 c3|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4 Nxe5 Qe7 Nxf7 d5 Bxd5 Nf6 Nxh8 Bg4 f3 Nxd5 c3 Nxf3|e4 e5 Nf3 Nc6 Bc4 Bc5 d4 Nxd4 Nxe5 Qe7 Nxf7 d5 Nxh8|e4 e5 Nf3 Nc6 Bc4 Be7|e4 e5 Nf3 Nc6 Bc4 Nd4|e4 e5 Nf3 Nc6 Bc4 Nd4 Nxe5|e4 e5 Nf3 Nc6 Bc4 Nd4 Nxe5 Qg5|e4 e5 Nf3 Nc6 Bc4 Nd4 Nxe5 Qg5 Nxf7|e4 e5 Nf3 Nc6 Bc4 Nd4 Nxe5 Qg5 Nxf7 Qxg2 Rf1|e4 e5 Nf3 Nc6 Bc4 Nd4 Nxe5 Qg5 Nxf7 Qxg2 Rf1 Qxe4|e4 e5 Nf3 Nc6 Bc4 Nd4 Nxe5 Qg5 O-O|e4 e5 Nf3 Nc6 Bc4 Nf6|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 Bc5 Bxf7 Ke7 Bd5 Rf8 Bxc6 dxc6|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 Bc5 Bxf7 Ke7 Bd5 Rf8 Bxc6 dxc6 d3|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 Bc5 Bxf7 Ke7 Bd5 Rf8 Bxc6 dxc6 d3 Ng4 Nh3 Nxf2 Bg5 Kd7|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 Bc5 Bxf7 Ke7 Bd5 Rf8 O-O|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 Bc5 Bxf7 Ke7 Bd5 Rf8 O-O d6 c3 Bg4|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 Bc5 Nxf7 Bxf2|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 Bc5 Nxf7 Bxf2 Kf1|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 Bc5 Nxf7 Bxf2 Kf1 Qe7|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 Bc5 Nxf7 Bxf2 Kf1 Qe7 Nxh8|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 Bc5 Nxf7 Bxf2 Kf1 Qe7 Nxh8 d5|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 Bc5 Nxf7 Bxf2 Kf1 Qe7 Nxh8 d5 Kxf2|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 Bc5 Nxf7 Bxf2 Kf1 Qe7 Nxh8 d5 exd5|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 Bc5 Nxf7 Bxf2 Kf1 Qe7 Nxh8 d5 exd5 Nd4|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 Bc5 Nxf7 Bxf2 Kf1 Qe7 Nxh8 d5 exd5 Nd4 d6 Qxd6|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 Bc5 Nxf7 Bxf2 Kxf2 Nxe4|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 Bc5 Nxf7 Bxf2 Kxf2 Nxe4 Ke3 Qh4 g3 Nxg3 hxg3|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 Bc5 Nxf7 Bxf2 Kxf2 Nxe4 Ke3 Qh4 g3 Nxg3 hxg3 Qd4 Kf3|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 Bc5 Nxf7 Bxf2 Kxf2 Nxe4 Ke3 Qh4 g3 Nxg3 hxg3 Qd4 Kf3 O-O Rh4 e4|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 Bc5 Nxf7 Bxf2 Kxf2 Nxe4 Kg1 Qh4|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 Bc5 d4|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 Bc5 d4 d5 Bxd5|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 Nd5|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 Nd5 Nxf7|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 Nd5 d4|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 Nxe4|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 Nxe4 Bxf7|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 Nxe4 Bxf7 Ke7|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 Nxe4 Nxf7|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 Na5 Bb5 c6 dxc6|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 Na5 Bb5 c6 dxc6 bxc6|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 Na5 Bb5 c6 dxc6 bxc6 Bd3|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 Na5 Bb5 c6 dxc6 bxc6 Bd3 Nd5|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 Na5 Bb5 c6 dxc6 bxc6 Bd3 Nd5 Nf3|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 Na5 Bb5 c6 dxc6 bxc6 Be2 h6|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 Na5 Bb5 c6 dxc6 bxc6 Be2 h6 Nf3 e4|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 Na5 Bb5 c6 dxc6 bxc6 Be2 h6 Nf3 e4 Ne5|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 Na5 Bb5 c6 dxc6 bxc6 Be2 h6 Nh3|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 Na5 Bb5 c6 dxc6 bxc6 Qf3|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 Na5 Bb5 c6 dxc6 bxc6 Qf3 Rb8 Bd3|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 Na5 Bb5 c6 dxc6 bxc6 Qf3 cxb5|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 Na5 Bb5 c6 dxc6 bxc6 Qf3 cxb5 Qxa8|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 Na5 d3|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 Nb4|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 Nd4|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 Nd4 c3 b5 Bf1 Nxd5|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 Nd4 c3 b5 Bf1 Nxd5 Ne4 Qh4 Ng3|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 Nd4 c3 b5 Bf1 Nxd5 Ne4 Qh4 Ng3 Bg4 f3|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 Nd4 c3 b5 Bf1 Nxd5 Ne4 Qh4 Ng3 Bg4 f3 e4|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 Nd4 c3 b5 Bf1 Nxd5 Ne4 Qh4 Ng3 Bg4 f3 e4 cxd4|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 Nd4 d6|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 Ne7|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 Nxd5 Nxf7 Kxf7 Qf3|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 Nxd5 Nxf7 Kxf7 Qf3 Ke6 Nc3|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 Nxd5 Nxf7 Kxf7 Qf3 Ke6 Nc3 Nb4|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 Nxd5 Nxf7 Kxf7 Qf3 Ke6 Nc3 Nb4 O-O|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 Nxd5 Nxf7 Kxf7 Qf3 Ke6 Nc3 Nb4 a3|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 Nxd5 d4 Bb4 c3 Be7 Nxf7 Kxf7 Qf3 Ke6 Qe4|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 b5|e4 e5 Nf3 Nc6 Bc4 Nf6 Ng5 d5 exd5 b5 Bf1|e4 e5 Nf3 Nc6 Bc4 Nf6 O-O|e4 e5 Nf3 Nc6 Bc4 Nf6 d4|e4 e5 Nf3 Nc6 Bc4 Nf6 d4 exd4|e4 e5 Nf3 Nc6 Bc4 Nf6 d4 exd4 O-O|e4 e5 Nf3 Nc6 Bc4 Nf6 d4 exd4 O-O Bc5|e4 e5 Nf3 Nc6 Bc4 Nf6 d4 exd4 O-O Bc5 e5|e4 e5 Nf3 Nc6 Bc4 Nf6 d4 exd4 O-O Nxe4|e4 e5 Nf3 Nc6 Bc4 Nf6 d4 exd4 O-O Nxe4 Nc3|e4 e5 Nf3 Nc6 Bc4 Nf6 d4 exd4 O-O Nxe4 Nc3 dxc3|e4 e5 Nf3 Nc6 Bc4 Nf6 d4 exd4 O-O Nxe4 Nc3 dxc3 Bxf7|e4 e5 Nf3 Nc6 Bc4 Nf6 d4 exd4 O-O Nxe4 Nc3 dxc3 Bxf7 Kxf7 Qd5|e4 e5 Nf3 Nc6 Bc4 Nf6 d4 exd4 O-O Nxe4 Nc3 dxc3 Bxf7 Kxf7 Qd5 Ke8|e4 e5 Nf3 Nc6 Bc4 Nf6 d4 exd4 O-O Nxe4 Nc3 dxc3 Bxf7 Kxf7 Qd5 Ke8 Re1|e4 e5 Nf3 Nc6 Bc4 Nf6 d4 exd4 O-O Nxe4 Nc3 dxc3 Bxf7 Kxf7 Qd5 Ke8 Re1 Be7|e4 e5 Nf3 Nc6 Bc4 Nf6 d4 exd4 O-O Nxe4 Nc3 dxc3 Bxf7 Kxf7 Qd5 Ke8 Re1 Be7 Rxe4|e4 e5 Nf3 Nc6 Bc4 Nf6 d4 exd4 O-O Nxe4 Nc3 dxc3 Bxf7 Kxf7 Qd5 Ke8 Re1 Be7 Rxe4 d6|e4 e5 Nf3 Nc6 Bc4 Nf6 d4 exd4 O-O Nxe4 Nc3 dxc3 Bxf7 Kxf7 Qd5 Kf6|e4 e5 Nf3 Nc6 Bc4 Nf6 d4 exd4 O-O Nxe4 Nc3 dxc3 Bxf7 Kxf7 Qd5 Kf6 Qxe4|e4 e5 Nf3 Nc6 Bc4 Nf6 d4 exd4 O-O Nxe4 Nc3 dxc3 Bxf7 Kxf7 Qd5 Kf6 Qxe4 Be7|e4 e5 Nf3 Nc6 Bc4 Nf6 d4 exd4 O-O Nxe4 Nc3 dxc3 Bxf7 Kxf7 Qd5 Kf6 Re1|e4 e5 Nf3 Nc6 Bc4 Nf6 d4 exd4 O-O Nxe4 Nc3 dxc3 Bxf7 Kxf7 Qd5 Kf6 Re1 Ne7|e4 e5 Nf3 Nc6 Bc4 Nf6 d4 exd4 O-O Nxe4 Nc3 dxc3 Bxf7 Kxf7 Qd5 Kf6 Re1 Ne7 Qxe4|e4 e5 Nf3 Nc6 Bc4 Nf6 d4 exd4 O-O Nxe4 Nc3 dxc3 Bxf7 Kxf7 Qd5 Kf6 Re1 Ne7 Qxe4 Kf7|e4 e5 Nf3 Nc6 Bc4 Nf6 d4 exd4 O-O Nxe4 Nc3 dxc3 Bxf7 Kxf7 Qd5 Kf6 Re1 Ne7 Qxe4 Kf7 Bg5|e4 e5 Nf3 Nc6 Bc4 Nf6 d4 exd4 O-O Nxe4 Nc3 dxc3 Bxf7 Kxf7 Qd5 Kf6 Re1 Ne7 Qxe4 Kf7 Bg5 d5|e4 e5 Nf3 Nc6 Bc4 Nf6 d4 exd4 O-O Nxe4 Nc3 dxc3 Bxf7 Kxf7 Qd5 Kf6 Re1 Ne7 Qxe4 Kf7 Bg5 d5 Qf4 Kg8|e4 e5 Nf3 Nc6 Bc4 Nf6 d4 exd4 O-O Nxe4 Re1|e4 e5 Nf3 Nc6 Bc4 Nf6 d4 exd4 O-O Nxe4 Re1 d5|e4 e5 Nf3 Nc6 Bc4 Nf6 d4 exd4 O-O Nxe4 Re1 d5 Bxd5|e4 e5 Nf3 Nc6 Bc4 Nf6 d4 exd4 O-O Nxe4 Re1 d5 Bxd5 Qxd5|e4 e5 Nf3 Nc6 Bc4 Nf6 d4 exd4 O-O Nxe4 Re1 d5 Bxd5 Qxd5 Nc3|e4 e5 Nf3 Nc6 Bc4 Nf6 d4 exd4 O-O Nxe4 Re1 d5 Bxd5 Qxd5 Nc3 Qa5|e4 e5 Nf3 Nc6 Bc4 d6|e4 e5 Nf3 Nc6 Bc4 d6 Nc3|e4 e5 Nf3 Nc6 Bc4 d6 Nc3 Bg4|e4 e5 Nf3 Nc6 Bc4 d6 Nc3 Bg4 Nxe5|e4 e5 Nf3 Nc6 Bc4 h6|e4 e5 Nf3 Nc6 Be2|e4 e5 Nf3 Nc6 Nc3|e4 e5 Nf3 Nc6 Nc3 Bc5|e4 e5 Nf3 Nc6 Nc3 Nf6|e4 e5 Nf3 Nc6 Nc3 Nf6 Bb5|e4 e5 Nf3 Nc6 Nc3 Nf6 Bb5 Bc5|e4 e5 Nf3 Nc6 Nc3 Nf6 Bc4|e4 e5 Nf3 Nc6 Nc3 Nf6 Bc4 Nxe4|e4 e5 Nf3 Nc6 Nc3 Nf6 Nd5|e4 e5 Nf3 Nc6 Nc3 Nf6 Nxe5|e4 e5 Nf3 Nc6 Nc3 Nf6 Nxe5 Nxe4|e4 e5 Nf3 Nc6 Nc3 Nf6 Nxe5 Nxe5|e4 e5 Nf3 Nc6 Nc3 Nf6 d4|e4 e5 Nf3 Nc6 Nc3 Nf6 d4 exd4|e4 e5 Nf3 Nc6 Nc3 Nf6 d4 exd4 Nd5|e4 e5 Nf3 Nc6 Nc3 Nf6 d4 exd4 Nxd4|e4 e5 Nf3 Nc6 Nc3 f5|e4 e5 Nf3 Nc6 Nc3 g6 d4 exd4 Nd5|e4 e5 Nf3 Nc6 Nxe5|e4 e5 Nf3 Nc6 Nxe5 Nxe5|e4 e5 Nf3 Nc6 Nxe5 Nxe5 d4|e4 e5 Nf3 Nc6 b4|e4 e5 Nf3 Nc6 c3|e4 e5 Nf3 Nc6 c3 Nf6|e4 e5 Nf3 Nc6 c3 Nf6 Bc4|e4 e5 Nf3 Nc6 c3 Nf6 d4|e4 e5 Nf3 Nc6 c3 Nf6 d4 Nxe4|e4 e5 Nf3 Nc6 c3 Nf6 d4 Nxe4 Bd3|e4 e5 Nf3 Nc6 c3 Nf6 d4 Nxe4 d5|e4 e5 Nf3 Nc6 c3 Nf6 d4 Nxe4 d5 Bc5|e4 e5 Nf3 Nc6 c3 d5|e4 e5 Nf3 Nc6 c3 d5 Qa4|e4 e5 Nf3 Nc6 c3 d6|e4 e5 Nf3 Nc6 c3 f5|e4 e5 Nf3 Nc6 d4|e4 e5 Nf3 Nc6 d4 exd4|e4 e5 Nf3 Nc6 d4 exd4 Bc4|e4 e5 Nf3 Nc6 d4 exd4 Bc4 Bc5|e4 e5 Nf3 Nc6 d4 exd4 Ng5|e4 e5 Nf3 Nc6 d4 exd4 Nxd4|e4 e5 Nf3 Nc6 d4 exd4 Nxd4 Bc5|e4 e5 Nf3 Nc6 d4 exd4 Nxd4 Bc5 Be3|e4 e5 Nf3 Nc6 d4 exd4 Nxd4 Bc5 Nxc6|e4 e5 Nf3 Nc6 d4 exd4 Nxd4 Nf6|e4 e5 Nf3 Nc6 d4 exd4 Nxd4 Nf6 Nxc6|e4 e5 Nf3 Nc6 d4 exd4 Nxd4 Nf6 Nxc6 bxc6|e4 e5 Nf3 Nc6 d4 exd4 Nxd4 Nf6 Nxc6 bxc6 e5|e4 e5 Nf3 Nc6 d4 exd4 Nxd4 Nf6 Nxc6 bxc6 e5 Qe7 Qe2|e4 e5 Nf3 Nc6 d4 exd4 Nxd4 Nf6 Nxc6 bxc6 e5 Qe7 Qe2 Nd5|e4 e5 Nf3 Nc6 d4 exd4 Nxd4 Qh4|e4 e5 Nf3 Nc6 g3|e4 e5 Nf3 Ne7|e4 e5 Nf3 Nf6|e4 e5 Nf3 Nf6 Bc4|e4 e5 Nf3 Nf6 Bc4 Nxe4|e4 e5 Nf3 Nf6 Bc4 Nxe4 Bxf7|e4 e5 Nf3 Nf6 Bc4 Nxe4 Nc3|e4 e5 Nf3 Nf6 Nc3 Bb4|e4 e5 Nf3 Nf6 Nc3 Ng4|e4 e5 Nf3 Nf6 Nxe5|e4 e5 Nf3 Nf6 Nxe5 Nc6|e4 e5 Nf3 Nf6 Nxe5 Nc6 Nxc6|e4 e5 Nf3 Nf6 Nxe5 Nc6 Nxc6 dxc6|e4 e5 Nf3 Nf6 Nxe5 Nc6 Nxc6 dxc6 Nc3|e4 e5 Nf3 Nf6 Nxe5 Nc6 Nxc6 dxc6 Nc3 Bc5|e4 e5 Nf3 Nf6 Nxe5 Nc6 Nxc6 dxc6 d3|e4 e5 Nf3 Nf6 Nxe5 Nc6 Nxc6 dxc6 d3 Bc5|e4 e5 Nf3 Nf6 Nxe5 Nc6 Nxc6 dxc6 d3 Bc5 Be2|e4 e5 Nf3 Nf6 Nxe5 Nc6 Nxc6 dxc6 d3 Bc5 Be2 h5|e4 e5 Nf3 Nf6 Nxe5 Nc6 Nxc6 dxc6 d3 Bc5 Be2 h5 c3|e4 e5 Nf3 Nf6 Nxe5 Nc6 Nxc6 dxc6 d3 Bc5 Be2 h5 c3 Ng4|e4 e5 Nf3 Nf6 Nxe5 Nc6 Nxc6 dxc6 d3 Bc5 Be2 h5 h3|e4 e5 Nf3 Nf6 Nxe5 Nc6 Nxc6 dxc6 d3 Bc5 Bg5|e4 e5 Nf3 Nf6 Nxe5 Nc6 Nxc6 dxc6 d3 Bc5 Bg5 Nxe4|e4 e5 Nf3 Nf6 Nxe5 Nc6 Nxc6 dxc6 d3 Bc5 Bg5 Nxe4 Bxd8|e4 e5 Nf3 Nf6 Nxe5 Nc6 Nxc6 dxc6 d3 Bc5 Bg5 Nxe4 dxe4 Bxf2|e4 e5 Nf3 Nf6 Nxe5 Nc6 Nxc6 dxc6 d3 Bc5 Nc3|e4 e5 Nf3 Nf6 Nxe5 Nc6 Nxc6 dxc6 e5|e4 e5 Nf3 Nf6 Nxe5 Nc6 Nxc6 dxc6 e5 Ne4|e4 e5 Nf3 Nf6 Nxe5 Nc6 Nxc6 dxc6 e5 Ne4 d3|e4 e5 Nf3 Nf6 Nxe5 Nc6 Nxc6 dxc6 e5 Ne4 f3|e4 e5 Nf3 Nf6 Nxe5 Nc6 Nxc6 dxc6 f3|e4 e5 Nf3 Nf6 Nxe5 Nc6 Nxf7|e4 e5 Nf3 Nf6 Nxe5 Nc6 d4|e4 e5 Nf3 Nf6 Nxe5 Nxe4|e4 e5 Nf3 Nf6 Nxe5 Nxe4 Qe2|e4 e5 Nf3 Nf6 Nxe5 Nxe4 Qe2 Nf6|e4 e5 Nf3 Nf6 Nxe5 Nxe4 Qe2 Qe7|e4 e5 Nf3 Nf6 Nxe5 Nxe4 Qe2 Qe7 Qxe4|e4 e5 Nf3 Nf6 Nxe5 Nxe4 Qe2 Qe7 Qxe4 d6|e4 e5 Nf3 Nf6 Nxe5 Nxe4 Qe2 Qe7 Qxe4 d6 d4 dxe5|e4 e5 Nf3 Nf6 Nxe5 Nxe4 Qe2 Qe7 Qxe4 d6 d4 dxe5 dxe5|e4 e5 Nf3 Nf6 Nxe5 d5|e4 e5 Nf3 Nf6 Nxe5 d6|e4 e5 Nf3 Nf6 Nxe5 d6 Nd3|e4 e5 Nf3 Nf6 Nxe5 d6 Nf3 Nxe4|e4 e5 Nf3 Nf6 Nxe5 d6 Nf3 Nxe4 Nc3|e4 e5 Nf3 Nf6 Nxe5 d6 Nf3 Nxe4 d4|e4 e5 Nf3 Nf6 Nxe5 d6 Nxf7|e4 e5 Nf3 Nf6 Nxe5 d6 Nxf7 Kxf7|e4 e5 Nf3 Nf6 Nxe5 d6 Nxf7 Kxf7 Bc4|e4 e5 Nf3 Nf6 Nxe5 d6 Nxf7 Kxf7 d4|e4 e5 Nf3 Nf6 Nxe5 d6 Nxf7 Kxf7 d4 g6|e4 e5 Nf3 Nf6 d3|e4 e5 Nf3 Nf6 d4|e4 e5 Nf3 Nf6 d4 Nxe4|e4 e5 Nf3 Nf6 d4 Nxe4 dxe5|e4 e5 Nf3 Nf6 d4 exd4|e4 e5 Nf3 Nf6 d4 exd4 e5|e4 e5 Nf3 Qe7|e4 e5 Nf3 Qe7 Nxe5|e4 e5 Nf3 Qf6|e4 e5 Nf3 Qf6 Bc4|e4 e5 Nf3 c5 Nxe5|e4 e5 Nf3 c5 Nxe5 Qe7|e4 e5 Nf3 c5 Nxe5 f6|e4 e5 Nf3 c5 Nxe5 f6 Qh5|e4 e5 Nf3 c5 Nxe5 f6 Qh5 Ke7 Nf7 Qe8|e4 e5 Nf3 c5 Nxe5 f6 Qh5 g6 Nxg6 hxg6 Qxh8|e4 e5 Nf3 c6|e4 e5 Nf3 c6 Nxe5|e4 e5 Nf3 c6 Nxe5 Nf6|e4 e5 Nf3 c6 Nxe5 Nf6 d3|e4 e5 Nf3 c6 Nxe5 Nf6 d3 Qa5 Nc3 Qxe5 Be2 Bb4|e4 e5 Nf3 d5|e4 e5 Nf3 d5 Nxe5|e4 e5 Nf3 d5 exd5|e4 e5 Nf3 d5 exd5 Qxd5|e4 e5 Nf3 d5 exd5 e4|e4 e5 Nf3 d6|e4 e5 Nf3 d6 Bc4|e4 e5 Nf3 d6 d4|e4 e5 Nf3 d6 d4 Bg4|e4 e5 Nf3 d6 d4 Nc6|e4 e5 Nf3 d6 d4 Nd7|e4 e5 Nf3 d6 d4 Nd7 Bc4|e4 e5 Nf3 d6 d4 Nd7 Bc4 Be7|e4 e5 Nf3 d6 d4 Nd7 Bc4 Be7 dxe5|e4 e5 Nf3 d6 d4 Nd7 Bc4 Be7 dxe5 Nxe5 Nxe5 dxe5 Qh5|e4 e5 Nf3 d6 d4 Nd7 Bc4 Be7 dxe5 dxe5|e4 e5 Nf3 d6 d4 Nd7 Bc4 Ne7|e4 e5 Nf3 d6 d4 Nd7 Bc4 Ngf6 dxe5|e4 e5 Nf3 d6 d4 Nd7 Bc4 Ngf6 dxe5 Nxe5|e4 e5 Nf3 d6 d4 Nd7 Bc4 Ngf6 dxe5 Nxe5 Nxe5 dxe5|e4 e5 Nf3 d6 d4 Nd7 Bc4 Ngf6 dxe5 Nxe5 Nxe5 dxe5 Bxf7|e4 e5 Nf3 d6 d4 Nd7 Bc4 Ngf6 dxe5 Nxe5 Nxe5 dxe5 Bxf7 Kxf7|e4 e5 Nf3 d6 d4 Nd7 Bc4 Ngf6 dxe5 Nxe5 Nxe5 dxe5 Bxf7 Kxf7 Qxd8|e4 e5 Nf3 d6 d4 Nd7 Bc4 Ngf6 dxe5 Nxe5 Nxe5 dxe5 Bxf7 Kxf7 Qxd8 Bb4|e4 e5 Nf3 d6 d4 Nd7 Bc4 Ngf6 dxe5 Nxe5 Nxe5 dxe5 Bxf7 Kxf7 Qxd8 Bb4 Qd2|e4 e5 Nf3 d6 d4 Nd7 Bc4 Ngf6 dxe5 Nxe5 Nxe5 dxe5 Bxf7 Kxf7 Qxd8 Bb4 Qd2 Bxd2|e4 e5 Nf3 d6 d4 Nd7 Bc4 Ngf6 dxe5 dxe5|e4 e5 Nf3 d6 d4 Nd7 Bc4 Ngf6 dxe5 dxe5 Ng5|e4 e5 Nf3 d6 d4 Nd7 Bc4 exd4|e4 e5 Nf3 d6 d4 Nd7 Bc4 exd4 Nxd4|e4 e5 Nf3 d6 d4 Nd7 Bc4 exd4 Nxd4 Be7|e4 e5 Nf3 d6 d4 Nf6|e4 e5 Nf3 d6 d4 exd4|e4 e5 Nf3 d6 d4 exd4 Bc4|e4 e5 Nf3 d6 d4 exd4 Nxd4|e4 e5 Nf3 d6 d4 f5 dxe5|e4 e5 Nf3 f5|e4 e5 Nf3 f5 Bc4|e4 e5 Nf3 f5 Bc4 fxe4|e4 e5 Nf3 f5 Bc4 fxe4 Nxe5|e4 e5 Nf3 f5 Bc4 fxe4 Nxe5 Nf6|e4 e5 Nf3 f5 Bc4 fxe4 Nxe5 Qg5|e4 e5 Nf3 f5 Bc4 fxe4 Nxe5 Qg5 Nf7|e4 e5 Nf3 f5 Bc4 fxe4 Nxe5 Qg5 Nf7 Qxg2|e4 e5 Nf3 f5 Bc4 fxe4 Nxe5 Qg5 Nf7 Qxg2 Rf1|e4 e5 Nf3 f5 Bc4 fxe4 Nxe5 d5|e4 e5 Nf3 f5 Bc4 fxe4 Nxe5 d5 Qh5|e4 e5 Nf3 f5 Bc4 fxe4 Nxe5 d5 Qh5 g6|e4 e5 Nf3 f5 Nxe5|e4 e5 Nf3 f5 Nxe5 Qf6|e4 e5 Nf3 f5 Nxe5 Qf6 Nc4|e4 e5 Nf3 f5 Nxe5 Qf6 Nc4 fxe4|e4 e5 Nf3 f5 Nxe5 Qf6 Nc4 fxe4 Nc3|e4 e5 Nf3 f5 Nxe5 Qf6 Nc4 fxe4 Nc3 Qf7|e4 e5 Nf3 f5 Nxe5 Qf6 Nc4 fxe4 Nc3 Qf7 Ne3|e4 e5 Nf3 f6|e4 e5 Nf3 f6 Nxe5|e4 e5 Nf3 f6 Nxe5 Qe7|e4 e5 Nf3 f6 Nxe5 Qe7 Nf3|e4 e5 Nf3 f6 Nxe5 fxe5|e4 e5 Nf3 h6|e4 e5 Nh3|e4 e5 Qf3|e4 e5 Qg4|e4 e5 Qh5|e4 e5 Qh5 Ke7|e4 e5 Qh5 Nc6|e4 e5 Qh5 Nc6 Bc4|e4 e5 Qh5 Nc6 Bc4 Nf6|e4 e5 Qh5 Nc6 Bc4 Nf6 Qxf7|e4 e5 Qh5 Nc6 Bc4 g6 Qf3|e4 e5 Qh5 Nc6 Bc4 g6 Qf3 Nf6|e4 e5 Qh5 Nc6 Bc4 g6 Qf3 Nf6 Nc3|e4 e5 Qh5 Nc6 Bc4 g6 Qf3 Nf6 Nc3 Nd4|e4 e5 Qh5 Nc6 Bc4 g6 Qf3 f5|e4 e5 Qh5 Nf6|e4 e5 Qh5 Nf6 Qxe5|e4 e5 Qh5 g6|e4 e5 a3|e4 e5 b3|e4 e5 c3|e4 e5 c4|e4 e5 d3|e4 e5 d4|e4 e5 d4 d5|e4 e5 d4 d6|e4 e5 d4 exd4|e4 e5 d4 exd4 Bc4|e4 e5 d4 exd4 Bc4 Nc6|e4 e5 d4 exd4 Bf4|e4 e5 d4 exd4 Nf3|e4 e5 d4 exd4 Qxd4|e4 e5 d4 exd4 Qxd4 Nc6|e4 e5 d4 exd4 c3|e4 e5 d4 exd4 c3 d5|e4 e5 d4 exd4 c3 dxc3|e4 e5 d4 exd4 c3 dxc3 Bc4|e4 e5 d4 exd4 c3 dxc3 Bc4 Nc6|e4 e5 d4 exd4 c3 dxc3 Bc4 cxb2|e4 e5 d4 exd4 c3 dxc3 Bc4 cxb2 Bxb2|e4 e5 d4 exd4 c3 dxc3 Bc4 cxb2 Bxb2 Nf6|e4 e5 d4 exd4 c3 dxc3 Bc4 cxb2 Bxb2 Nf6 Nf3|e4 e5 d4 exd4 c3 dxc3 Bc4 cxb2 Bxb2 Nf6 e5|e4 e5 d4 exd4 c3 dxc3 Bc4 cxb2 Bxb2 Nf6 e5 d5|e4 e5 d4 exd4 c3 dxc3 Bc4 cxb2 Bxb2 Nf6 e5 d5 exf6|e4 e5 d4 exd4 c3 dxc3 Bc4 cxb2 Bxb2 Nf6 e5 d5 exf6 Bb4|e4 e5 d4 exd4 c3 dxc3 Bc4 cxb2 Bxb2 Nf6 e5 d5 exf6 Bb4 Bc3 Bxc3 Nxc3 dxc4|e4 e5 d4 exd4 c3 dxc3 Bc4 cxb2 Bxb2 Nf6 e5 d5 exf6 Bb4 Bc3 Bxc3 Nxc3 dxc4 fxg7 Rg8|e4 e5 d4 exd4 c3 dxc3 Bc4 cxb2 Bxb2 d5|e4 e5 d4 exd4 c3 dxc3 Nf3|e4 e5 d4 exd4 c3 dxc3 Nxc3|e4 e5 d4 exd4 c3 dxc3 bxc3|e4 e5 f3|e4 e5 f4|e4 e5 f4 Bc5|e4 e5 f4 Bc5 fxe5 Qh4 Ke2|e4 e5 f4 Nc6|e4 e5 f4 d5|e4 e5 f4 d5 exd5|e4 e5 f4 d5 exd5 c6|e4 e5 f4 d5 exd5 e4|e4 e5 f4 d6|e4 e5 f4 exf4|e4 e5 f4 exf4 Bc4|e4 e5 f4 exf4 Bc4 Qh4|e4 e5 f4 exf4 Bc4 Qh4 Ke2|e4 e5 f4 exf4 Bc4 Qh4 Kf1 b5|e4 e5 f4 exf4 Bc4 Qh4 Kf1 b5 Bxb5|e4 e5 f4 exf4 Bc4 Qh4 Kf1 d5|e4 e5 f4 exf4 Kf2|e4 e5 f4 exf4 Nf3|e4 e5 f4 exf4 Nf3 Bc5|e4 e5 f4 exf4 Nf3 Be7|e4 e5 f4 exf4 Nf3 Be7 Bc4|e4 e5 f4 exf4 Nf3 Nf6|e4 e5 f4 exf4 Nf3 d5|e4 e5 f4 exf4 Nf3 d6|e4 e5 f4 exf4 Nf3 d6 d4|e4 e5 f4 exf4 Nf3 d6 d4 g5|e4 e5 f4 exf4 Nf3 g5|e4 e5 f4 exf4 Nf3 g5 Bc4|e4 e5 f4 exf4 Nf3 g5 Bc4 g4|e4 e5 f4 exf4 Nf3 g5 Bc4 g4 Bxf7|e4 e5 f4 exf4 Nf3 g5 Bc4 g4 Ne5 Qh4 Kf1 Nc6|e4 e5 f4 exf4 Nf3 g5 Bc4 g4 Ne5 Qh4 Kf1 Nh6|e4 e5 f4 exf4 Nf3 g5 Bc4 g4 O-O|e4 e5 f4 exf4 Nf3 g5 Bc4 g4 O-O gxf3 Qxf3|e4 e5 f4 exf4 Nf3 g5 Bc4 g4 O-O gxf3 Qxf3 Qf6|e4 e5 f4 exf4 Nf3 g5 Nc3|e4 e5 f4 exf4 Nf3 g5 d4|e4 e5 f4 exf4 Nf3 g5 h4|e4 e5 f4 exf4 Nf3 g5 h4 g4|e4 e5 f4 exf4 Nf3 g5 h4 g4 Ne5|e4 e5 f4 exf4 Nf3 g5 h4 g4 Ne5 Nf6 Bc4|e4 e5 f4 exf4 Nf3 g5 h4 g4 Ne5 Nf6 Bc4 d5|e4 e5 f4 exf4 Nf3 g5 h4 g4 Ne5 d6 Nxg4|e4 e5 f4 exf4 Nf3 g5 h4 g4 Ne5 d6 Nxg4 Be7|e4 e5 f4 exf4 Nf3 g5 h4 g4 Ng5|e4 e5 f4 exf4 Nf3 h5|e4 e5 f4 exf4 Nf3 h6|e4 e5 f4 exf4 Qf3|e4 e5 f4 exf4 Qf3 Qh4|e4 e5 f4 exf4 d4|e4 e5 f4 f5|e4 e5 f4 f6|e4 e5 g3|e4 e6|e4 e6 Nc3|e4 e6 Nc3 d5|e4 e6 Nf3|e4 e6 Nf3 d5|e4 e6 Nf3 d5 Nc3|e4 e6 Nf3 d5 e5|e4 e6 Nf3 d5 e5 c5|e4 e6 Nf3 d5 e5 c5 b4|e4 e6 Nf3 d5 e5 c5 b4 cxb4|e4 e6 Qe2|e4 e6 Qe2 c5|e4 e6 Qe2 c5 Nf3|e4 e6 Qe2 c5 Nf3 Nc6|e4 e6 b3|e4 e6 b3 d5|e4 e6 b3 d5 Bb2|e4 e6 c4|e4 e6 c4 d5|e4 e6 d3|e4 e6 d3 d5|e4 e6 d3 d5 Nd2|e4 e6 d4|e4 e6 d4 Nf6|e4 e6 d4 b6 Nf3 Bb7|e4 e6 d4 b6 Nf3 Bb7 Nc3 Bb4 Bd3 Ne7|e4 e6 d4 c5|e4 e6 d4 d5|e4 e6 d4 d5 Be3|e4 e6 d4 d5 Nc3|e4 e6 d4 d5 Nc3 Bb4|e4 e6 d4 d5 Nc3 Bb4 Bd2|e4 e6 d4 d5 Nc3 Bb4 Bd2 dxe4|e4 e6 d4 d5 Nc3 Bb4 Bd2 dxe4 Qg4|e4 e6 d4 d5 Nc3 Bb4 Bd2 dxe4 Qg4 Nf6|e4 e6 d4 d5 Nc3 Bb4 Bd2 dxe4 Qg4 Qxd4|e4 e6 d4 d5 Nc3 Bb4 Nge2|e4 e6 d4 d5 Nc3 Bb4 Nge2 dxe4|e4 e6 d4 d5 Nc3 Bb4 a3 Bxc3 bxc3 dxe4 f3|e4 e6 d4 d5 Nc3 Bb4 e5|e4 e6 d4 d5 Nc3 Bb4 e5 c5|e4 e6 d4 d5 Nc3 Bb4 e5 c5 a3|e4 e6 d4 d5 Nc3 Bb4 e5 c5 a3 Ba5|e4 e6 d4 d5 Nc3 Bb4 e5 c5 a3 Ba5 b4|e4 e6 d4 d5 Nc3 Bb4 e5 c5 a3 Ba5 b4 cxd4|e4 e6 d4 d5 Nc3 Bb4 e5 c5 a3 Bxc3 bxc3|e4 e6 d4 d5 Nc3 Bb4 e5 c5 a3 Bxc3 bxc3 Ne7|e4 e6 d4 d5 Nc3 Bb4 e5 c5 a3 Bxc3 bxc3 Ne7 Nf3|e4 e6 d4 d5 Nc3 Bb4 e5 c5 a3 Bxc3 bxc3 Ne7 Qg4|e4 e6 d4 d5 Nc3 Bb4 e5 c5 a3 Bxc3 bxc3 Ne7 Qg4 Kf8|e4 e6 d4 d5 Nc3 Bb4 e5 c5 a3 Bxc3 bxc3 Ne7 Qg4 O-O|e4 e6 d4 d5 Nc3 Bb4 e5 c5 a3 Bxc3 bxc3 Ne7 Qg4 O-O Nf3|e4 e6 d4 d5 Nc3 Bb4 e5 c5 a3 Bxc3 bxc3 Ne7 Qg4 O-O Nf3 Nbc6|e4 e6 d4 d5 Nc3 Bb4 e5 c5 a3 Bxc3 bxc3 Ne7 Qg4 O-O Nf3 Nbc6 Bd3|e4 e6 d4 d5 Nc3 Bb4 e5 c5 a3 Bxc3 bxc3 Ne7 Qg4 O-O Nf3 Nbc6 Bd3 f5|e4 e6 d4 d5 Nc3 Bb4 e5 c5 a3 Bxc3 bxc3 Ne7 Qg4 O-O Nf3 Nbc6 Bd3 f5 exf6|e4 e6 d4 d5 Nc3 Bb4 e5 c5 a3 Bxc3 bxc3 Ne7 Qg4 Qc7|e4 e6 d4 d5 Nc3 Bb4 e5 c5 a3 Bxc3 bxc3 Ne7 Qg4 Qc7 Bd3|e4 e6 d4 d5 Nc3 Bb4 e5 c5 a3 Bxc3 bxc3 Ne7 Qg4 Qc7 Qxg7 Rg8|e4 e6 d4 d5 Nc3 Bb4 e5 c5 a3 Bxc3 bxc3 Ne7 Qg4 Qc7 Qxg7 Rg8 Qxh7|e4 e6 d4 d5 Nc3 Bb4 e5 c5 a3 Bxc3 bxc3 Ne7 Qg4 Qc7 Qxg7 Rg8 Qxh7 cxd4|e4 e6 d4 d5 Nc3 Bb4 e5 c5 a3 Bxc3 bxc3 Qa5|e4 e6 d4 d5 Nc3 Bb4 e5 c5 a3 Bxc3 bxc3 Qc7|e4 e6 d4 d5 Nc3 Bb4 exd5|e4 e6 d4 d5 Nc3 Nc6|e4 e6 d4 d5 Nc3 Nf6|e4 e6 d4 d5 Nc3 Nf6 Bg5|e4 e6 d4 d5 Nc3 Nf6 Bg5 Bb4|e4 e6 d4 d5 Nc3 Nf6 Bg5 Be7|e4 e6 d4 d5 Nc3 Nf6 Bg5 Be7 e5|e4 e6 d4 d5 Nc3 Nf6 Bg5 Be7 e5 Nfd7|e4 e6 d4 d5 Nc3 Nf6 Bg5 Be7 e5 Nfd7 Bxe7 Qxe7|e4 e6 d4 d5 Nc3 Nf6 Bg5 dxe4|e4 e6 d4 d5 Nc3 Nf6 e5|e4 e6 d4 d5 Nc3 Nf6 e5 Nfd7|e4 e6 d4 d5 Nc3 c5|e4 e6 d4 d5 Nc3 dxe4|e4 e6 d4 d5 Nc3 dxe4 Nxe4|e4 e6 d4 d5 Nd2|e4 e6 d4 d5 Nd2 Be7|e4 e6 d4 d5 Nd2 Nf6|e4 e6 d4 d5 Nd2 Nf6 e5|e4 e6 d4 d5 Nd2 Nf6 e5 Nfd7|e4 e6 d4 d5 Nd2 Nf6 e5 Nfd7 Bd3|e4 e6 d4 d5 Nd2 Nf6 e5 Nfd7 Bd3 c5 c3|e4 e6 d4 d5 Nd2 Nf6 e5 Nfd7 Bd3 c5 c3 Nc6|e4 e6 d4 d5 Nd2 Nf6 e5 Nfd7 Bd3 c5 c3 Nc6 Ne2|e4 e6 d4 d5 Nd2 Nf6 e5 Nfd7 Bd3 c5 c3 Nc6 Ngf3|e4 e6 d4 d5 Nd2 c5|e4 e6 d4 d5 Nd2 c5 Ngf3|e4 e6 d4 d5 Nd2 c5 exd5|e4 e6 d4 d5 Nd2 dxe4|e4 e6 d4 d5 Nf3|e4 e6 d4 d5 e5|e4 e6 d4 d5 e5 Bd7|e4 e6 d4 d5 e5 c5|e4 e6 d4 d5 e5 c5 Nf3|e4 e6 d4 d5 e5 c5 Qg4|e4 e6 d4 d5 e5 c5 c3|e4 e6 d4 d5 e5 c5 c3 Nc6|e4 e6 d4 d5 e5 c5 c3 Nc6 Nf3|e4 e6 d4 d5 e5 c5 c3 Nc6 Nf3 Bd7|e4 e6 d4 d5 e5 c5 c3 Nc6 Nf3 Qb6 Bd3|e4 e6 d4 d5 e5 c5 c3 Nc6 Nf3 Qb6 Bd3 cxd4|e4 e6 d4 d5 e5 c5 c3 Nc6 Nf3 Qb6 a3|e4 e6 d4 d5 e5 c5 c3 Nc6 Nf3 Qb6 a3 Nh6|e4 e6 d4 d5 e5 c5 c3 Qb6|e4 e6 d4 d5 e5 c5 c3 Qb6 Nf3 Bd7|e4 e6 d4 d5 exd5|e4 e6 d4 d5 exd5 exd5|e4 e6 d4 d5 exd5 exd5 Bd3|e4 e6 d4 d5 exd5 exd5 Nf3|e4 e6 d4 d5 exd5 exd5 Nf3 Nc6|e4 e6 d4 d5 exd5 exd5 Nf3 Nc6 Bb5|e4 e6 d4 d5 exd5 exd5 Nf3 Nc6 Bd3|e4 e6 d4 d5 exd5 exd5 c4|e4 e6 d4 d5 exd5 exd5 c4 Nf6|e4 e6 d4 f5|e4 e6 e5|e4 e6 f4|e4 f5|e4 f5 exf5|e4 f5 exf5 Kf7|e4 f6|e4 f6 d4|e4 g5|e4 g5 d4 f6|e4 g6|e4 g6 d4|e4 g6 d4 Bg7|e4 g6 d4 Bg7 Nc3|e4 g6 d4 Bg7 Nc3 c5|e4 g6 d4 Nf6|e4 g6 d4 Nf6 e5 Nh5|e4 g6 d4 Nf6 e5 Nh5 Be2|e4 g6 d4 Nf6 e5 Nh5 Be2 d6|e4 g6 d4 f5|e4 h5|e4 h6|f3|f3 e5|f3 e5 Kf2|f3 e5 c3|f3 e5 g4|f3 e5 g4 Qh4|f4|f4 Nh6|f4 c5|f4 d5|f4 d5 e4|f4 d5 g4|f4 e5|f4 e5 fxe5|f4 e5 fxe5 Nc6 Nf3 g5|f4 e5 fxe5 Nc6 Nf3 g5 d4|f4 e5 fxe5 Nc6 Nf3 g5 d4 g4|f4 e5 fxe5 Nc6 d4|f4 e5 fxe5 d6 Nf3 dxe5 Nxe5|f4 e5 fxe5 d6 Nf3 dxe5 Nxe5 Bd6|f4 e5 fxe5 d6 exd6|f4 e5 fxe5 d6 exd6 Bxd6|f4 e5 fxe5 d6 exd6 Bxd6 Nf3 g5|f4 e5 fxe5 d6 exd6 Nf6|f4 e5 g4 Qh4|f4 e6|f4 f5|f4 f6|g3|g3 Nf6|g3 b6|g3 b6 Bg2|g3 d5|g3 e5|g3 e5 Bg2|g3 g6|g4|g4 Nf6|g4 d5|g4 d5 Bg2|g4 d5 Bg2 Bxg4|g4 d5 Bg2 c6|g4 d6|g4 e5|g4 e5 d3|g4 g5|g4 g5 f4|g4 g5 f4 f5|g4 g5 f4 f5 e4 e5|h3|h3 e5|h3 h5 g4|h4|h4 d5|h4 d5 h5 e5 h6|h4 g5".split("|"));
 const url=s=>"https://en.wikibooks.org/wiki/Chess_Opening_Theory/"+s.map((m,i)=>(i>>1)+1+(i&1?"...":"._")+encodeURIComponent(m)).join("/");
 function page(san){const s=san.map(m=>m.replace(/[+#!?]+$/,""));
  for(let n=s.length;n>0;n--){if(HAS.has(s.slice(0,n).join(" ")))return {url:url(s.slice(0,n)),moves:n,exact:n===s.length};}
  return null;}
 return {page};
})();

/* Position stories: where a move came from, what it does, where it leaves the game and what comes next, in plain words
   a beginner can follow and a grandmaster can check. Every sentence is a fact from one named source (the named lines,
   Lichess's masters database, Stockfish) with the numbers it rests on; where a source has nothing, the story says so
   instead of guessing. A "read more" line links Wikibooks' Chess Opening Theory (wikibooks.js) for the plans and ideas
   behind the moves, which only people write; nothing from it is quoted. Kept with TimeSkipChess's shared files; Chess Atlas copies it at build time.
   tell(f) returns HTML. f:
     uci         the moves from the start up to and including this one
     named       {name, at, ahead}: the last named line on the way, how many moves of this path it covers, and how
                 many named lines go on through this move (0 past the names)
     road        for each earlier move i: master facts at the position it was played from (see here), or null
     here        master facts for this move: {tot, capped, list:[[uci, games, white wins, draws, black wins], ...]} for
                 the position it was played from (tot: master games that reached it; capped: the source lists only its 12
                 most played moves there, so tot is a lower bound), or null when there is no data for it
     next        the same for the position after this move, or null
     before      Stockfish at the position the move was played from: {lines:[{pv:[uci], cp, mate}]}, White's side; or null
     after       the same for the position after it; or null. quick: true marks a first look while Stockfish thinks on
     pendingBefore, pendingAfter   true while Stockfish is still working on before / after
     engine      how Stockfish was run, for the sources line ('Stockfish 19 lite, 1.2 s a position')
     prev        the same fields for the move before this one (optional): sections whose text has not changed since that
                 move's story fold into one 'Same as the move before' line, under what is new */
const TSC_STORY=(function(){
 const NAME=['','pawn','knight','bishop','rook','queen','king'],VAL=[0,1,3,3,5,9,0];
 const sq=s=>'abcdefgh'[s&7]+((s>>4)+1),side=s=>s>0?'White':'Black',ok=s=>!(s&0x88);
 const esc=s=>String(s).replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
 const num=(san,from)=>san.map((s,i)=>{const k=i+from;return (k%2===0?(k/2+1)+'.\u00a0':(i===0?Math.floor(k/2)+1+'…\u00a0':''))+s;}).join(' ');
 const mv=(san,k)=>'<b>'+esc(num([san],k))+'</b>',line=(san,k)=>'<b>'+esc(num(san,k))+'</b>';
 const games=n=>n.toLocaleString()+(n===1?' game':' games');
 const list=a=>a.length<2?a.join(''):a.slice(0,-1).join(', ')+' and '+a[a.length-1];
 const ORD=['','','2nd','3rd','4th','5th','6th','7th','8th','9th','10th','11th','12th'];
 const pctTxt=(a,b)=>a/b<.01?'under 1%':a<b&&a/b>.99?'over 99%':Math.round(100*a/b)+'%';
 // shares that add up to 100 (largest remainder), so 28%, 55% and 18% never show as 101%
 const shares=a=>{const t=a.reduce((x,y)=>x+y,0),q=a.map(x=>100*x/t),r=q.map(Math.floor);let left=100-r.reduce((x,y)=>x+y,0);
  q.map((x,i)=>[x-r[i],i]).sort((x,y)=>y[0]-x[0]).forEach(([,i])=>{if(left>0){r[i]++;left--;}});return r;};
 function walk(uci){const p=Chess.Pos.fromFEN(Chess.START),san=[],fens=[p.toFEN()];
  for(const u of uci){const m=Chess.findMove(p,u);if(!m)break;san.push(Chess.san(p,m));p.make(m);fens.push(p.toFEN());}return {san,fens};}
 const sanAt=(fen,u)=>{const p=Chess.Pos.fromFEN(fen),m=Chess.findMove(p,u);return m?Chess.san(p,m):null;};
 // how much of a line to show: 6 moves, longer while the last one shown is a capture the other side can take back
 const pvLen=(fen,pv)=>{const p=Chess.Pos.fromFEN(fen);let n=0;for(const u of pv){const m=Chess.findMove(p,u);if(!m)break;const capd=!!p.b[(m>>7)&127];p.make(m);n++;
   if(n>=6&&!(capd&&p.legal().some(r=>((r>>7)&127)===((m>>7)&127))))break;if(n>=10)break;}return n;};
 const pvSan=(fen,pv,n)=>{const p=Chess.Pos.fromFEN(fen),o=[];for(const u of pv.slice(0,n)){const m=Chess.findMove(p,u);if(!m)break;o.push(Chess.san(p,m));p.make(m);}return o;};
 // an evaluation from White's side, as the boards show it: +0.4, −1.2, #3
 const evTxt=x=>x.mate!=null?'#'+(x.mate<0?'−':'')+Math.abs(x.mate):(x.cp<0?'−':'+')+Math.abs(x.cp/100).toFixed(2);
 const winOf=(x,s)=>TSC_GRADE.WIN(x.mate!=null?{type:'mate',val:x.mate*s}:{type:'cp',val:x.cp*s});
 function evWords(x){if(x.mate!=null)return side(x.mate>0?1:-1)+' has a forced mate in '+Math.abs(x.mate);
  const a=Math.abs(x.cp),w=side(x.cp>0?1:-1);
  return a<30?'level':a<100?'slightly better for '+w:a<250?'clearly better for '+w:'winning for '+w;}
 // the master moves of a position, most played first: [[uci, games, w, d, b], ...]
 const sorted=h=>h.list.slice().sort((a,b)=>b[1]-a[1]);
 // ---------- the pawns ----------
 function pawns(fen){const p=Chess.Pos.fromFEN(fen),W=[],B=[];for(let s=0;s<128;s++)if(ok(s)){if(p.b[s]===1)W.push(s);else if(p.b[s]===-1)B.push(s);}return {p,W,B};}
 const headOn=(W,B)=>W.filter(s=>B.includes(s+16));   // White pawns with a Black pawn straight in front: both are stuck
 const passed=(me,them,s)=>me.filter(x=>!them.some(t=>Math.abs((t&7)-(x&7))<=1&&(s>0?(t>>4)>(x>>4):(t>>4)<(x>>4))));
 const files=P=>new Set(P.map(s=>s&7));
 // squares a pawn of side s on x attacks
 const pawnHits=(x,s)=>[x+(s>0?15:-17),x+(s>0?17:-15)].filter(ok);
 // opposing pawns that can take each other right now: [[White pawn, Black pawn], ...]
 const tension=(W,B)=>{const o=[];for(const w of W)for(const t of pawnHits(w,1))if(B.includes(t))o.push([w,t]);return o;};
 // side s's pieces (not pawns or king) that an enemy pawn attacks: [[piece square, pawn square], ...]
 function hitByPawns(p,s){const o=[];for(let x=0;x<128;x++)if(ok(x)&&p.b[x]&&Math.sign(p.b[x])===s&&Math.abs(p.b[x])>1&&Math.abs(p.b[x])<6)
  for(let y=0;y<128;y++)if(ok(y)&&p.b[y]===-s&&pawnHits(y,-s).includes(x)){o.push([x,y]);break;}return o;}
 // side s's pieces that could take on square x (as if an enemy piece stood there and s were to move): their squares
 function guards(fen,x,s){const f=fen.split(' ');f[1]=s>0?'w':'b';f[3]='-';let Q;try{Q=Chess.Pos.fromFEN(f.join(' '));}catch(e){return [];}
  if(Math.abs(Q.b[x])===6)return [];Q.b[x]=-2*s;try{return Q.legal().filter(m=>((m>>7)&127)===x).map(m=>m&127);}catch(e){return [];}}
 const pieceOn=(p,x)=>{const v=Math.abs(p.b[x]);return v===1?'pawn on '+sq(x):NAME[v]+' on '+sq(x);};
 // what the piece on sq attacks as if its side moved again: enemy pieces (not pawns or king), most valuable first
 function targets(fen,at){const f=fen.split(' ');f[1]=f[1]==='w'?'b':'w';f[3]='-';let p;try{p=Chess.Pos.fromFEN(f.join(' '));}catch(e){return [];}
  if(p.inCheck())return [];return p.legal().filter(m=>(m&127)===at&&p.b[(m>>7)&127]).map(m=>({sq:(m>>7)&127,v:Math.abs(p.b[(m>>7)&127])})).filter(x=>x.v>1&&x.v<6).sort((a,b)=>VAL[b.v]-VAL[a.v]);}
 function material(p){let w=0,b=0;for(let s=0;s<128;s++)if(ok(s)){const v=p.b[s];if(v>0)w+=VAL[v];else if(v<0)b+=VAL[-v];}return w-b;}
 const matWords=d=>{const a=Math.abs(d);return side(d>0?1:-1)+' is '+(a===1?'a pawn':a===2?'two pawns':a===3?'a piece':a===4?'a piece and a pawn':a===5?'the exchange plus a pawn or a rook':a===9?'a queen':a+' points of material')+' up';};
 // The d- and e-pawns locked head to head: the chain points to the wing where each side usually plays, and the break
 // that attacks the base of the other side's chain. Said only when the pawn that would make the break is on the board.
 function lockedCentre(W,B,P){const lk=headOn(W,B).filter(s=>(s&7)===3||(s&7)===4);if(lk.length<2)return '';
  const wd=lk.find(s=>(s&7)===3),we=lk.find(s=>(s&7)===4),wHead=(wd>>4)>(we>>4)?wd:(we>>4)>(wd>>4)?we:null;
  let t='The centre is locked: White’s pawns on '+sq(wd)+' and '+sq(we)+' face Black’s on '+sq(wd+16)+' and '+sq(we+16)+', so none of the four pawns can move forward.';
  if(wHead==null)return t;
  const wWing=(wHead&7)===3?'queenside':'kingside',bWing=wWing==='queenside'?'kingside':'queenside';
  // the base of each chain is its back pawn; the break pawn hits it from the file on the far side of the head
  const bBase=wHead===wd?wd+16:we+16,wBase=wHead===wd?we:wd;   // Black's back pawn sits in front of White's head
  const wBreak=((bBase&7)===3?2:5)+((bBase>>4)-1)*16,bBreak=((wBase&7)===3?2:5)+((wBase>>4)+1)*16;
  // a break is real only when its square is free of pawns and a pawn of that side can walk up the file to it
  const all=W.concat(B),has=(Ps,brk,s)=>!all.includes(brk)&&Ps.some(x=>(x&7)===(brk&7)&&(s>0?(x>>4)<(brk>>4):(x>>4)>(brk>>4))&&
   !all.some(y=>y!==x&&(y&7)===(brk&7)&&(s>0?(y>>4)>(x>>4)&&(y>>4)<(brk>>4):(y>>4)<(x>>4)&&(y>>4)>(brk>>4))));
  // a piece standing on the pawn's way (or on the break square) has to move first
  const inWay=(Ps,brk,s)=>{if(!P)return null;const x=Ps.filter(x=>(x&7)===(brk&7)&&(s>0?(x>>4)<(brk>>4):(x>>4)>(brk>>4))).sort((a,b)=>s>0?b-a:a-b)[0];
   for(let y=x+16*s;s>0?y<=brk:y>=brk;y+=16*s)if(P.b[y])return y;return null;};
  const first=(y,s,brk)=>{const n=[];if(y!=null)n.push('the '+NAME[Math.abs(P.b[y])]+' on '+sq(y)+' has to move out of the way first');
   if(P){const fen=P.toFEN(),g=guards(fen,brk,-s);if(g.length)n.push(side(-s)+' guards '+sq(brk)+' with '+list(g.map(x=>'the '+pieceOn(P,x))));}
   return n.length?' ('+n.join('; ')+')':'';};
  const br=[];if(has(W,wBreak,1))br.push('White’s break is '+sq(wBreak)+', hitting '+sq(bBase)+first(inWay(W,wBreak,1),1,wBreak));if(has(B,bBreak,-1))br.push('Black’s break is …'+sq(bBreak)+', hitting '+sq(wBase)+first(inWay(B,bBreak,-1),-1,bBreak));
  if(br.length)t+=' The pawn break'+(br.length>1?'s':'')+''+' striking'+(br.length>1?'':'')+' at the base of the opposing pawn chain: '+br.join('; ')+'.';
  return t;}
 // ---------- what the move does on the board ----------
 function does(fenB,fenA,u,san,k){const B=pawns(fenB),A=pawns(fenA),s=k%2?-1:1,P=Chess.Pos.fromFEN(fenB),m=Chess.findMove(P,u);
  const from=m!=null?(m&127):null,to=m!=null?((m>>7)&127):null,pc=from!=null?Math.abs(P.b[from]):0,cap=to!=null?P.b[to]:0,me=side(s);
  let t;
  if(/^O-O-O/.test(san))t=me+' castles queenside: the king goes to '+(s>0?'c1':'c8')+' and the rook to '+(s>0?'d1':'d8');
  else if(/^O-O/.test(san))t=me+' castles kingside: the king goes to '+(s>0?'g1':'g8')+' and the rook to '+(s>0?'f1':'f8');
  else if(pc===1&&cap===0&&from!=null&&(from&7)!==(to&7))t=me+'’s pawn on '+sq(from)+' takes the pawn on '+sq(to-16*s)+' en passant: '+me+'’s pawn lands on '+sq(to)+' and the '+sq(to-16*s)+' pawn is removed. En passant is allowed only right after a pawn moves two squares and lands beside an enemy pawn';
  else if(cap)t=me+'’s '+(pc===1?'abcdefgh'[from&7]+'-pawn':NAME[pc])+' takes the '+NAME[Math.abs(cap)]+' on '+sq(to);
  else if(pc===1)t=me+'’s '+'abcdefgh'[from&7]+'-pawn goes to '+sq(to);
  else t=me+'’s '+NAME[pc]+' goes to '+(to!=null?sq(to):'?');
  if(/=/.test(san))t+=' and becomes a '+NAME[' PNBRQK'.indexOf(san.split('=')[1][0])];
  if(/#/.test(san)){let why='';const ks=(()=>{for(let x=0;x<128;x++)if(ok(x)&&A.p.b[x]===-6*s)return x;return -1;})();
   if(to!=null&&ks>=0&&Math.abs((ks&7)-(to&7))<=1&&Math.abs((ks>>4)-(to>>4))<=1){   // the checking piece stands next to the king: who guards it
    const f2=fenA.split(' ');f2[1]=s>0?'w':'b';f2[3]='-';try{const Q=Chess.Pos.fromFEN(f2.join(' '));Q.b[to]=-2*s;
     const g=Q.legal().filter(m=>((m>>7)&127)===to).map(m=>m&127).filter(x=>x!==to);if(g.length)why=' The '+NAME[Math.abs(A.p.b[g[0]])]+' on '+sq(g[0])+' guards '+sq(to)+', so '+side(-s)+'’s king cannot take on '+sq(to)+', and '+side(-s)+'’s king has no safe square.';}catch(e){}}
   return {t:t+'. '+san+' is checkmate.'+why,more:[]};}
  if(/\+/.test(san))t+=', with check';
  t+='.';
  // what it changes in the pawns: a centre that locks, a file that opens, a pawn that becomes passed
  const lockB=headOn(B.W,B.B).length,lockA=headOn(A.W,A.B),more=[];
  if(lockA.length>lockB&&(pc===1||cap===1)){const c=lockedCentre(A.W,A.B);if(c&&!lockedCentre(B.W,B.B))more.push(headOn(B.W,B.B).some(x=>(x&7)===3||(x&7)===4)?san+' locks the centre: the '+'abcdefgh'[to&7]+'-pawns now stand head to head, as the '+(('abcdefgh'[to&7])==='e'?'d':'e')+'-pawns already did, so no centre pawn can move forward.':san+' locks the centre: the d- and e-pawns can no longer move forward.');
   else{const nw=lockA.filter(x=>!headOn(B.W,B.B).includes(x));if(nw.length)more.push('Now the pawns on '+list(nw.map(x=>sq(x)+' and '+sq(x+16)))+' stand head to head, so neither pawn can move forward.');}}
  const fB=new Set([...files(B.W),...files(B.B)]),fA=new Set([...files(A.W),...files(A.B)]),op=[...fB].filter(f=>!fA.has(f)).sort();
  if(op.length)more.push(san+' opens the '+list(op.map(f=>'abcdefgh'[f]+'-file'))+': no pawn is left on the '+list(op.map(f=>'abcdefgh'[f]+'-file'))+'.');
  const mine=s>0?[A.W,A.B]:[A.B,A.W],was=s>0?[B.W,B.B]:[B.B,B.W],pa=passed(mine[0],mine[1],s).filter(x=>!passed(was[0],was[1],s).includes(x));
  if(pa.length)more.push('The pawn on '+list(pa.map(sq))+' is now passed: no '+side(-s)+' pawn stands ahead of '+list(pa.map(sq))+' on the same file or a file beside.');
  // threats: a pawn hitting a piece, or a piece hitting a more valuable one
  if(to!=null){const tg=targets(fenA,to).filter(x=>pc===1||VAL[x.v]>=VAL[pc]);
   if(tg.length)more.push(san+' attacks '+side(-s)+'’s '+list(tg.slice(0,2).map(x=>NAME[x.v]+' on '+sq(x.sq)))+'.');}
  // the mover's own pieces an enemy pawn attacks after the move (left there, or walked into it)
  const hb=hitByPawns(A.p,s),hw=hitByPawns(B.p,s).map(x=>x[0]);
  for(const [x,y] of hb.slice(0,2)){const q=x===to?from:x;more.push(me+'’s '+NAME[Math.abs(A.p.b[x])]+' on '+sq(x)+' is '+(hw.includes(q)&&x!==to?'still ':'')+'attacked by the pawn on '+sq(y)+(guards(fenA,x,s).length?'':', and nothing defends the '+NAME[Math.abs(A.p.b[x])]+' on '+sq(x))+'.');}
  if(hb.length&&to!=null){const tg2=targets(fenA,to).filter(x=>VAL[x.v]>=VAL[Math.abs(A.p.b[hb[0][0]])]);
   if(tg2.length)more.push(san+' is a counter-attack: if '+side(-s)+' takes the '+NAME[Math.abs(A.p.b[hb[0][0]])]+' on '+sq(hb[0][0])+', '+me+' can take the '+NAME[tg2[0].v]+' on '+sq(tg2[0].sq)+'.');}
  return {t,more};}
 // ---------- the story ----------
 // the story's sections ({k: from | move | now | next, h: heading, b: body}) and its closing lines; null for moves that do not play
 function build(f){
  const k=f.uci.length-1,{san,fens}=walk(f.uci);if(san.length!==f.uci.length)return null;
  const inNamed=!!f.named&&(f.named.at>k||f.named.ahead>0);let isBook=inNamed;   // named-line moves are Book, as the boards grade them
  const left=f.road.findIndex((r,i)=>i<k&&r&&r.tot&&r.g===0);   // the move that left every master game, if one did
  const s=k%2?-1:1,me=side(s),secs=[],tail=[],P=(key,h,ps)=>{ps=ps.filter(Boolean);if(ps.length)secs.push({k:key,h,b:ps.map(p=>'<p class="note">'+p+'</p>').join('')});};
  // 1. Where it came from
  {const ps=[],at=f.named?f.named.at:0;
   const ahead=f.named&&f.named.ahead||0;
   if(f.named&&at>k)ps.push('The game is in the named line <strong>'+esc(f.named.name)+'</strong>'+(ahead?', and '+(ahead===1?'1 more named line goes':ahead.toLocaleString()+' more named lines go')+' on from <strong>'+esc(f.named.name)+'</strong>':'')+'.');
   else if(ahead)ps.push('The game is on the way to '+(ahead===1?'1 named line':ahead.toLocaleString()+' named lines')+(f.named.next&&f.named.next.length?(f.named.next.length===ahead?': <strong>':', such as <strong>')+f.named.next.map(esc).join('</strong> and <strong>')+'</strong>':'')+(f.named&&at>0?'. The last name so far is <strong>'+esc(f.named.name)+'</strong>, at '+mv(san[at-1],at-1):'')+'.');
   else if(f.named&&at>0)ps.push('<strong>'+esc(f.named.name)+'</strong> is the last named line so far. <strong>'+esc(f.named.name)+'</strong> ends with '+mv(san[at-1],at-1)+'.');
   else if(k>0)ps.push('No named line starts with '+mv(san[0],0)+'.');
   // the master moves after the names, up to this move: how many games still followed, and where they stopped
   if(at<=k&&!ahead){let j=at;const run=[];while(j<k&&f.road[j]&&f.road[j].g>0){run.push(j);j++;}
    if(run.length){const g0=f.road[run[0]].g,g1=f.road[run[run.length-1]].g;
     ps.push((at>0?'After <strong>'+esc(f.named.name)+'</strong>, masters went on with ':'Masters played ')+line(san.slice(run[0],j),run[0])+(run.length>1?'. Masters played '+mv(san[run[0]],run[0])+' in '+games(g0)+' and '+mv(san[j-1],j-1)+' in '+games(g1)+'.':', in '+games(g0)+'.'));
     const rare=run.filter(i=>!f.road[i].book),why=i=>{const r=f.road[i];return mv(san[i],i)+' ('+(r.g<20?'only '+games(r.g)+'; Book needs 20':r.g.toLocaleString()+' of '+(r.capped?'at least ':'')+games(r.tot)+', '+(r.g/r.tot<.01?'under 1%':Math.round(100*r.g/r.tot)+'%')+'; Book needs 5%')+')';};
     if(rare.length)ps.push((rare.length<run.length?'Not Book among the master moves: ':'Not Book: ')+list(rare.map(why))+'.');}
    if(j<k){const r=f.road[j];
     ps.push(r&&r.tot?mv(san[j],j)+' left the master games: '+(r.capped?mv(san[j],j)+' is not among the 12 moves masters played most from the position before '+mv(san[j],j)+' (at least '+games(r.tot)+').':'none of the '+games(r.tot)+' that reached the position before '+mv(san[j],j)+' played '+mv(san[j],j)+'.')+' The moves after '+mv(san[j],j)+' are yours or Stockfish’s.':'From '+mv(san[j],j)+' on, the moves go past the master games Chess Atlas collected, so Chess Atlas can’t say how often masters played the moves from '+mv(san[j],j)+' on.');}}
   P('from','Where the line came from',ps);}
  // 2. This move
  {const ps=[],d=does(fens[k],fens[k+1],f.uci[k],san[k],k),h=f.here;
   ps.push([d.t].concat(d.more).join(' '));
   if(h&&h.tot){const L=sorted(h),i=L.findIndex(x=>x[0]===f.uci[k]||sanAt(fens[k],x[0])===san[k]),x=L[i];
    if(x&&x[1]>0){const share=Math.round(100*x[1]/h.tot),S=shares([x[2],x[3],x[4]]),res=x[1]<100?'White won '+x[2]+', drew '+x[3]+' and lost '+x[4]:'White won '+S[0]+'%, drew '+S[1]+'% and lost '+S[2]+'%';
     ps.push('Masters played '+mv(san[k],k)+' in '+x[1].toLocaleString()+' of '+(h.capped?'at least ':'the ')+games(h.tot)+' that reached the position before '+mv(san[k],k)+' ('+(h.capped?'about ':'')+pctTxt(x[1],h.tot)+'): '+(i===0?'the masters’ most played move':'the masters’ '+ORD[i+1]+' choice, after '+list(L.slice(0,Math.min(i,3)).map(y=>mv(sanAt(fens[k],y[0]),k)+' ('+y[1].toLocaleString()+')').concat(i>3?[(i-3)+' other move'+(i>4?'s':'')]:[])))+'. '+res+'.');
     const book=TSC_GRADE.masterBookOf(L.map(y=>[y[0],y[1]]),x[0]);if(book)isBook=true;
     if(!inNamed)ps.push(book?mv(san[k],k)+' is <strong>Book</strong>: masters play '+mv(san[k],k)+' in 20 or more games and in 5% or more of the games from the position before '+mv(san[k],k)+'.':mv(san[k],k)+' is not Book: Book needs '+(x[1]<20?'20 master games ('+mv(san[k],k)+' has '+x[1]+')':'5% of the games from the position before '+mv(san[k],k)+' ('+mv(san[k],k)+' has '+pctTxt(x[1],h.tot)+')')+'.');}
    else ps.push((h.capped?mv(san[k],k)+' is not among the 12 moves masters played most from the position before '+mv(san[k],k)+' (at least '+games(h.tot)+').':'None of the '+games(h.tot)+' masters played from the position before '+mv(san[k],k)+' continued with '+mv(san[k],k)+'.')+' Masters’ most played moves: '+list(L.slice(0,3).map(y=>mv(sanAt(fens[k],y[0]),k)+' ('+y[1].toLocaleString()+')'))+(L.length>3?', and '+(L.length-3)+' other move'+(L.length>4?'s':'')+' in '+games(L.slice(3).reduce((a,y)=>a+y[1],0)):'')+'.');}
   else if(h===null)ps.push(left>=0?'No master game reached the position before '+mv(san[k],k)+' by the same move order.':'Chess Atlas’s master games do not reach the position before '+mv(san[k],k)+', so Chess Atlas can’t say how often masters played '+mv(san[k],k)+'.');
   if(f.before&&f.before.lines&&f.before.lines.length){const L=f.before.lines,i=L.findIndex(l=>sanAt(fens[k],l.pv[0])===san[k]),best=L[0],bs=sanAt(fens[k],best.pv[0]);
    let st,mine=null;
    if(i===0){st=mv(san[k],k)+' is Stockfish’s best move.';mine=best;}
    else if(i>0){st=mv(san[k],k)+' is Stockfish’s '+ORD[i+1]+' choice ('+evTxt(L[i])+'); Stockfish’s best is '+mv(bs,k)+' ('+evTxt(best)+').';mine=L[i];}
    else{const a=f.after&&f.after.lines&&f.after.lines[0];const q=!!(f.after&&f.after.quick);st=mv(san[k],k)+' is not in Stockfish’s top '+L.length+'. Stockfish’s best is '+mv(bs,k)+' ('+evTxt(best)+')'+(a?'; after '+mv(san[k],k)+' Stockfish gives '+evTxt(a)+(q?' at a first look. '+mv(san[k],k)+' gets a grade when Stockfish finishes.':'.'):'.');mine=a&&!q?a:null;}
    if(mine&&i!==0&&!isBook){const drop=Math.max(0,winOf(best,s)-winOf(mine,s)),g=TSC_GRADE.byDrop(drop);
     st+=' Graded <strong>'+g[0].toUpperCase()+g.slice(1)+'</strong>: next to '+mv(bs,k)+', '+mv(san[k],k)+' costs '+me+' '+(drop<1?'less than 1%':'about '+Math.round(drop)+'%')+' in winning chances.';
     const a=f.after&&f.after.lines&&f.after.lines[0],Q=Chess.Pos.fromFEN(fens[k+1]),r=a&&Chess.findMove(Q,a.pv[0]),c=r!=null&&r!==false?Q.b[(r>>7)&127]:0;
     if((g==='mistake'||g==='blunder')&&c&&Math.abs(c)>1)st+=' Stockfish’s answer takes '+me+'’s '+NAME[Math.abs(c)]+': '+mv(sanAt(fens[k+1],a.pv[0]),k+1)+'.';}
    ps.push(st);}
   else if(f.pendingBefore)ps.push('Stockfish is looking at the position before '+mv(san[k],k)+'…');
   if(inNamed)ps.push(mv(san[k],k)+' is <strong>Book</strong>: the named lines include '+mv(san[k],k)+'.');
   P('move','This move: <span class="mv">'+esc(num([san[k]],k))+'</span>',ps);}
  // 3. The position now
  const end=Chess.status(Chess.Pos.fromFEN(fens[k+1]));
  {const ps=[],A=pawns(fens[k+1]),a=f.after&&f.after.lines&&f.after.lines[0],md=material(A.p);
   if(end.over)ps.push(end.type==='mate'?'Checkmate: '+me+' wins.':'The game is drawn'+(end.type==='stalemate'?' by stalemate: '+side(-s)+' has no legal move and is not in check.':'.'));
   // material, and whether the side to move can take straight back on the square just moved to
   const P2=Chess.Pos.fromFEN(fens[k+1]),m2=Chess.findMove(Chess.Pos.fromFEN(fens[k]),f.uci[k]),to2=m2!=null?(m2>>7)&127:-1,
    back=md&&!end.over&&P2.legal().some(m=>((m>>7)&127)===to2),mat=md&&!end.over?' '+matWords(md)+(back?' for now: '+side(-s)+' can take back on '+sq(to2):'')+'.':'';
   if(a&&!end.over)ps.push('Stockfish'+(f.after.quick?' (a first look; still thinking)':'')+': '+evWords(a)+' ('+evTxt(a)+', from White’s side).'+mat);
   else if(mat)ps.push(mat.trim());
   if(!end.over){const lc=lockedCentre(A.W,A.B,A.p);if(lc)ps.push(lc);
   const all=new Set([...files(A.W),...files(A.B)]),op=[0,1,2,3,4,5,6,7].filter(x=>!all.has(x));
   if(op.length&&op.length<6)ps.push('Open file'+(op.length>1?'s':'')+' (no pawns at all): '+list(op.map(x=>'abcdefgh'[x]))+'. Rooks are strongest on open files.');
   const fw=files(A.W),fb=files(A.B),hw=[...fb].filter(x=>!fw.has(x)).sort(),hbk=[...fw].filter(x=>!fb.has(x)).sort();
   if((hw.length||hbk.length)&&hw.length+hbk.length<=4)ps.push('Half-open files (files with only the opponent’s pawn, good for rooks): '+[hw.length?'for White the '+list(hw.map(x=>'abcdefgh'[x]+'-file')):'',hbk.length?'for Black the '+list(hbk.map(x=>'abcdefgh'[x]+'-file')):''].filter(Boolean).join('; ')+'.');
   const tn=tension(A.W,A.B);if(tn.length&&tn.length<=3)ps.push('Pawns that can take each other now: '+list(tn.map(([w,b])=>sq(w)+' and '+sq(b)))+'.');}
   const pw=passed(A.W,A.B,1),pb=passed(A.B,A.W,-1);
   if(pw.length||pb.length)ps.push('Passed pawns: '+[pw.length?'White '+list(pw.map(sq)):'',pb.length?'Black '+list(pb.map(sq)):''].filter(Boolean).join('; ')+'.');
   P('now','The position now',ps);}
  // 4. What comes next
  if(!end.over){const ps=[],n=f.next,them=side(-s);
   if(n&&n.tot){const L=sorted(n).slice(0,3);if(L.length)ps.push('Masters’ most played replies: '+list(L.map((y,i)=>mv(sanAt(fens[k+1],y[0]),k+1)+' ('+games(y[1])+')'))+'.');}
   else if(f.here&&f.here.tot){const x=sorted(f.here).find(y=>sanAt(fens[k],y[0])===san[k]);if(x&&x[1]>0)ps.push('Masters reached the position after '+mv(san[k],k)+' in '+games(x[1])+', but the masters’ next moves are not in Chess Atlas’s data.');}
   if(f.after&&f.after.lines&&f.after.lines.length)ps.push('Stockfish’s choices for '+them+(f.after.quick?' so far':'')+': '+list(f.after.lines.map(l=>mv(sanAt(fens[k+1],l.pv[0]),k+1)+' ('+evTxt(l)+')'))+'.'+(f.after.lines[0].pv.length>2?' Stockfish’s main line: '+line(pvSan(fens[k+1],f.after.lines[0].pv,pvLen(fens[k+1],f.after.lines[0].pv)),k+1)+'.':''));
   else if(f.pendingAfter)ps.push('Stockfish is looking at the position after '+mv(san[k],k)+'…');
   P('next','What comes next',ps);}
  // further reading: Wikibooks' Chess Opening Theory, written by people (plans and ideas the data above cannot give);
  // its page for this position, or the deepest one on the way here. Nothing from it is quoted in the story.
  const wb=typeof TSC_WIKIBOOKS!=='undefined'?TSC_WIKIBOOKS.page(san):null;
  if(wb)tail.push('<p class="note">Read more: <a href="'+esc(wb.url)+'" target="_blank" rel="noopener">Wikibooks’ Chess Opening Theory</a> '+
   (wb.exact?'has a page on the position after '+mv(san[k],k)+'.':'has a page on the position after '+mv(san[wb.moves-1],wb.moves-1)+', the last Wikibooks page on the way to '+mv(san[k],k)+'.')+'</p>');
  tail.push('<p class="src">From: the named lines (Lichess’s opening list) · Lichess’s masters database (over-the-board games between strong players)'+(f.engine?' · '+esc(f.engine):'')+'. Scores are from White’s side: + is better for White.</p>');
  return {secs,tail};}
 // the story as HTML. Sections that say exactly what the move before's story said fold into one line under what is new
 // (this move first); with nothing repeated, the sections keep their reading order
 function tell(f){const A=build(f);if(!A)return '';let B=null;if(f.prev&&f.prev.uci&&f.prev.uci.length){try{B=build(f.prev);}catch(e){B=null;}}
  const same=x=>x.k!=='move'&&!!B&&B.secs.some(y=>y.k===x.k&&y.b===x.b),H=x=>'<h3>'+x.h+'</h3>'+x.b,old=A.secs.filter(same);
  if(!old.length)return A.secs.map(H).join('')+A.tail.join('');
  const nw=A.secs.filter(x=>!same(x)).sort((a,b)=>(b.k==='move')-(a.k==='move'));
  return nw.map(H).join('')+'<details class="same"><summary>Same as the move before: '+old.map(x=>x.h.toLowerCase()).join(', ')+'</summary>'+old.map(H).join('')+'</details>'+A.tail.join('');}
 return {tell,lockedCentre:(fen)=>{const A=pawns(fen);return lockedCentre(A.W,A.B,A.p);}};
})();
if(typeof module!=='undefined')module.exports=TSC_STORY;

;
/* New moves (shared with Chess Atlas, copied into its build like skin.js). A new move is the first move of a game that
   leaves every named line and master game: the position before it is known, the move is not. Each one is kept on this
   device with the line that led to it, what was played after it (up to AFTER plies), how often it came up and, once an
   engine has looked, how good it was. Sites call log() / extend() / note(); open() shows the list and its exports
   (PGN with the novelty mark $146, CSV, JSON). Needs Chess (chess.js) and TSC_GRADE (gradecore.js). */
const TSC_NEWMOVES=(function(){
 const KEY='tsc_newmoves_v1',ON_KEY='tsc_newmoves_on_v1',MAX=2000,AFTER=16;
 // read again before every change, so two tabs of the site never write over each other's moves
 let L=[];const load=()=>{try{const v=JSON.parse(localStorage.getItem(KEY)||'[]');L=Array.isArray(v)?v:[];}catch(e){}};load();
 let on=true;try{on=localStorage.getItem(ON_KEY)!=='off';}catch(e){}
 const subs=[],save=()=>{try{localStorage.setItem(KEY,JSON.stringify(L));}catch(e){}},emit=x=>{for(const f of subs)try{f(x);}catch(e){}};
 const byId=id=>L.find(e=>e.id===id)||null;
 // SAN for a line of UCI moves from the start, and the position before its last move; null if a move is illegal
 function walk(uci,from){const p=Chess.Pos.fromFEN(from||Chess.START),san=[];let fen=p.toFEN();
  for(let i=0;i<uci.length;i++){if(i===uci.length-1)fen=p.toFEN();const m=Chess.findMove(p,uci[i]);if(!m)return null;san.push(Chess.san(p,m));p.make(m);}
  return {san,fen,end:p.toFEN()};}
 const num=(san,from)=>san.map((s,i)=>{const k=i+from;return (k%2===0?(k/2+1)+'. ':i===0?Math.floor(k/2)+1+'... ':'')+s;}).join(' ');
 const evTxt=(v,ascii)=>!v?'':v.mate!=null?(v.mate<0?'-':'')+'#'+Math.abs(v.mate):(v.cp>=0?'+':ascii?'-':'−')+(Math.abs(v.cp)/100).toFixed(1);
 const NAMES={best:'Best',excellent:'Excellent',good:'Good',inaccuracy:'Inaccuracy',mistake:'Mistake',blunder:'Blunder',miss:'Miss',great:'Great',brilliant:'Brilliant',book:'Book'};

 /* o: {site, line (UCI from the start, ending with the new move), by ('you' | 'bot' | 'opponent'), eco, opening (the
    last named line it passed), games (master games at the position before)}. The same new move again counts up. */
 function log(o){if(!on||!o||!o.line||!o.line.length)return null;load();const id=o.line.join(' '),now=new Date().toISOString();let e=byId(id);
  if(e){e.n++;e.t1=now;if(o.by==='you')e.by='you';L.splice(L.indexOf(e),1);L.unshift(e);save();emit({type:'again',e});return e;}
  const w=walk(o.line);if(!w)return null;
  e={id,site:o.site||'',by:o.by||'you',t0:now,t1:now,n:1,ply:o.line.length-1,line:o.line.slice(),san:w.san,fen:w.fen,eco:o.eco||'',opening:o.opening||'',games:o.games||0,after:[],afterSan:[]};
  L.unshift(e);if(L.length>MAX)L.length=MAX;save();emit({type:'new',e});return e;}
 // what was played after the new move (the latest game's, up to AFTER plies)
 function extend(id,more){load();const e=byId(id);if(!e||!more)return;more=more.slice(0,AFTER);if(more.join(' ')===e.after.join(' '))return;
  if(more.length<e.after.length&&e.after.slice(0,more.length).join(' ')===more.join(' '))return;   // a shorter stretch of the same game: keep the longer
  const w=walk(more,walk(e.line).end);if(!w)return;e.after=more.slice();e.afterSan=w.san;save();emit({type:'extend',e});}
 /* an engine's word on it. x.before / x.after: {cp, mate} from White's side, the best line before the move and the
    position after it; or x.g (a site's own grade) with x.wBest / x.wPlay (the mover's winning chances, 0-100). */
 function note(id,x){load();const e=byId(id);if(!e||!x)return;
  if(x.before)e.best=x.before;if(x.after)e.ev=x.after;
  if(x.g){e.g=x.g;if(x.wBest!=null){e.wBest=Math.round(x.wBest);e.wPlay=Math.round(x.wPlay);}else{delete e.wBest;delete e.wPlay;}e.gBy='site';}
  else if(e.gBy!=='site'&&e.best&&e.ev){const s=e.ply%2?-1:1,W=v=>TSC_GRADE.WIN(v.mate!=null?{type:'mate',val:s*v.mate}:{type:'cp',val:s*v.cp});
   e.wBest=Math.round(W(e.best));e.wPlay=Math.round(W(e.ev));e.g=TSC_GRADE.byDrop(Math.max(0,e.wBest-e.wPlay));e.gBy='engine';}
  save();emit({type:'note',e});}
 function remove(id){load();const i=L.findIndex(e=>e.id===id);if(i<0)return;L.splice(i,1);save();emit({type:'remove'});}
 function clear(){L=[];save();emit({type:'clear'});}

 // ---- exports
 const day=t=>(t||'').slice(0,10).replace(/-/g,'.')||'????.??.??';
 const esc=s=>String(s).replace(/[\\"]/g,'\\$&');
 function about(e){const b=[];b.push('New move'+(e.by==='bot'?' (Stockfish, playing you)':e.by==='opponent'?' (your opponent)':''));
  if(e.n>1)b.push('played '+e.n+' times');if(e.games)b.push(e.games+' master games reached the position before');
  if(e.g)b.push((NAMES[e.g]||e.g)+(e.ev?' '+evTxt(e.ev,1):''));else if(e.ev)b.push('Stockfish '+evTxt(e.ev,1));return b.join('; ');}
 // lines of at most 80 characters, never parting a move number from its move
 function wrap(t){const out=[];let line='';for(const w of t.split(' ').reduce((a,x)=>{if(a.length&&/^\d+\.(\.\.)?$/.test(a[a.length-1]))a[a.length-1]+=' '+x;else a.push(x);return a;},[])){if(line&&line.length+1+w.length>79){out.push(line);line=w;}else line=line?line+' '+w:w;}if(line)out.push(line);return out.join('\n');}
 function pgnOf(e){const h=[['Event','New move'],['Site',e.site||'?'],['Date',day(e.t0)],['Round','-'],['White','?'],['Black','?'],['Result','*']];
  if(e.eco)h.push(['ECO',e.eco]);if(e.opening)h.push(['Opening',e.opening]);h.push(['PlyCount',String(e.line.length+e.after.length)]);
  const u=e.san.concat(e.afterSan).map((s,i)=>(i%2===0?(i/2+1)+'. ':'')+s),k=e.ply+1;
  u[e.ply]+=' $146 {'+about(e).replace(/[{}]/g,'')+'}';
  if(k<u.length&&k%2===1)u[k]=Math.floor(k/2)+1+'... '+u[k];   // after a comment, Black's move takes its number again
  const body=u.concat('*').join(' ');
  return h.map(([k,v])=>'['+k+' "'+esc(v)+'"]').join('\n')+'\n\n'+wrap(body)+'\n';}
 const pgn=list=>(list||L).map(pgnOf).join('\n');
 const cell=v=>{v=v==null?'':String(v);return /[",\n]/.test(v)?'"'+v.replace(/"/g,'""')+'"':v;};
 function csv(list){const cols=['first_seen','last_seen','times','site','played_by','eco','opening','move_number','new_move','line','line_uci','fen_before','master_games_before','grade','eval_after','mate_after','win_before','win_after','played_after'];
  const rows=(list||L).map(e=>[e.t0,e.t1,e.n,e.site,e.by,e.eco,e.opening,Math.floor(e.ply/2)+1,num([e.san[e.ply]],e.ply),num(e.san,0),e.line.join(' '),e.fen,e.games,e.g?NAMES[e.g]||e.g:'',e.ev&&e.ev.mate==null?(e.ev.cp/100).toFixed(2):'',e.ev&&e.ev.mate!=null?e.ev.mate:'',e.wBest,e.wPlay,e.afterSan.length?num(e.afterSan,e.ply+1):'']);
  return '\ufeff'+[cols].concat(rows).map(r=>r.map(cell).join(',')).join('\r\n')+'\r\n';}
 const json=list=>JSON.stringify({format:'newmoves',version:1,exported:new Date().toISOString(),moves:list||L},null,1);
 function download(text,ext,type){const name='new-moves-'+new Date().toISOString().slice(0,10)+'.'+ext,a=document.createElement('a');
  a.href=URL.createObjectURL(new Blob([text],{type:type+';charset=utf-8'}));a.download=name;document.body.appendChild(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(a.href),4000);return name;}

 // ---- the little notice when one is logged (click: the list)
 let pillT=0;
 function pill(e){let p=document.getElementById('nmPill');
  if(!p){p=document.createElement('button');p.type='button';p.id='nmPill';p.setAttribute('aria-live','polite');p.addEventListener('click',()=>{p.classList.remove('on');S.open();});document.body.appendChild(p);css();}
  p.innerHTML='<i></i><span>New move logged: <b></b></span><u>View</u>';p.querySelector('b').textContent=num([e.san[e.ply]],e.ply);
  const bar=document.querySelector('header')||document.getElementById('top');p.style.top=Math.max(8,Math.round(bar?bar.getBoundingClientRect().bottom+8:8))+'px';   // just under the site's top bar: it covers no panel text
  p.classList.add('on');clearTimeout(pillT);pillT=setTimeout(()=>p.classList.remove('on'),4200);}

 let styled=false;
 function css(){if(styled)return;styled=true;const st=document.createElement('style');st.textContent=
  '#nmDlg{border:1px solid var(--line,#3a4048);border-radius:14px;padding:0;background:var(--panel,#161b20);color:var(--text,#e6e6e3);width:min(680px,94vw);max-height:86vh}#nmDlg::backdrop{background:#0006}'+
  '.nm-dlg{padding:20px 22px 18px;position:relative;display:flex;flex-direction:column;gap:10px;max-height:calc(86vh - 2px);box-sizing:border-box}.nm-dlg h2{margin:0;font:800 18px system-ui;outline:none}.nm-n{margin:0;font-size:13px;opacity:.75;line-height:1.4}'+
  '.nm-x{position:absolute;right:12px;top:10px;border:0;background:none;font-size:22px;color:inherit;opacity:.7;cursor:pointer}'+
  '.nm-bar{display:flex;flex-wrap:wrap;gap:6px;align-items:center}.nm-bar button,.nm-row button{appearance:none;border:1px solid var(--line,#3a4048);border-radius:8px;background:none;color:inherit;font:600 12.5px system-ui;padding:6px 10px;cursor:pointer;transition:border-color .12s,background .12s}'+
  '.nm-bar button:hover,.nm-row button:hover{border-color:var(--accent,#e8b34a)}.nm-bar button:disabled{opacity:.4;cursor:default;border-color:var(--line,#3a4048)}.nm-bar .nm-sp{flex:1}.nm-bar .nm-warn{border-color:#d0623f;color:#e07a55}'+
  '.nm-on{display:flex;align-items:center;gap:7px;font:600 13px system-ui;cursor:pointer}.nm-on input{accent-color:var(--accent,#e8b34a);width:16px;height:16px;margin:0}'+
  '.nm-list{overflow:auto;min-height:60px;border-top:1px solid var(--line,#3a4048);margin:0;padding:0;list-style:none}'+
  '.nm-row{display:grid;grid-template-columns:1fr auto;gap:4px 12px;padding:10px 2px;border-bottom:1px solid var(--line,#3a404880)}.nm-row .nm-m{font:700 15px system-ui;cursor:pointer}.nm-row .nm-m:hover{color:var(--accent,#e8b34a)}'+
  '.nm-row .nm-l{grid-column:1;font:12.5px ui-monospace,Consolas,monospace;opacity:.72;overflow-wrap:anywhere}.nm-row .nm-l b{opacity:1;color:var(--text,#e6e6e3);font-weight:800}.nm-row .nm-i{grid-column:1;font-size:12px;opacity:.65}'+
  '.nm-row .nm-a{grid-column:2;grid-row:1/4;display:flex;flex-direction:column;align-items:flex-end;gap:6px}.nm-row .nm-a button{padding:3px 8px;font-size:12px}'+
  '.nm-g{display:inline-block;font:700 11px system-ui;letter-spacing:.04em;border-radius:5px;padding:2px 6px;margin-left:8px;vertical-align:2px;background:#8883}'+
  '.nm-g.best,.nm-g.excellent,.nm-g.great,.nm-g.brilliant{background:#3d9a5a33;color:#5cc27c}.nm-g.good{background:#5b8fd933;color:#7ea8ea}.nm-g.inaccuracy{background:#d9b44a33;color:#e0bf5a}.nm-g.mistake,.nm-g.miss{background:#e0884033;color:#ec9a55}.nm-g.blunder{background:#d0503f33;color:#ea6b5a}'+
  '.nm-empty{padding:26px 6px;text-align:center;opacity:.65;font-size:13.5px;line-height:1.5}'+
  '#nmPill{position:fixed;left:50%;top:72px;max-width:calc(100vw - 24px);z-index:9999;display:flex;align-items:center;gap:10px;border:1px solid var(--line,#3a4048);border-radius:999px;background:var(--panel,#161b20);color:var(--text,#e6e6e3);font:13px system-ui;padding:8px 14px 8px 12px;box-shadow:0 6px 22px #0005;cursor:pointer;opacity:0;transform:translate(-50%,-10px);pointer-events:none;white-space:nowrap;transition:opacity .18s,transform .18s}'+
  '#nmPill.on{opacity:1;transform:translate(-50%,0);pointer-events:auto}#nmPill i{width:9px;height:9px;border-radius:50%;background:var(--accent,#e8b34a);box-shadow:0 0 0 4px #e8b34a33}#nmPill u{text-decoration:none;font-weight:700;color:var(--accent,#e8b34a)}'+
  '@media(max-width:520px){.nm-bar .nm-sp{flex-basis:100%;height:0}.nm-row .nm-a{grid-row:auto;grid-column:1;flex-direction:row;align-items:center}}'+
  '@media(prefers-reduced-motion:reduce){#nmPill{transition:none}}';
  document.head.appendChild(st);}

 // ---- the list
 const S={
  log,extend,note,remove,clear,pgn,csv,json,list:()=>L.slice(),get:byId,
  get enabled(){return on;},setOn(v){on=!!v;try{localStorage.setItem(ON_KEY,on?'on':'off');}catch(e){}emit({type:'on'});},
  on(f){subs.push(f);},
  onOpen:null,   // a site's way to show a new move's line on its board: (uci) => true when it did
  notify(e){if(e&&e.by==='you')pill(e);},
  open(){css();let d=document.getElementById('nmDlg');
   if(!d){d=document.createElement('dialog');d.id='nmDlg';d.setAttribute('aria-labelledby','nmT');
    d.innerHTML='<div class="nm-dlg"><button type="button" class="nm-x" aria-label="Close">&times;</button><h2 id="nmT" tabindex="-1">New moves</h2>'+
     '<p class="nm-n">Moves played past every named line and master game: the first move of a game that leaves known theory, with the line before it and what followed. Kept on this device. Export them as PGN for any chess program, or as CSV or JSON for a spreadsheet or script.</p>'+
     '<div class="nm-bar"><label class="nm-on"><input type="checkbox" class="nm-tg"> Log new moves</label><span class="nm-sp"></span>'+
     '<button type="button" data-x="pgn">Download PGN</button><button type="button" data-x="csv">CSV</button><button type="button" data-x="json">JSON</button><button type="button" data-x="copy">Copy PGN</button><button type="button" data-x="clear">Clear</button></div>'+
     '<ul class="nm-list"></ul></div>';
    document.body.appendChild(d);
    d.querySelector('.nm-tg').addEventListener('change',e=>S.setOn(e.target.checked));
    d.addEventListener('close',()=>{clearArm();});
    d.addEventListener('click',e=>{if(e.target===d||e.target.closest('.nm-x'))return d.close();
     const x=e.target.closest('[data-x]');if(x){act(x);return;}
     const r=e.target.closest('[data-del]');if(r){remove(r.dataset.del);fill();return;}
     const o=e.target.closest('[data-open]');if(o)show(o);});
    d.addEventListener('keydown',e=>{const o=e.key==='Enter'||e.key===' '?e.target.closest('[data-open]'):null;if(o){e.preventDefault();show(o);}});}
   function show(o){const en=S.onOpen&&byId(o.dataset.open);if(en&&S.onOpen(en.line.concat(en.after))!==false)d.close();}
   let armT=0;function clearArm(){const c=d.querySelector('[data-x=clear]');if(c){c.textContent='Clear';c.classList.remove('nm-warn');delete c.dataset.armed;}clearTimeout(armT);}
   function act(b){const x=b.dataset.x;if(!L.length)return;
    if(x==='pgn')download(pgn(),'pgn','application/x-chess-pgn');else if(x==='csv')download(csv(),'csv','text/csv');else if(x==='json')download(json(),'json','application/json');
    else if(x==='copy'){const t=pgn(),done=()=>{b.textContent='Copied';setTimeout(()=>b.textContent='Copy PGN',1400);};
     if(navigator.clipboard&&navigator.clipboard.writeText)navigator.clipboard.writeText(t).then(done,()=>download(t,'pgn','application/x-chess-pgn'));else download(t,'pgn','application/x-chess-pgn');}
    else if(x==='clear'){if(b.dataset.armed){clear();clearArm();fill();return;}   // a second click within 3 s clears; nothing else asks
     b.dataset.armed='1';b.textContent='Clear all '+L.length+'? Click again';b.classList.add('nm-warn');clearTimeout(armT);armT=setTimeout(clearArm,3000);}}
   function fill(){const ul=d.querySelector('.nm-list');d.querySelector('.nm-tg').checked=on;
    d.querySelectorAll('.nm-bar [data-x]').forEach(b=>b.disabled=!L.length);
    d.querySelector('#nmT').textContent=L.length?'New moves ('+L.length+')':'New moves';
    if(!L.length){ul.innerHTML='<li class="nm-empty">None yet. Play on past the known moves and the first move that leaves them lands here.</li>';return;}
    const h=s=>String(s).replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
    ul.innerHTML=L.map(e=>{const mv=num([e.san[e.ply]],e.ply),from=Math.max(0,e.ply-6),more=e.afterSan.length>6;
     // one numbered line: the last few moves before it, the new move in bold, the first few after it
     const seq=e.san.slice(from).concat(e.afterSan.slice(0,6)).map((x,i)=>{const k=i+from;return (k%2===0?(k/2+1)+'. ':i===0?Math.floor(k/2)+1+'... ':'')+x;}),
      at=e.ply-from,line=(from?'… ':'')+seq.map((x,i)=>i===at?'<b>'+h(x)+'</b>':h(x)).join(' ')+(more?' …':'');
     const g=e.g?'<span class="nm-g '+h(e.g)+'">'+h(NAMES[e.g]||e.g)+(e.ev?' '+evTxt(e.ev):'')+'</span>':e.ev?'<span class="nm-g">'+evTxt(e.ev)+'</span>':'';
     const info=[e.opening?h((e.eco?e.eco+' ':'')+e.opening):'',e.by==='bot'?'Stockfish played it':e.by==='opponent'?'Your opponent played it':'',e.n>1?'played '+e.n+' times':'',e.games?e.games.toLocaleString()+' master games before it':'',h(e.site),h(new Date(e.t1).toLocaleDateString())].filter(Boolean).join(' · ');
     return '<li class="nm-row"><span class="nm-m"'+(S.onOpen?' data-open="'+h(e.id)+'" role="button" tabindex="0" title="Show it on the board"':'')+'>'+h(mv)+g+'</span>'+
      '<span class="nm-l">'+line+'</span><span class="nm-i">'+info+'</span>'+
      '<span class="nm-a"><button type="button" data-del="'+h(e.id)+'" aria-label="Remove '+h(mv)+'">Remove</button></span></li>';}).join('');}
   d._fill=fill;fill();if(!d.open){d.showModal();d.querySelector('#nmT').focus();}}   // focus on the title: the close button is not lit up on opening
 };
 // the list stays current while it is open
 subs.push(()=>{const d=document.getElementById('nmDlg');if(d&&d.open&&d._fill)d._fill();});
 // another tab changed the list or the switch: this one follows
 if(typeof window!=='undefined'&&window.addEventListener)window.addEventListener('storage',e=>{if(e.key===KEY){load();emit({type:'sync'});}else if(e.key===ON_KEY){on=e.newValue!=='off';emit({type:'on'});}});
 return S;})();
if(typeof module!=='undefined')module.exports=TSC_NEWMOVES;

;
/* Sign in with Lichess, and the Lichess opening explorer (what Lichess players play in a position). Shared by
   TimeSkipChess and Chess Atlas (Chess Atlas's build copies this file).
   Since 2026 the explorer answers only signed-in requests (an anonymous one gets 401). Lichess lets a site with no
   server sign its visitors in with OAuth PKCE: no app to register, no secret; the token stays in this browser and is
   sent only to Lichess. Source: the Lichess API reference (github.com/lichess-org/api, "OAuth" and "Opening Explorer":
   explorer.lichess.org, one request at a time, wait a minute after a 429; tokens last about a year, no refresh).
   SITE_LICHESS.can()            sign-in is possible here (an https page; not a file or the Discord activity)
   SITE_LICHESS.signedIn()       a token is kept
   SITE_LICHESS.signIn(hash)     off to lichess.org to say yes; on the way back the page gets this #hash again (a study's link)
   SITE_LICHESS.signing()        back from lichess.org, the token not in yet
   SITE_LICHESS.ready()          Promise: true once a token is in (waits for the trip's last step), false when there is none
   SITE_LICHESS.signOut()        forget the token here and revoke it at Lichess
   SITE_LICHESS.explorer(fen, {ratings, speeds})   Promise of the explorer's answer, or {error:'signin'|'busy'|'offline'|...}
   SITE_LICHESS.token()          the token, for the site's other Lichess calls */
const SITE_LICHESS=(function(){
 'use strict';
 const K='site_lichess_v1',PK='site_lichess_pkce',LI='https://lichess.org',XP='https://explorer.lichess.org';
 const ls={get:k=>{try{return localStorage.getItem(k);}catch(e){return null;}},set:(k,v)=>{try{localStorage.setItem(k,v);}catch(e){}},del:k=>{try{localStorage.removeItem(k);}catch(e){}}};
 const ss={get:k=>{try{return sessionStorage.getItem(k);}catch(e){return null;}},set:(k,v)=>{try{sessionStorage.setItem(k,v);}catch(e){}},del:k=>{try{sessionStorage.removeItem(k);}catch(e){}}};
 let tok=null;try{const o=JSON.parse(ls.get(K)||'null');if(o&&o.t&&(!o.exp||o.exp>Date.now()))tok=o.t;}catch(e){}
 const can=()=>location.protocol==='https:'&&!!(window.crypto&&crypto.subtle)&&window.top===window;   // not inside a frame (the Discord activity): lichess.org will not open there
 // where Lichess sends the visitor back: this page's own address, read now, before a window on it shows another in the
 // address bar (Chess Atlas's My studies shows /my-openings/, a page that forwards to / and would drop the code)
 const HERE=location.origin+location.pathname,here=()=>HERE;
 const b64u=buf=>btoa(String.fromCharCode(...new Uint8Array(buf))).replace(/\+/g,'-').replace(/\//g,'_').replace(/=+$/,'');
 const rnd=n=>b64u(crypto.getRandomValues(new Uint8Array(n)));
 async function signIn(hash){if(!can())return false;
  const verifier=rnd(48),state=rnd(16),ch=b64u(await crypto.subtle.digest('SHA-256',new TextEncoder().encode(verifier)));
  ss.set(PK,JSON.stringify({verifier,state,uri:here(),hash:/^#/.test(hash||'')?hash:''}));
  location.assign(LI+'/oauth?'+new URLSearchParams({response_type:'code',client_id:location.host,redirect_uri:here(),code_challenge_method:'S256',code_challenge:ch,state}));
  return true;}
 // back from lichess.org: ?code=…&state=… (or ?error=… when the visitor said no). The address is cleaned at once
 // and gets its #hash back, so the page opens where the trip began (this file loads before repertoire.js reads the link).
 let done=null,trip=false;
 (function arrive(){const u=new URL(location.href),code=u.searchParams.get('code'),state=u.searchParams.get('state'),err=u.searchParams.get('error');
  if(!state||!(code||err))return;let p=null;try{p=JSON.parse(ss.get(PK)||'null');}catch(e){}
  if(!p||p.state!==state)return;   // not our trip
  ss.del(PK);
  for(const k of ['code','state','error','error_description'])u.searchParams.delete(k);history.replaceState(history.state,'',u.pathname+u.search+(p.hash||u.hash));
  if(!code)return;
  trip=true;done=fetch(LI+'/api/token',{method:'POST',body:new URLSearchParams({grant_type:'authorization_code',code,code_verifier:p.verifier,redirect_uri:p.uri,client_id:location.host})})
   .then(r=>r.ok?r.json():null).then(j=>{if(j&&j.access_token){tok=j.access_token;ls.set(K,JSON.stringify({t:tok,exp:j.expires_in?Date.now()+j.expires_in*1000:0}));}return !!tok;})
   .catch(()=>false).then(ok=>{trip=false;return ok;});})();
 function signOut(){const t=tok;tok=null;ls.del(K);CACHE.clear();if(t)fetch(LI+'/api/token',{method:'DELETE',headers:{Authorization:'Bearer '+t}}).catch(()=>{});}
 // the explorer: one request at a time (Lichess asks for that), answers kept for this visit, a minute's pause after a 429
 const CACHE=new Map();let chain=Promise.resolve(),until=0;
 function explorer(fen,o){o=o||{};
  if(!tok)return Promise.resolve({error:can()?'signin':'nosite'});
  const qs=new URLSearchParams({variant:'standard',fen,moves:'12',topGames:'0',recentGames:'0',speeds:(o.speeds||['blitz','rapid','classical']).join(',')});
  if(o.ratings&&o.ratings.length)qs.set('ratings',o.ratings.join(','));
  const url=XP+'/lichess?'+qs;if(CACHE.has(url))return CACHE.get(url);
  const p=chain.then(async()=>{if(Date.now()<until)return {error:'busy'};
   try{const r=await fetch(url,{headers:{Authorization:'Bearer '+tok}});
    if(r.status===429){until=Date.now()+61000;CACHE.delete(url);return {error:'busy'};}
    if(r.status===401){signOut();return {error:'signin'};}
    if(!r.ok){CACHE.delete(url);return {error:'http'};}
    return await r.json();}catch(e){CACHE.delete(url);return {error:'offline'};}});
  chain=p.catch(()=>{});CACHE.set(url,p);return p;}
 return {can,signedIn:()=>!!tok,signing:()=>trip,signIn,signOut,explorer,token:()=>tok,
  ready:()=>done?done.then(()=>!!tok):Promise.resolve(!!tok)};
})();

/* Opening folders: one folder per opening, for one side. Play, type or paste its lines into it; they grow into one tree
   (a move list with variations, a graph of every branch underneath) with notes, symbols and arrows on any move. Practice
   plays the other side's moves and asks for yours, line by line, and brings each line back when it is due.
   Everything stays in this browser (localStorage, one key per folder), with PGN and JSON files to move it elsewhere.
   One window that brings its own style, board and keys: SITE_REP.open(), or any element with data-rep-open; an element
   with data-rep-add offers the host's current line to a folder. Shared by TimeSkipChess and Chess Atlas (Chess Atlas's
   build copies this file); the host only passes hooks through SITE_REP.init(). */
const SITE_REP=(function(){
'use strict';
const KEY='site_rep_v1',FK=KEY+':f:',INT=[1,3,7,14,30,60],DAY=864e5,SYM=['!','?','!!','??','!?','?!'];
const H={site:'',theme:()=>'dark',boardLine:null,openLine:null,openLabel:'Open on board'};
const T={now:()=>Date.now()};
const now=()=>T.now();
// ---------- css
const CSS=`
.srp,.srp-x{--bg:#0b0e11;--panel:#12161b;--panel2:#171c22;--line:#252b33;--line2:#2e353e;--text:#dde2e8;--muted:#7f8996;--acc:#e8b84a;--onacc:#16120a;--ok:#81b64c;--no:#d6496b;--sh:0 18px 50px rgba(0,0,0,.55);
 font:14px/1.4 "Inter","Segoe UI Variable Text","Segoe UI",system-ui,sans-serif;color:var(--text);-webkit-tap-highlight-color:transparent}
.srp.light,.srp-x.light{--bg:#f6f6f4;--panel:#fff;--panel2:#f0f0ec;--line:#e2e2de;--line2:#d6d6d0;--text:#1f2328;--muted:#6b7280;--acc:#c97f10;--onacc:#fff;--sh:0 18px 50px rgba(0,0,0,.16)}
dialog.srp{position:fixed;inset:0;width:100vw;height:100vh;height:100dvh;max-width:none!important;max-height:none!important;margin:0;padding:0;border:0;border-radius:0;background:var(--bg);display:none;flex-direction:column;overflow:hidden;--gh:170px}
dialog.srp:focus{outline:none}
.srp[open]{display:flex}.srp [hidden],.srp-x [hidden],.srp-x[hidden]{display:none!important}.srp::backdrop{background:rgba(0,0,0,.6)}
.srp *,.srp-x *{box-sizing:border-box}
.srp button,.srp-x button,.srp input,.srp textarea,.srp-x input{font:inherit;color:inherit}
.srp :focus-visible,.srp-x :focus-visible{outline:2px solid var(--acc);outline-offset:1px}
.srp-top{height:48px;flex:none;display:flex;align-items:center;gap:8px;padding:0 10px 0 16px;border-bottom:1px solid var(--line);background:var(--panel)}
.srp-brand{font-size:11px;font-weight:600;letter-spacing:.16em;color:var(--muted);text-transform:uppercase;white-space:nowrap;margin-right:6px}
.srp-fname{display:inline-flex;align-items:center;gap:7px;max-width:34vw;border:1px solid transparent;background:none;border-radius:9px;padding:5px 9px;font-weight:600;font-size:15px;cursor:text;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.srp-fname:hover{border-color:var(--line2)}.srp-fname svg{flex:none;opacity:.55}
.srp-fin{font-weight:600;font-size:15px;background:var(--bg);border:1px solid var(--acc);border-radius:9px;padding:5px 9px;width:min(320px,40vw);outline:none}
.srp-seg{display:inline-flex;border:1px solid var(--line2);border-radius:10px;padding:2px;gap:2px;background:var(--bg)}
.srp-seg button{border:0;background:none;border-radius:8px;padding:5px 11px;font-size:12.5px;font-weight:500;color:var(--muted);cursor:pointer;white-space:nowrap}
.srp-seg button[aria-pressed=true]{background:var(--panel2);color:var(--text);box-shadow:0 1px 2px rgba(0,0,0,.25)}
.srp-sp{flex:1}
.srp-b{appearance:none;border:1px solid var(--line2);background:var(--panel2);border-radius:10px;padding:0 12px;min-height:32px;font-size:13px;font-weight:500;cursor:pointer;white-space:nowrap;display:inline-flex;align-items:center;justify-content:center;gap:6px;text-decoration:none}
.srp-b:hover{border-color:var(--acc)}.srp-b:disabled{opacity:.42;cursor:default;border-color:var(--line2)}
.srp-b.pri{background:var(--acc);border-color:var(--acc);color:var(--onacc);font-weight:600}
.srp-b.q{background:none;border-color:transparent;color:var(--muted)}.srp-b.q:hover{color:var(--text);border-color:var(--line2)}
.srp-b.ic{width:34px;padding:0}.srp-b svg{width:16px;height:16px;flex:none}
.srp-more{display:none}
.srp-mem{flex:none;display:flex;align-items:center;gap:10px;padding:7px 16px;background:color-mix(in srgb,#e8a33d 16%,var(--panel));border-bottom:1px solid color-mix(in srgb,#e8a33d 45%,var(--line));color:var(--text);font-size:13px}
.srp-mem .srp-b{min-height:28px}
.srp-body{flex:1;min-height:0;display:grid;grid-template-columns:260px minmax(0,1fr) 340px;grid-template-rows:minmax(0,1fr) var(--gh)}
.srp-left{grid-row:1;grid-column:1;border-right:1px solid var(--line);background:var(--panel);overflow:auto;padding:10px 8px;display:flex;flex-direction:column;gap:2px}
.srp-mid{grid-row:1;grid-column:2;display:flex;flex-direction:column;align-items:center;justify-content:center;gap:8px;padding:10px 16px;min-width:0;overflow:hidden;position:relative}
.srp-right{grid-row:1;grid-column:3;border-left:1px solid var(--line);background:var(--panel);display:flex;flex-direction:column;min-height:0}
.srp-graph{grid-row:2;grid-column:1/-1;border-top:1px solid var(--line);position:relative;background:var(--panel);min-height:0}
.srp-tabs,.srp-lines,.srp-rail{display:none}
.srp-fl{display:flex;flex-direction:column;gap:2px;flex:1 0 auto}
.srp-new{justify-content:flex-start;width:100%;margin-bottom:6px}
.srp-nf{display:flex;flex-direction:column;gap:8px;padding:10px;margin-bottom:8px;border:1px solid var(--line2);border-radius:12px;background:var(--bg)}
.srp-in{width:100%;background:var(--bg);border:1px solid var(--line2);border-radius:10px;padding:8px 10px;outline:none;min-height:36px}
.srp-in:focus{border-color:var(--acc)}
.srp-nf .srp-row{display:flex;gap:8px;align-items:center;justify-content:space-between}
.srp-f{display:flex;align-items:center;gap:9px;padding:8px 6px 8px 10px;border-radius:10px;cursor:pointer;min-height:40px;user-select:none}
.srp-f:hover{background:var(--panel2)}.srp-f.on{background:var(--panel2)}
.srp-f .nm{flex:1;min-width:0;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;font-weight:500}
.srp-f.on .nm{color:var(--text)}
.srp-fx{flex:none;width:22px;height:22px;margin:0 -6px 0 -6px;border:0;border-radius:50%;background:none;display:grid;place-items:center;cursor:pointer;padding:0}.srp-fx:not(:disabled):hover{background:var(--line)}.srp-fx:focus-visible{outline:2px solid var(--acc)}.srp-fx:disabled{cursor:inherit}
.srp-fx[aria-expanded=true] .srp-dot{box-shadow:0 0 0 2px var(--panel),0 0 0 3.5px var(--acc)}
.srp-dot{width:10px;height:10px;border-radius:50%;flex:none;border:1px solid #8a94a3}.srp-dot.w{background:#f4f1ea;border-color:#c9c3b6}.srp-dot.b{background:#1b1f25}
.srp-cnt{font-size:12px;color:var(--muted);font-variant-numeric:tabular-nums;white-space:nowrap}.srp-cnt b{color:var(--acc);font-weight:600}
.srp-dots{border:0;background:none;width:28px;height:28px;border-radius:8px;cursor:pointer;color:var(--muted);opacity:0;flex:none;display:grid;place-items:center}
.srp-f:hover .srp-dots,.srp-f.on .srp-dots,.srp-dots:focus-visible{opacity:1}.srp-dots:hover{background:var(--line);color:var(--text)}
@media(hover:none){.srp-dots{opacity:1}}
.srp-ln.ed{padding:3px 4px 3px 14px;cursor:default}
.srp-rin{min-height:30px;padding:5px 8px;font-size:13px}
.srp-ln .srp-dots{width:24px;height:24px;opacity:0}
.srp-ln:hover .srp-dots,.srp-ln.on .srp-dots,.srp-ln .srp-dots:focus-visible{opacity:1}
.srp-hints[aria-pressed=true]{border-color:var(--acc);color:var(--acc)}
.srp-hints[aria-pressed=false]{color:var(--muted);text-decoration:line-through;text-decoration-thickness:1.5px}
.srp-ln{display:flex;align-items:center;gap:8px;padding:5px 8px 5px 28px;border-radius:8px;font-size:13px;cursor:pointer;min-height:30px}
.srp-ln:hover{background:var(--panel2)}.srp-ln.on{color:var(--acc)}
.srp-ln .t{flex:1;min-width:0;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.srp-pill{flex:none;font-size:11px;line-height:1;padding:3px 7px;border-radius:99px;border:1px solid var(--line2);color:var(--muted);font-variant-numeric:tabular-nums}
.srp-pill.due{color:var(--acc);border-color:color-mix(in srgb,var(--acc) 55%,transparent)}.srp-pill.learned{color:var(--ok);border-color:color-mix(in srgb,var(--ok) 45%,transparent)}
.srp-del{margin-top:auto;padding-top:12px}.srp-del summary{font-size:12px;color:var(--muted);cursor:pointer;padding:6px 10px;list-style:none}
.srp-del .srp-ln{padding-left:10px}
.srp-empty{display:flex;flex-direction:column;align-items:center;gap:12px;text-align:center;max-width:380px;color:var(--muted);font-size:13.5px}
.srp-empty .srp-b{min-height:42px;padding:0 22px;font-size:14px}
.srp-op{max-width:100%;color:var(--muted);font-size:12.5px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;min-height:18px;text-align:center}
.srp-bd{--sq:clamp(36px,min((100dvh - 48px - var(--gh) - 132px)/8,(100vw - 260px - 340px - 64px)/8),84px);width:calc(var(--sq)*8);height:calc(var(--sq)*8);position:relative;flex:none;border-radius:6px;overflow:hidden;touch-action:none;user-select:none;-webkit-user-select:none;box-shadow:0 10px 30px rgba(0,0,0,.35)}
.srp-sqs{position:absolute;inset:0;display:grid;grid-template:repeat(8,1fr)/repeat(8,1fr)}
.srp-sq{position:relative}.srp-sq.l{background-color:var(--sq-l,#f0d9b5)}.srp-sq.d{background-color:var(--sq-d,#b58863)}.srp-sq{background-image:var(--sq-tex,none);background-size:800% 800%;background-position:calc(var(--f,0)*100%/7) calc(var(--r,0)*100%/7)}
.srp-sq.lm::before,.srp-sq.sel::before{content:"";position:absolute;inset:0;background:rgba(246,246,105,.42)}
.srp-sq.sel::before{background:rgba(246,246,105,.55)}
.srp-sq.chk{background-image:radial-gradient(circle,rgba(255,30,30,.95) 0,rgba(231,0,0,.6) 32%,rgba(169,0,0,0) 72%)}
.srp-sq.dot::after{content:"";position:absolute;left:36%;top:36%;width:28%;height:28%;border-radius:50%;background:rgba(20,30,10,.26);pointer-events:none}
.srp-sq.cap::after{content:"";position:absolute;inset:3%;border-radius:50%;border:calc(var(--sq)*.075) solid rgba(20,30,10,.26);pointer-events:none}
.srp-sq.okg{box-shadow:inset 0 0 0 999px rgba(129,182,76,.55);transition:box-shadow .25s}
.srp-sq.nog{box-shadow:inset 0 0 0 999px rgba(214,73,107,.55);transition:box-shadow .45s}
.srp-co{position:absolute;font-size:max(9px,calc(var(--sq)*.17));font-weight:600;line-height:1;pointer-events:none}
.srp-co.r{left:3px;top:3px}.srp-co.f{right:3px;bottom:2px}.srp-sq.l .srp-co{color:var(--sq-d,#b58863)}.srp-sq.d .srp-co{color:var(--sq-l,#f0d9b5)}
.srp-pcs{position:absolute;inset:0;pointer-events:none}
.srp-pc{position:absolute;width:12.5%;height:12.5%;display:block;pointer-events:none;will-change:transform}
.srp-pc.an{transition:transform .16s cubic-bezier(.3,.7,.4,1)}.srp-pc.drag{z-index:5;transition:none;filter:drop-shadow(0 6px 8px rgba(0,0,0,.35))}
.srp-pc.gl{display:grid;place-items:center;font-size:calc(var(--sq)*.8);line-height:1}
.srp-svg{position:absolute;inset:0;width:100%;height:100%;pointer-events:none;z-index:4}
.srp-svg .hit{pointer-events:all;cursor:pointer}
.srp-promo{position:absolute;z-index:8;width:12.5%;display:flex;flex-direction:column;background:var(--panel);border-radius:6px;box-shadow:var(--sh);overflow:hidden}
.srp-promo button{border:0;background:none;aspect-ratio:1;padding:6%;cursor:pointer}.srp-promo button:hover{background:var(--panel2)}.srp-promo img{width:100%;height:100%;display:block}
.srp-an{text-decoration:none;color:inherit}.srp-an[aria-disabled=true]{opacity:.45;pointer-events:none}
.srp-mp{display:flex;flex-direction:column;gap:2px;padding:4px 10px;max-height:260px;overflow:auto}.srp-mp .srp-sw{padding:5px 0}.srp-mp .srp-sw span{flex:1;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}.srp-mp small{color:var(--muted);font-size:12px}.srp-mp .srp-sw:has(input:disabled){opacity:.5;cursor:default}.srp-mpb{padding:8px 10px 6px}
.srp-bmb[aria-pressed=true]{color:var(--acc);border-color:var(--acc)}.srp-bmb[aria-pressed=true] svg{fill:currentColor}.srp-hh h2 svg{width:22px;height:22px}
.srp-bmg{display:grid;grid-template-columns:repeat(auto-fill,minmax(180px,1fr));gap:14px}
.srp-bmc{position:relative;display:flex;flex-direction:column;gap:8px;padding:10px;border:1px solid var(--line);border-radius:14px;background:var(--panel);cursor:pointer;transition:border-color .15s}.srp-bmc:hover,.srp-bmc:focus-visible{border-color:var(--acc);outline:none}
.srp-bmc .srp-th{width:100%;height:auto;aspect-ratio:1}.srp-bmt{display:flex;flex-direction:column;min-width:0;padding-right:22px}.srp-bmt b{font-size:13px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}.srp-bmt small{font-size:12px;color:var(--muted);white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.srp-bmc .srp-dots{position:absolute;right:6px;bottom:8px;width:24px;height:24px}.srp-bmc:hover .srp-dots{opacity:1}
@media(max-width:600px){.srp-bmg{grid-template-columns:repeat(2,minmax(0,1fr));gap:10px}}
.srp-nav{display:flex;align-items:center;justify-content:center;gap:6px;flex-wrap:wrap;max-width:100%}
.srp-nav .srp-b.ic{width:38px}
.srp-tr{font-size:12.5px;color:var(--muted);min-height:18px;text-align:center}
.srp-tr button{border:0;background:none;color:var(--acc);cursor:pointer;padding:0 2px;font-weight:600}
.srp-pnote{max-width:calc(var(--sq)*8);width:100%;font-size:13px;color:var(--text);background:var(--panel);border:1px solid var(--line);border-radius:10px;padding:8px 12px;min-height:20px}
.srp-pnote:empty{display:none}
.srp-pcap{font-size:13.5px;min-height:20px;text-align:center}
.srp-pcap.no{color:var(--no)}.srp-pcap.ok{color:var(--ok)}
.srp-ml{flex:1;min-height:0;overflow:auto;padding:10px 12px;font-variant-numeric:tabular-nums;line-height:1.95;font-size:14px}
.srp-mv{padding:2px 5px;border-radius:6px;cursor:pointer;white-space:nowrap}
.srp-mv:hover{background:var(--panel2)}.srp-mv.off{color:var(--muted)}
.srp-mv.cur{background:var(--acc);color:var(--onacc)}.srp-mv.cur .srp-sym{color:inherit}
.srp-num{color:var(--muted);font-size:12.5px;margin-left:3px}
.srp-sym{color:var(--acc);font-weight:600;margin-left:1px}
.srp-cm{display:-webkit-box;-webkit-line-clamp:2;-webkit-box-orient:vertical;overflow:hidden;font-style:italic;color:var(--muted);font-size:12.5px;line-height:1.45;margin:0 0 4px 5px}
.srp-var{margin-left:12px;padding-left:8px;border-left:1px solid var(--line2);font-size:13.5px}
.srp-var.deep{margin-left:0}
.srp-chip{border:1px solid var(--line2);background:var(--panel2);border-radius:99px;padding:0 8px;font-size:12px;color:var(--muted);cursor:pointer;margin:0 3px;line-height:20px}
.srp-chip:hover{color:var(--text);border-color:var(--acc)}
.srp-hint{color:var(--muted);font-size:13px;padding:6px 2px}
.srp-notes{flex:none;border-top:1px solid var(--line);padding:10px 12px 12px;display:flex;flex-direction:column;gap:8px}
.srp-db{flex:none;border-top:1px solid var(--line);display:flex;flex-direction:column;max-height:48%;min-height:0;font-variant-numeric:tabular-nums}
.srp-db[hidden]{display:none}
.srp-dbh{display:flex;align-items:center;gap:8px;padding:8px 12px 6px;font-size:12px;color:var(--muted)}
.srp-dbh>b{font-size:12.5px;font-weight:600;color:var(--text)}.srp-dbh .srp-seg button{padding:3px 10px;font-size:12px}
.srp-dbsel{margin-left:auto;background:var(--bg);color:var(--text);border:1px solid var(--line2);border-radius:8px;font-size:12px;padding:3px 6px;cursor:pointer}
.srp-dbsel[hidden]{display:none}
.srp-dbt{overflow:auto;min-height:0;padding:0 6px 4px;transition:opacity .15s}.srp-db.busy .srp-dbt{opacity:.55}
.srp-dbr{display:grid;grid-template-columns:minmax(52px,auto) 40px 46px 1fr;align-items:center;gap:8px;padding:3px 6px;border-radius:7px;font-size:13px;cursor:pointer;width:100%;border:0;background:none;color:inherit;text-align:left;font:inherit;font-size:13px}
.srp-dbr:hover,.srp-dbr:focus-visible{background:var(--panel2);outline:none}
.srp-dbr b{font-weight:600;white-space:nowrap}.srp-dbr.in b{color:var(--acc)}.srp-dbr.in b::after{content:'';display:inline-block;width:5px;height:5px;border-radius:50%;background:var(--acc);margin:0 0 2px 5px;vertical-align:middle}
.srp-dbr span{color:var(--muted);font-size:12px;text-align:right}
.srp-dbr.tot{cursor:default;border-top:1px solid var(--line);border-radius:0;margin-top:2px;padding-top:5px;position:sticky;bottom:0;background:var(--panel)}.srp-dbr.tot:hover{background:none}.srp-dbr.tot b{color:var(--muted)}
.srp-wdb{display:flex;height:16px;border-radius:4px;overflow:hidden;font-size:10.5px;line-height:16px;font-weight:600;min-width:0}
.srp-wdb i{font-style:normal;text-align:center;overflow:hidden;white-space:nowrap}
.srp-wdb .w{background:#f2f2f0;color:#222}.srp-wdb .d{background:#8b9098;color:#fff}.srp-wdb .b{background:#30343a;color:#e6e6e6}
.srp.light .srp-wdb{box-shadow:inset 0 0 0 1px var(--line2)}.srp.light .srp-wdb .b{background:#4a4f56}
.srp-dbm{font-size:12.5px;color:var(--muted);padding:6px 8px 8px;line-height:1.5}
.srp-dbm .srp-b{min-height:28px;margin-top:6px;font-size:12.5px}
.srp-dbf{display:flex;gap:6px;justify-content:space-between;font-size:11.5px;color:var(--muted);padding:2px 12px 7px}
.srp-dbf button{border:0;background:none;color:var(--muted);text-decoration:underline;cursor:pointer;font-size:11.5px;padding:0}
.srp-nh{display:flex;align-items:center;gap:8px;font-size:12px;color:var(--muted);justify-content:space-between}
.srp-syms{display:flex;gap:3px}
.srp-syms button{border:1px solid var(--line2);background:none;border-radius:7px;min-width:30px;height:26px;padding:0 5px;font-weight:600;font-size:12.5px;cursor:pointer;color:var(--muted)}
.srp-syms button[aria-pressed=true]{background:var(--acc);border-color:var(--acc);color:var(--onacc)}
.srp-syms button:disabled{opacity:.35;cursor:default}
.srp-ta{width:100%;resize:none;background:var(--bg);border:1px solid var(--line2);border-radius:10px;padding:8px 10px;outline:none;line-height:1.4;min-height:38px;max-height:calc(6 * 1.4em + 18px);overflow:auto}
.srp-ta:focus{border-color:var(--acc)}
.srp-cap{font-size:12px;color:var(--muted);min-height:16px}.srp-cap.bad{color:var(--no)}
.srp-st{font-size:12.5px;color:var(--muted);min-height:17px}.srp-st.warn{color:var(--no)}
.srp-pp{flex:1;min-height:0;overflow:auto;padding:14px 14px;display:flex;flex-direction:column;gap:12px}
.srp-pp h3{margin:0;font-size:15px;font-weight:600}
.srp-pp p{margin:0;color:var(--muted);font-size:13px}
.srp-opts{display:flex;flex-direction:column;gap:6px}
.srp-opt{display:flex;align-items:center;gap:10px;border:1px solid var(--line2);border-radius:10px;padding:10px 12px;cursor:pointer;background:none;text-align:left;min-height:40px}
.srp-opt[aria-pressed=true]{border-color:var(--acc);background:color-mix(in srgb,var(--acc) 10%,transparent)}
.srp-sw{display:flex;align-items:center;gap:8px;font-size:13px;cursor:pointer}.srp-sw input{accent-color:var(--acc);width:16px;height:16px;margin:0}
.srp-pips{display:flex;gap:4px;flex-wrap:wrap}.srp-pips i{width:10px;height:10px;border-radius:50%;background:var(--line2)}.srp-pips i.ok{background:var(--ok)}.srp-pips i.no{background:var(--no)}.srp-pips i.now{background:var(--acc)}
.srp-res{display:inline-flex;align-self:flex-start;align-items:center;gap:8px;border-radius:99px;padding:5px 12px;font-size:13px;font-weight:600;border:1px solid}
.srp-res.ok{color:var(--ok);border-color:color-mix(in srgb,var(--ok) 50%,transparent)}.srp-res.slip{color:var(--acc);border-color:color-mix(in srgb,var(--acc) 50%,transparent)}.srp-res.no{color:var(--no);border-color:color-mix(in srgb,var(--no) 50%,transparent)}
.srp-res small{font-weight:500;color:var(--muted)}
.srp-row2{display:flex;gap:8px;flex-wrap:wrap}
.srp-chipx{display:inline-flex;align-items:center;gap:6px;border:1px solid var(--line2);border-radius:99px;padding:3px 6px 3px 11px;font-size:12.5px;color:var(--text)}
.srp-chipx button{border:0;background:none;color:var(--muted);cursor:pointer;width:20px;height:20px;border-radius:50%}
.srp-chipx button:hover{background:var(--line)}
.srp-cv{position:absolute;inset:0;width:100%;height:100%;touch-action:none;display:block;outline:none}
.srp-gtop{position:absolute;right:10px;top:6px;display:flex;gap:8px;align-items:center;font-size:12px;color:var(--muted);z-index:2}
.srp-gtop{pointer-events:none}.srp-gtop .srp-b{pointer-events:auto;min-height:26px;padding:0 10px;font-size:12px}
.srp-gh{position:absolute;left:0;right:0;top:-5px;height:10px;cursor:ns-resize;z-index:3;touch-action:none}
.srp-gempty{position:absolute;inset:0;display:grid;place-items:center;color:var(--muted);font-size:13px;pointer-events:none;padding:0 20px;text-align:center}
.srp-tip{position:fixed;z-index:2147482700;max-width:340px;background:var(--panel);border:1px solid var(--line2);border-radius:10px;box-shadow:var(--sh);padding:8px 10px;font-size:12.5px;pointer-events:none}
.srp-tip i{display:block;color:var(--muted);margin-top:3px}
.srp-toast{position:fixed;left:50%;bottom:22px;z-index:2147482600;transform:translate(-50%,14px);opacity:0;pointer-events:none;transition:opacity .18s,transform .18s;display:flex;align-items:center;gap:12px;max-width:min(92vw,640px);background:var(--panel);border:1px solid var(--line2);border-radius:12px;box-shadow:var(--sh);padding:10px 14px;font-size:13.5px}
.srp-toast.on{opacity:1;transform:translate(-50%,0);pointer-events:auto}
.srp-toast button{border:0;background:none;color:var(--acc);font-weight:600;cursor:pointer;padding:4px 2px;white-space:nowrap}
.srp-pop{position:fixed;z-index:2147482650;background:var(--panel);border:1px solid var(--line2);border-radius:12px;box-shadow:var(--sh);padding:6px;min-width:220px;max-width:320px;max-height:min(70vh,560px);overflow:auto}
.srp-pop.sheet{left:0!important;right:0;top:auto!important;bottom:0;max-width:none;width:auto;border-radius:16px 16px 0 0;padding:8px 8px calc(10px + env(safe-area-inset-bottom));max-height:80vh}
.srp-pi{display:flex;align-items:center;gap:9px;width:100%;text-align:left;border:0;background:none;border-radius:8px;padding:8px 10px;cursor:pointer;min-height:36px;font-size:13.5px}
.srp-pi:hover,.srp-pi:focus-visible{background:var(--panel2)}.srp-pi:disabled{opacity:.45;cursor:default;background:none}
.srp-pi small{margin-left:auto;color:var(--muted);font-size:11.5px;white-space:nowrap}
.srp-pi.dng{color:var(--no)}
.srp-ph{padding:6px 10px 8px;font-size:12px;color:var(--muted);border-bottom:1px solid var(--line);margin-bottom:4px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.srp-psep{height:1px;background:var(--line);margin:4px 6px}
.srp-pnoteS{padding:6px 10px;font-size:12px;color:var(--muted)}
.srp-psyms{display:flex;gap:3px;padding:4px 8px}
.srp-pin{padding:4px 6px}
@media(min-width:760px) and (max-width:999px){
 .srp-body{grid-template-columns:56px minmax(0,1fr) 300px}
 .srp-left{padding:8px 6px}.srp-fl{display:none!important}.srp-rail{display:flex;flex-direction:column;gap:6px;align-items:center}
 .srp-rail button{width:40px;height:40px;border-radius:10px;border:1px solid var(--line2);background:var(--panel2);cursor:pointer;font-weight:600;font-size:13px}
 .srp-rail button.on{border-color:var(--acc);color:var(--acc)}
 .srp-left.drawer{position:absolute;z-index:6;top:0;bottom:0;left:0;width:280px;box-shadow:var(--sh)}
 .srp-left.drawer .srp-fl{display:flex!important}.srp-left.drawer .srp-rail{display:none}.srp-left.drawer{padding:10px 8px}
 .srp-bd{--sq:clamp(34px,min((100dvh - 48px - var(--gh) - 132px)/8,(100vw - 56px - 300px - 40px)/8),80px)}
}
@media(max-width:759px){
 .srp-brand,.srp-side,.srp-b.dsk{display:none}
 .srp-top{padding:0 6px;gap:6px}.srp-x{order:-1}.srp-fname{max-width:none;flex:1;font-size:15px}
 .srp-more{display:inline-flex}
 .srp-body{display:flex;flex-direction:column}
 .srp-mid{flex:none;padding:8px 8px 4px;gap:6px;justify-content:flex-start}
 .srp-bd{--sq:min((100vw - 16px)/8,56px)}
 .srp-op{order:3}
 .srp-tabs{display:flex;flex:none;margin:4px 8px 0;border:1px solid var(--line2);border-radius:10px;padding:2px;gap:2px;background:var(--panel)}
 .srp-tabs button{flex:1;border:0;background:none;border-radius:8px;min-height:36px;font-size:13px;font-weight:500;color:var(--muted);cursor:pointer}
 .srp-tabs button[aria-selected=true]{background:var(--panel2);color:var(--text)}
 .srp-left,.srp-right,.srp-graph,.srp-lines{display:none;flex:1;min-height:0;border:0;padding-bottom:env(safe-area-inset-bottom)}
 .srp-left{padding:8px}.srp-rail{display:none!important}
 .srp-lines{overflow:auto;padding:8px;flex-direction:column;gap:2px}.srp-lines .srp-ln{padding-left:10px;min-height:40px}
 .srp[data-tab=moves] .srp-right,.srp[data-tab=folders] .srp-left,.srp[data-tab=lines] .srp-lines,.srp[data-tab=tree] .srp-graph{display:flex}
 .srp[data-tab=tree] .srp-graph{display:block}
 .srp-gh{display:none}
 .srp-b{min-height:40px}.srp-nav .srp-b.ic{width:42px}
 .srp-f{min-height:44px}
 .srp-toast{bottom:calc(14px + env(safe-area-inset-bottom))}
}
@media(prefers-reduced-motion:reduce){.srp-pc.an,.srp-toast{transition:none}}

/* My studies: the page that lists every study (a study holds opening folders) */
dialog.srp.home .srp-top,dialog.srp.home .srp-body,dialog.srp.home .srp-mem{display:none}
.srp-home{display:none;flex:1;min-height:0;overflow:auto}
dialog.srp.home .srp-home{display:block}
.srp-hw{max-width:1040px;margin:0 auto;padding:28px 24px 48px}
.srp-hh{display:flex;align-items:center;gap:10px;margin-bottom:18px}
.srp-hh h2{margin:0;font-size:24px;font-weight:700;display:flex;align-items:center;gap:10px;color:var(--text)}
.srp-hh h2 svg{width:26px;height:26px;color:var(--acc)}
.srp-hh .srp-sp{flex:1}
.srp-hh .srp-b.pri{min-height:36px;padding:0 16px}
.srp-hs{max-width:300px;margin-bottom:18px}
.srp-hcol{display:grid;grid-template-columns:88px minmax(0,1fr) 200px 36px;gap:16px;padding:0 17px 8px;font-size:11px;letter-spacing:.08em;text-transform:uppercase;color:var(--muted)}
.srp-hcol b{grid-column:1/3;font-weight:600;color:var(--text);letter-spacing:.02em;text-transform:none;font-size:14px}
.srp-sc{display:grid;grid-template-columns:88px minmax(0,1fr) 200px 36px;align-items:center;gap:16px;padding:12px 16px;margin-bottom:10px;border:1px solid var(--line);border-radius:14px;background:var(--panel);cursor:pointer;transition:border-color .15s,background .15s}
.srp-sc:hover,.srp-sc:focus-visible{border-color:var(--line2);background:var(--panel2);outline:none}
.srp-sc:focus-visible{box-shadow:0 0 0 2px var(--acc)}
.srp-th{width:88px;height:88px;display:grid;grid-template:repeat(8,1fr)/repeat(8,1fr);border-radius:8px;overflow:hidden;flex:none}
.srp-th i{position:relative;display:block}.srp-th i.l{background:#f0d9b5}.srp-th i.d{background:#b58863}
.srp-th img{position:absolute;inset:0;width:100%;height:100%}
.srp-th .gl{position:absolute;inset:0;font-size:8px;line-height:9.5px;text-align:center;font-style:normal}
.srp-si{min-width:0}
.srp-si b{display:block;font-size:15px;font-weight:600;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.srp-si small{display:block;margin-top:4px;font-size:12.5px;color:var(--muted);white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.srp-spg{font-size:12px;color:var(--muted)}
.srp-spg .bar{display:block;height:6px;border-radius:99px;background:var(--line);margin:6px 0 5px;overflow:hidden}
.srp-spg .bar b{display:block;height:100%;border-radius:99px;background:var(--acc)}
.srp-spg em{font-style:normal;color:var(--acc)}
.srp-sc .srp-dots{opacity:1}
.srp-sc.ed{cursor:default}
.srp-hempty{text-align:center;color:var(--muted);padding:48px 16px;font-size:14px;display:flex;flex-direction:column;align-items:center;gap:14px}
.srp-nst{display:flex;gap:8px;align-items:center;max-width:460px;margin:0 0 16px}
.srp-back{display:inline-flex;align-items:center;gap:4px;border:0;background:none;color:var(--muted);font-size:13px;font-weight:600;padding:6px 8px 6px 2px;border-radius:8px;cursor:pointer;white-space:nowrap}
.srp-back:hover{color:var(--text)}.srp-back svg{width:18px;height:18px}
.srp-crumb{font-size:13px;color:var(--muted);white-space:nowrap;overflow:hidden;text-overflow:ellipsis;max-width:22vw}
.srp-sl{color:var(--line2)}
@media(max-width:759px){
 .srp-hw{padding:16px 12px 40px}.srp-hh h2{font-size:20px}.srp-hh .srp-b.pri{padding:0 12px}
 .srp-hcol{display:none}.srp-hs{max-width:none}
 .srp-sc{grid-template-columns:64px minmax(0,1fr) 32px;gap:12px;padding:10px 12px}
 .srp-th{width:64px;height:64px}
 .srp-spg{grid-column:2;grid-row:2}.srp-sc .srp-dots{grid-column:3;grid-row:1}
 .srp-back span,.srp-crumb,.srp-sl{display:none}
}
`;
// ---------- utilities
let D=null;   // the dialog
const q=(s,r)=>(r||D).querySelector(s);
const esc=s=>String(s==null?'':s).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'})[c]);
const def=(o,k,v)=>Object.defineProperty(o,k,{value:v,writable:true,configurable:true,enumerable:false});
const pl=(n,w,ws)=>n+' '+(n===1?w:(ws||w+'s'));
const kids=n=>n.k||[];
const isPhone=()=>innerWidth<760,isTab=()=>innerWidth>=760&&innerWidth<1000;
const RM=()=>matchMedia('(prefers-reduced-motion: reduce)').matches;
const pieces=()=>H.pieces||window.TSC_PIECES||window.ATLAS_PIECES||{};
const openings=()=>H.openings||window.TSC_OPENINGS||window.ATLAS_OPENINGS||[];
const ICON={
 bm:'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><path d="M6 3h12v18l-6-4.5L6 21z"/></svg>',
 ext:'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><path d="M14 4h6v6"/><path d="M20 4l-9 9"/><path d="M18 14v5a1 1 0 0 1-1 1H5a1 1 0 0 1-1-1V7a1 1 0 0 1 1-1h5"/></svg>',
 pen:'<svg viewBox="0 0 24 24" width="14" height="14" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><path d="M4 20h4L19 9l-4-4L4 16z"/></svg>',
 x:'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round"><path d="M6 6l12 12M18 6L6 18"/></svg>',
 dots:'<svg viewBox="0 0 24 24" width="16" height="16" fill="currentColor"><circle cx="5.5" cy="12" r="1.6"/><circle cx="12" cy="12" r="1.6"/><circle cx="18.5" cy="12" r="1.6"/></svg>',
 first:'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><path d="M7 5v14M17 6l-6 6 6 6"/></svg>',
 prev:'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><path d="M15 6l-6 6 6 6"/></svg>',
 next:'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><path d="M9 6l6 6-6 6"/></svg>',
 last:'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><path d="M17 5v14M7 6l6 6-6 6"/></svg>',
 flip:'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><path d="M8 4v15M4.5 15.5L8 19l3.5-3.5M16 20V5M12.5 8.5L16 5l3.5 3.5"/></svg>',
 undo:'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><path d="M9 14L4 9l5-5"/><path d="M4 9h10a6 6 0 0 1 0 12h-3"/></svg>',
 back:'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M15 5l-7 7 7 7"/></svg>',
 folder:'<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linejoin="round"><path d="M3.5 7.5a2 2 0 0 1 2-2h4l2 2.2h7a2 2 0 0 1 2 2v8.3a2 2 0 0 1-2 2h-13a2 2 0 0 1-2-2z"/></svg>'};
// ---------- store
let IDX=null,MEM=false,BROKEN=false,saveT=0,idxPend=false,loaded=false;
const FO=new Map(),pend=new Set(),UND=new Map();
function lsGet(k){try{return localStorage.getItem(k);}catch(e){MEM=true;return null;}}
function lsSet(k,v){if(MEM)return false;try{localStorage.setItem(k,v);return true;}catch(e){MEM=true;memShow();return false;}}
function lsDel(k){try{localStorage.removeItem(k);}catch(e){}}
function probe(){try{const k=KEY+':probe';localStorage.setItem(k,'1');localStorage.removeItem(k);}catch(e){MEM=true;}}
function loadAll(){
 let ix=null;const raw=lsGet(KEY);
 try{ix=raw?JSON.parse(raw):null;if(ix&&typeof ix!=='object')ix=null;}catch(e){ix=null;lsSet(KEY+':broken:index:'+Date.now(),raw);BROKEN=true;}
 IDX=Object.assign({v:1,order:[],cur:null,trash:[]},ix||{});
 if(!Array.isArray(IDX.order))IDX.order=[];if(!Array.isArray(IDX.trash))IDX.trash=[];
 IDX.bm=(Array.isArray(IDX.bm)?IDX.bm:[]).filter(x=>x&&typeof x.f==='string'&&typeof x.k==='string');
 IDX.ui=Object.assign({arrows:true,graphH:230,tab:'moves',last:null,lastSide:'w'},IDX.ui||{});
 FO.clear();const ok=[];
 for(const id of IDX.order){if(FO.has(id))continue;const f=readF(id);if(f){FO.set(id,f);ok.push(id);}}
 if(ok.length!==IDX.order.length){IDX.order=ok;saveIdx();}
 fixStudies();
 loaded=true;
}
// studies: the outer level, listed on the My studies page. Every opening folder is in exactly one
// study (s.fids, in order). Folders from before studies existed each become a study of their own.
function sid(){return 's'+now().toString(36)+Math.random().toString(36).slice(2,7);}
function fixStudies(){
 const before=JSON.stringify(IDX.studies||null),seen=new Set();
 IDX.studies=(Array.isArray(IDX.studies)?IDX.studies:[]).filter(x=>x&&typeof x.id==='string').map(x=>({id:x.id,name:String(x.name||'Study').slice(0,60),...(x.side==='w'||x.side==='b'?{side:x.side}:{}),
  fids:(Array.isArray(x.fids)?x.fids:[]).filter(id=>FO.has(id)&&!seen.has(id)&&!!seen.add(id))}));
 for(const id of IDX.order)if(!seen.has(id)){seen.add(id);IDX.studies.push({id:sid(),name:FO.get(id).name,fids:[id]});}
 if(!IDX.studies.some(x=>x.id===IDX.study))IDX.study=null;
 if(JSON.stringify(IDX.studies)!==before)saveIdx();
}
const stById=id=>IDX.studies.find(x=>x.id===id)||null;
// each study has its own link, #/its-name-xxxxx (the last part is from its id, so a rename keeps old links working)
const stSlug=st=>((st.name||'study').toLowerCase().normalize('NFKD').replace(/[^a-z0-9]+/g,'-').replace(/^-|-$/g,'').slice(0,40)||'study')+'-'+st.id.slice(-5);
const stByLink=v=>{v=String(v||'').toLowerCase();return IDX.studies.find(x=>stSlug(x)===v)||IDX.studies.find(x=>v.endsWith('-'+x.id.slice(-5).toLowerCase()))||null;};
const stUrl=st=>(S.base||location.pathname+location.search)+'#/'+stSlug(st);
const stOf=fid=>IDX.studies.find(x=>x.fids.includes(fid))||null;
const curSt=()=>stById(IDX.study)||(fo&&stOf(fo.id))||null;
const stFolders=st=>st?st.fids.map(id=>FO.get(id)).filter(Boolean):[];
function uniqSt(base){const have=new Set(IDX.studies.map(x=>x.name.toLowerCase()));if(!have.has(base.toLowerCase()))return base;
 for(let i=2;;i++)if(!have.has((base+' '+i).toLowerCase()))return base+' '+i;}
function makeStudy(name){const st={id:sid(),name:uniqSt((name||'').trim().slice(0,60)||'New study'),fids:[]};IDX.studies.unshift(st);saveIdx();return st;}
function putIn(st,fid,at){for(const x of IDX.studies){const i=x.fids.indexOf(fid);if(i>=0)x.fids.splice(i,1);}if(at==null||at<0||at>st.fids.length)st.fids.push(fid);else st.fids.splice(at,0,fid);saveIdx();}
function readF(id){
 const r=lsGet(FK+id);if(r==null)return null;
 try{const f=JSON.parse(r);if(!f||typeof f!=='object'||!f.root||typeof f.root!=='object')throw 0;return fixF(f,id);}
 catch(e){lsSet(KEY+':broken:'+id+':'+Date.now(),r);lsDel(FK+id);BROKEN=true;return null;}
}
function fixF(f,id){
 f.id=id;f.name=String(f.name||'Folder').slice(0,60);f.side=f.side==='b'?'b':'w';f.start=f.start||null;
 f.created=f.created||now();f.updated=f.updated||f.created;f.last=f.last||'';if(!f.prac||typeof f.prac!=='object')f.prac={};
 cleanTree(f.root);reindex(f);return f;
}
function cleanTree(n){const st=[n];while(st.length){const x=st.pop();if(x.k&&!Array.isArray(x.k))delete x.k;if(x.k&&!x.k.length)delete x.k;
 if(x.k){x.k=x.k.filter(c=>c&&typeof c.m==='string');for(const c of x.k)st.push(c);}}}
function saveF(f){if(!f)return;f.updated=now();pend.add(f.id);schedule();}
function saveIdx(){idxPend=true;schedule();}
function schedule(){clearTimeout(saveT);saveT=setTimeout(flush,400);}
// A folder is written whole, so a tab never overwrites a stored copy newer than its own (another tab's edit): it skips
// the write and reloads instead. f.updated moves only on real edits (saveF); the cursor alone never wins over an edit.
function storedUpdated(id){const r=lsGet(FK+id);if(!r)return 0;try{return +JSON.parse(r).updated||0;}catch(e){return 0;}}
function flush(){clearTimeout(saveT);let stale=false;
 for(const id of pend){const f=FO.get(id);if(!f)continue;if(storedUpdated(id)>f.updated){stale=true;continue;}lsSet(FK+id,JSON.stringify(f));}
 pend.clear();if(idxPend){idxPend=false;lsSet(KEY,JSON.stringify(IDX));}
 if(stale||syncMissed)setTimeout(syncIn,0);
}
addEventListener('pagehide',flush);
document.addEventListener('visibilitychange',()=>{if(document.hidden)flush();});
// another tab saved: read its copy. Reading is not an edit, so nothing here is written back (fo.last follows the
// cursor quietly); a sync put off while this tab had its own changes waiting runs after the next flush.
let syncMissed=false;
function syncIn(){
 if(!loaded)return;if(pend.size||idxPend||PR||POP){syncMissed=true;return;}syncMissed=false;   // an open menu acts on the nodes it was opened on
 const curKey=cn?cn._key:'',fid=fo&&fo.id;loadAll();
 fo=FO.get(fid)||FO.get(IDX.cur)||FO.get(IDX.order[0])||null;cn=fo?(fo._by.get(curKey)||fo.root):null;if(fo)fo.last=cn._key;
 if(S.from)S.from=fo&&fo._by.get(S.from._key)||null;
 if(D&&D.open){S.lay=-1;renderAll();}
}
addEventListener('storage',e=>{if(e.key&&e.key.startsWith(KEY)&&!e.key.includes(':broken:')&&e.key!==KEY+':probe')syncIn();});
function uniqName(base){const have=new Set([...FO.values()].map(f=>f.name.toLowerCase()));if(!have.has(base.toLowerCase()))return base;
 for(let i=2;;i++)if(!have.has((base+' '+i).toLowerCase()))return base+' '+i;}
function newId(){return 'f'+now().toString(36)+Math.random().toString(36).slice(2,7);}
function makeFolder(name,side,start,st){
 const f=fixF({name:uniqName((name||'').trim().slice(0,60)||'New folder'),side,start:start&&start!==Chess.START?start:null,created:now(),root:{},prac:{}},newId());
 FO.set(f.id,f);IDX.order.push(f.id);IDX.ui.lastSide=f.side;saveF(f);
 const into=st==='new'?makeStudy(f.name):st||curSt()||makeStudy(f.name);putIn(into,f.id);IDX.study=into.id;saveIdx();S.newRow=false;return f;
}
function trashFolder(f){
 const i=IDX.order.indexOf(f.id);if(i<0)return -1;flush();
 const st=stOf(f.id),si=st?st.fids.indexOf(f.id):-1;if(st)st.fids.splice(si,1);
 IDX.order.splice(i,1);FO.delete(f.id);IDX.trash.unshift({id:f.id,name:f.name,at:now(),i,st:st&&st.id,si});
 while(IDX.trash.length>20){const o=IDX.trash.pop();lsDel(FK+o.id);}
 if(IDX.cur===f.id)IDX.cur=IDX.order[Math.min(i,IDX.order.length-1)]||null;saveIdx();return i;
}
function restoreFolder(id){
 const t=IDX.trash.findIndex(x=>x.id===id);if(t<0)return null;const e=IDX.trash[t];
 const f=readF(id);IDX.trash.splice(t,1);if(!f){saveIdx();return null;}
 FO.set(id,f);IDX.order.splice(Math.min(e.i==null?IDX.order.length:e.i,IDX.order.length),0,id);
 putIn(stById(e.st)||makeStudy(f.name),id,e.si);saveIdx();return f;
}
function dropFolder(f){const i=IDX.order.indexOf(f.id);if(i>=0)IDX.order.splice(i,1);const st=stOf(f.id);if(st){st.fids.splice(st.fids.indexOf(f.id),1);if(!st.fids.length)IDX.studies.splice(IDX.studies.indexOf(st),1);}FO.delete(f.id);pend.delete(f.id);lsDel(FK+f.id);UND.delete(f.id);
 if(IDX.cur===f.id)IDX.cur=IDX.order[0]||null;saveIdx();}
// ---------- tree ops
// _p parent, _ply, _key (path key: uci joined with dots) live off the record (not saved) and are rebuilt after every change.
function reindex(f){
 const by=new Map();let n=0;const r=f.root;def(r,'_p',null);def(r,'_ply',0);def(r,'_key','');by.set('',r);
 const st=[r];
 while(st.length){const x=st.pop();if(!x.k)continue;
  for(const c of x.k){def(c,'_p',x);def(c,'_ply',x._ply+1);def(c,'_key',x._key?x._key+'.'+c.m:c.m);by.set(c._key,c);n++;st.push(c);}}
 def(f,'_by',by);def(f,'_n',n);def(f,'_v',(f._v||0)+1);def(f,'_tp',null);def(f,'_lines',null);
}
function addKid(p,n){(p.k||(p.k=[])).push(n);return n;}
function count(n){let c=0;const st=[n];while(st.length){const x=st.pop();c++;if(x.k)for(const y of x.k)st.push(y);}return c;}
function leaves(n){const out=[];const st=[n];while(st.length){const x=st.pop();if(!x.k||!x.k.length){out.push(x);continue;}for(let i=x.k.length-1;i>=0;i--)st.push(x.k[i]);}return out;}
function firstLeaf(n){while(n.k&&n.k.length)n=n.k[0];return n;}
function pathOf(n){const a=[];for(let x=n;x&&x._p;x=x._p)a.unshift(x);return a;}
function uciOf(n){return pathOf(n).map(x=>x.m);}
function isAnc(a,n){for(let x=n;x;x=x._p)if(x===a)return true;return false;}
function normA(a){const s=[...new Set(a)].filter(x=>/^[GRBY][a-h][1-8]([a-h][1-8])?$/.test(x));
 s.sort((x,y)=>(y.length-x.length)||(x<y?-1:x>y?1:0));return s;}
function clone(n){const c={};for(const k of ['m','s','c','g','a','nm'])if(n[k]!=null&&n[k]!==''&&!(Array.isArray(n[k])&&!n[k].length))c[k]=Array.isArray(n[k])?n[k].slice():n[k];
 if(n.k&&n.k.length)c.k=n.k.map(clone);return c;}
function canon(n){return clone(n);}
function joinC(a,b){if(!b||a===b)return a||b||'';if(!a)return b;if(a.split(' · ').includes(b))return a;return a+' · '+b;}
function mergeFields(d,s){if(s.c)d.c=joinC(d.c,s.c);if(!d.g&&s.g)d.g=s.g;if(s.a&&s.a.length)d.a=normA((d.a||[]).concat(s.a));if(!d.nm&&s.nm)d.nm=s.nm;}
// Merge a plain tree into a folder node: children matched by move, new ones appended, nothing overwritten or reordered.
function mergeInto(d,s,st){
 mergeFields(d,s);
 for(const sc of kids(s)){
  const dc=kids(d).find(x=>x.m===sc.m);
  if(!dc){const wasLeaf=!kids(d).length;const c=addKid(d,clone(sc));st.added+=count(c);st.lines+=leaves(c).length;if(wasLeaf&&d._p!=null)st.ext.push([d._key,c]);if(!st.first)st.first=c;continue;}
  st.same++;mergeInto(dc,sc,st);
 }
}
function mergeTree(f,at,src){
 const st={added:0,same:0,lines:0,ext:[],first:null};mergeInto(at,src,st);reindex(f);
 for(const [k,c] of st.ext){const r=f.prac[k];if(r){f.prac[firstLeaf(c)._key]=Object.assign({},r,{due:now()});delete f.prac[k];}}
 return st;
}
// deleting a line: drop the part of it no other line shares
function soloTop(leaf){let x=leaf;while(x._p&&x._p._p&&kids(x._p).length===1)x=x._p;return x;}   // the part of a line no other line shares
function pruneLine(f,leaf){const x=soloTop(leaf),p=x._p;if(!p)return;p.k.splice(p.k.indexOf(x),1);if(!p.k.length)delete p.k;
 for(const key of Object.keys(f.prac))if(key===x._key||key.startsWith(x._key+'.'))delete f.prac[key];}
function fixCn(){if(!cn||!fo)return;let k=cn._key,n=null;for(;;k=k.slice(0,Math.max(0,k.lastIndexOf('.')))){n=fo._by.get(k);if(n||!k)break;}cn=n||fo.root;}
function delLine(key){const n=fo&&fo._by.get(key);if(!n||!n._p)return;pushU();const t=lineName(n);pruneLine(fo,n);reindex(fo);saveF(fo);fixCn();S.lay=-1;renderAll();
 toast('Deleted ‘'+t+'’.',[{t:'Undo',f:()=>undo()}]);}
// undo: a stack of whole-folder snapshots, 60 deep
function U(f){let u=UND.get(f.id);if(!u){u={u:[],r:[]};UND.set(f.id,u);}return u;}
function snap(f){return JSON.stringify({name:f.name,side:f.side,start:f.start,root:f.root,prac:f.prac});}
function pushU(f){f=f||fo;if(!f)return;const u=U(f);u.u.push(snap(f));if(u.u.length>60)u.u.shift();u.r.length=0;}
function applySnap(f,s){const o=JSON.parse(s);f.name=o.name;f.side=o.side;f.start=o.start;f.root=o.root;f.prac=o.prac||{};cleanTree(f.root);reindex(f);saveF(f);}
function undo(redo){if(!fo)return;const u=U(fo),from=redo?u.r:u.u,to=redo?u.u:u.r;
 if(!from.length){status(redo?'Nothing to redo.':'Nothing to undo.');return;}
 to.push(snap(fo));const key=cn?cn._key:'';applySnap(fo,from.pop());
 let n=null;for(let k=key;;k=k.slice(0,Math.max(0,k.lastIndexOf('.')))){n=fo._by.get(k);if(n||!k)break;}
 cn=n||fo.root;S.lay=-1;renderAll();status(redo?'Redone.':'Undone.');}
// ---------- names: the opening index and line titles
let NAMES=null;
function names(){if(NAMES)return NAMES;NAMES=new Map();
 for(const o of openings()){if(!o||!o[2])continue;const k=String(o[2]).trim().split(/\s+/).join('.');if(!NAMES.has(k))NAMES.set(k,[o[0],o[1]]);}
 return NAMES;}
function opName(n,f){if(!n||(f||fo).start)return null;const N=names();let d=0;
 for(let x=n;x&&x._p;x=x._p,d++){const v=N.get(x._key);if(v)return{eco:v[0],name:v[1],past:d,node:x};}return null;}
const family=s=>String(s||'').split(':')[0].trim();
function stInfo(f){const p=((f||fo).start||Chess.START).split(' ');return{b:p[1]==='b',full:Math.max(1,+p[5]||1)};}
function plyNo(ply,f){const s=stInfo(f),i=ply-1+(s.b?1:0);return{no:s.full+Math.floor(i/2),w:i%2===0};}
function mover(ply,f){return plyNo(ply,f).w?'w':'b';}
function lab(n,f,force){const q=plyNo(n._ply,f);return (q.w?q.no+'.':force===false?'':q.no+'…')+n.s;}
function numbered(nodes,f){return nodes.map((n,i)=>{const q=plyNo(n._ply,f);return q.w?q.no+'.'+n.s:(i===0?q.no+'…'+n.s:n.s);}).join(' ');}
// a line's name as the list shows it (its own name, or Variant N)
function lineName(leaf,f){const l=linesOf(f||fo).find(x=>x.n===leaf);return l?l.t:lineTitle(leaf,f);}
function lineTitle(leaf,f){
 f=f||fo;if(leaf.nm)return leaf.nm;const p=pathOf(leaf);if(!p.length)return 'Start';
 const o=opName(leaf,f);
 if(o){let nm=o.name;const fam=family(nm);if(nm.includes(':')&&f.name.toLowerCase().includes(fam.toLowerCase().replace(/ (defense|defence|opening|game)$/,'')))nm=nm.slice(nm.indexOf(':')+1).trim();
  return o.past?nm+' · '+numbered(p.slice(-Math.min(2,o.past)),f):nm;}
 return numbered(p.slice(-3),f);
}
// the folder's lines (leaves, in tree order) with titles that differ from each other
function linesOf(f){
 f=f||fo;if(f._lines)return f._lines;
 const L=f.root.k?leaves(f.root):[];const out=L.map(n=>({n,key:n._key,t:lineTitle(n,f),mine:hasMine(n,f)}));
 const by=new Map();for(const x of out){if(!by.has(x.t))by.set(x.t,[]);by.get(x.t).push(x);}
 for(const g of by.values()){if(g.length<2)continue;
  for(const x of g){const px=pathOf(x.n);let best=0;
   for(const y of g){if(y===x)continue;const py=pathOf(y.n);let i=0;while(i<px.length&&i<py.length&&px[i]===py[i])i++;best=Math.max(best,i);}
   if(px[best])x.t+=' · '+lab(px[best],f);}}
 // a line you haven't named is listed by number, in tree order (easier to track than long opening names); the opening name stays as its subtitle
 out.forEach((x,i)=>{x.op=x.t;if(!x.n.nm)x.t='Variant '+(i+1);});
 def(f,'_lines',out);return out;
}
function hasMine(leaf,f){for(let x=leaf;x&&x._p;x=x._p)if(mover(x._ply,f)===f.side)return true;return false;}
// practice record state for a line
function endOfDay(t){const d=new Date(t);d.setHours(23,59,59,999);return +d;}
function startOfDay(t){const d=new Date(t);d.setHours(0,0,0,0);return +d;}
function lstate(f,key){const r=f.prac[key];if(!r)return{s:'new',t:'new'};
 if(r.due<=endOfDay(now()))return{s:'due',t:'due'};
 if(r.step>=3)return{s:'learned',t:'learned'};
 const d=Math.max(1,Math.round((startOfDay(r.due)-startOfDay(now()))/DAY));return{s:'later',t:'in '+d+'d'};}
function dueCount(f){let n=0;for(const l of linesOf(f)){if(!l.mine)continue;const s=lstate(f,l.key).s;if(s==='due'||s==='new')n++;}return n;}
// ---------- positions
function posOf(n,f){f=f||fo;const p=Chess.Pos.fromFEN(f.start||Chess.START);for(const x of pathOf(n)){const m=Chess.findMove(p,x.m);if(!m)break;p.make(m);}return p;}
// position key -> paths (transpositions), built lazily after a structural change
function tpMap(f){f=f||fo;if(f._tp)return f._tp;const M=new Map(),p=Chess.Pos.fromFEN(f.start||Chess.START);
 (function walk(n){const k=p.h1+','+p.h2;if(!M.has(k))M.set(k,[]);M.get(k).push(n);
  for(const c of kids(n)){const m=Chess.findMove(p,c.m);if(!m)continue;p.make(m);walk(c);p.unmake();}})(f.root);
 def(f,'_tp',M);return M;}
// ---------- PGN
const NAG2S={1:'!',2:'?',3:'!!',4:'??',5:'!?',6:'?!'};
function tokens(text){
 text=String(text).replace(/^﻿/,'').replace(/\r\n?/g,'\n');
 const out=[],n=text.length;let i=0;
 const word=w=>{
  if(!w)return;
  if(/^(1-0|0-1|1\/2-1\/2|½-½|\*)$/.test(w)){out.push({t:'res'});return;}
  let m=/^(\d+)(\.+|…+)(.*)$/.exec(w);if(m){out.push({t:'num'});word(m[3]);return;}
  if(/^\d+$/.test(w)||/^e\.p\.?$/i.test(w))return;
  if(/^[a-h][1-8][a-h][1-8][qrbnQRBN]?(\.[a-h][1-8][a-h][1-8][qrbnQRBN]?)+$/.test(w)){for(const u of w.split('.'))out.push({t:'mv',v:u,g:''});return;}
  let core=w.replace(/[!?]+$/,'');const sym=w.slice(core.length);core=core.replace(/[+#]+$/,'').replace(/[!?]+$/,'');
  out.push({t:'mv',v:core,g:SYM.includes(sym)?sym:''});
 };
 while(i<n){const ch=text[i];
  if(ch==='%'&&(i===0||text[i-1]==='\n')){while(i<n&&text[i]!=='\n')i++;continue;}
  if(ch===' '||ch==='\n'||ch==='\t'||ch==='\f'||ch==='\v'){i++;continue;}
  if(ch==='{'){let j=text.indexOf('}',i+1);if(j<0)j=n;out.push({t:'c',v:text.slice(i+1,j)});i=j+1;continue;}
  if(ch===';'){let j=text.indexOf('\n',i);if(j<0)j=n;out.push({t:'c',v:text.slice(i+1,j)});i=j;continue;}
  if(ch==='['){const m=/^\[\s*([A-Za-z0-9_]+)\s+"((?:[^"\\]|\\.)*)"\s*\]/.exec(text.slice(i,i+4000));
   if(m){out.push({t:'tag',k:m[1],v:m[2].replace(/\\(.)/g,'$1')});i+=m[0].length;continue;}i++;continue;}
  if(ch==='('||ch===')'){out.push({t:ch});i++;continue;}
  if(ch==='$'){const m=/^\$(\d+)/.exec(text.slice(i,i+8));if(m){out.push({t:'nag',v:+m[1]});i+=m[0].length;}else i++;continue;}
  let j=i;while(j<n&&!/[\s{}()\[\];$]/.test(text[j]))j++;word(text.slice(i,j));i=j;}
 return out;
}
function fenOk(f){try{const b=f.trim().split(/\s+/)[0],rows=b.split('/');if(rows.length!==8)return false;
 if((b.match(/K/g)||[]).length!==1||(b.match(/k/g)||[]).length!==1)return false;
 for(const r of rows){let c=0;for(const ch of r){if(/[1-8]/.test(ch))c+=+ch;else if(/[pnbrqkPNBRQK]/.test(ch))c++;else return false;}if(c!==8)return false;}
 const p=Chess.Pos.fromFEN(f.trim());return !!p;}catch(e){return false;}}
function normFen(f){const p=f.trim().split(/\s+/);while(p.length<6)p.push(['w','-','-','0','1'][p.length-1]);const s=p.slice(0,6).join(' ');return s===Chess.START?null:s;}
function resolve(pos,tok){
 if(/^[a-h][1-8][a-h][1-8][qrbnQRBN]?$/.test(tok)){let u=tok.toLowerCase();const f=Chess.nameSq(u.slice(0,2)),t=Chess.nameSq(u.slice(2,4)),pc=pos.b[f];
  if(Math.abs(pc)===6&&pos.b[t]===(pc>0?4:-4))u=u.slice(0,2)+(t>f?'g':'c')+u[3];return Chess.findMove(pos,u)||0;}
 let s=tok.replace(/[+#!?]/g,'');
 if(/^[0Oo]-[0Oo]-[0Oo]$/.test(s))s='O-O-O';else if(/^[0Oo]-[0Oo]$/.test(s))s='O-O';
 const L=pos.legal();
 if(s==='O-O'||s==='O-O-O')return L.find(m=>((m>>17)&2)&&((((m>>7)&127)>(m&127))===(s==='O-O')))||0;
 s=s.replace(/^([a-h][18]|[a-h]x[a-h][18])=?([nbrqNBRQ])$/,(x,a,p)=>a+'='+p.toUpperCase());
 const tryP=t=>{const r=/^([NBRQK])?([a-h])?([1-8])?[x:]?([a-h][1-8])(?:=([NBRQ]))?$/.exec(t);if(!r)return 0;
  const pt=r[1]?' PNBRQK'.indexOf(r[1]):1,to=Chess.nameSq(r[4]),pr=r[5]?' PNBRQK'.indexOf(r[5]):0;
  const c=L.filter(m=>{const fr=m&127;return ((m>>7)&127)===to&&Math.abs(pos.b[fr])===pt&&((m>>14)&7)===pr&&(!r[2]||'abcdefgh'[fr&7]===r[2])&&(!r[3]||((fr>>4)+1)===+r[3])&&(pt!==1||r[2]||(fr&7)===(to&7));});
  return c.length===1?c[0]:0;};
 let m=tryP(s);
 if(!m&&/^[nrqk]/.test(s))m=tryP(s[0].toUpperCase()+s.slice(1));
 if(!m&&/^b/.test(s))m=tryP('B'+s.slice(1));
 return m;
}
function cmtParse(v){const a=[];let rest=v.replace(/\[%(\w+)\s+([^\]]*)\]/g,(x,cmd,arg)=>{
  if(cmd==='cal'||cmd==='csl')for(const t of arg.split(',')){const s=t.trim();if(/^[GRBY][a-h][1-8]([a-h][1-8])?$/.test(s))a.push(s);}
  return '';}).trim();
 const ln=/^Line:\s*([\s\S]+)$/.exec(rest);return{a,c:ln?'':rest,nm:ln?ln[1].trim():''};}
// split into games, then build each into a plain tree. A move that cannot be read loses only its own branch.
function parseGames(text,opt){
 opt=opt||{};const T=tokens(text),raw=[];let g={tags:{},toks:[],mv:false},depth=0;
 for(const t of T){
  if(t.t==='tag'){if(g.toks.length){raw.push(g);g={tags:{},toks:[],mv:false};depth=0;}g.tags[t.k]=t.v;continue;}
  if(t.t==='(')depth++;else if(t.t===')')depth=Math.max(0,depth-1);
  if(t.t==='res'&&depth===0){raw.push(g);g={tags:{},toks:[],mv:false};continue;}
  if(t.t==='mv')g.mv=true;g.toks.push(t);
 }
 raw.push(g);
 const games=[],skipped=[],bad=[];
 raw.forEach(r=>{if(!r.mv)return;const gi=games.length+bad.length+1,b=buildGame(r,gi,opt);if(b.err){bad.push({game:gi,reason:b.err});return;}games.push(b);skipped.push(...b.skipped);});
 return{games,skipped,bad};
}
function buildGame(g,gi,opt){
 let start=opt.fen||null;
 if(g.tags.FEN){if(!fenOk(g.tags.FEN))return{err:'Game '+gi+' has a position that cannot be set up.'};start=normFen(g.tags.FEN);}
 const fctx={start};const sk=[];
 let pos=Chess.Pos.fromFEN(start||Chess.START);const root={};def(root,'_ply',0);
 let path=[root],pm=[0];const stack=[];let level=0,skipping=false,skipLevel=-1;
 const top=()=>path[path.length-1];
 for(const t of g.toks){
  if(t.t==='('){
   if(skipping){level++;continue;}
   level++;if(path.length<2){stack.push(null);skipping=true;skipLevel=level;continue;}
   stack.push([path.slice(),pm.slice()]);pos.unmake();path.pop();pm.pop();continue;}
  if(t.t===')'){
   if(level===0)continue;
   if(skipping&&level>skipLevel){level--;continue;}
   if(skipping&&level===skipLevel)skipping=false;
   if(skipping){level--;continue;}
   const sv=stack.pop();level--;if(!sv)continue;
   const k=path.length-(sv[0].length-1);for(let i=0;i<k;i++)pos.unmake();pos.make(sv[1][sv[1].length-1]);path=sv[0];pm=sv[1];continue;}
  if(skipping)continue;
  if(t.t==='mv'){
   const m=t.v==='--'||path.length>1000?0:resolve(pos,t.v);
   if(!m){const p=top();sk.push({game:gi,after:p._p!==undefined&&p.s?lab(p,fctx):'the start',token:t.v,no:plyNo(path.length,fctx).no});skipping=true;skipLevel=level;continue;}
   const u=Chess.moveUci(m),p=top();let c=kids(p).find(x=>x.m===u);
   if(!c){c=addKid(p,{m:u,s:Chess.san(pos,m)});}
   def(c,'_p',p);def(c,'_ply',path.length);
   if(t.g&&!c.g)c.g=t.g;pos.make(m);path.push(c);pm.push(m);continue;}
  if(t.t==='nag'){const p=top();if(p!==root&&NAG2S[t.v]&&!p.g)p.g=NAG2S[t.v];continue;}
  if(t.t==='c'){const p=top(),x=cmtParse(t.v);
   if(x.nm&&p!==root){p.nm=x.nm;}
   if(x.c)p.c=joinC(p.c,x.c);if(x.a.length)p.a=normA((p.a||[]).concat(x.a));continue;}
 }
 return{tags:g.tags,start,root,skipped:sk};
}
function cmtOut(n){const a=n.a||[],ar=a.filter(x=>x.length===5),ci=a.filter(x=>x.length===3);
 const parts=[];if(ar.length)parts.push('[%cal '+ar.join(',')+']');if(ci.length)parts.push('[%csl '+ci.join(',')+']');
 if(n.c)parts.push(String(n.c).replace(/}/g,')'));return parts.length?'{ '+parts.join(' ')+' }':'';}
function pgnOf(f){
 const d=new Date(now()),pad=x=>String(x).padStart(2,'0');
 const tag=(k,v)=>'['+k+' "'+String(v).replace(/\\/g,'\\\\').replace(/"/g,'\\"')+'"]';
 const head=[tag('Event',f.name),tag('Site',H.site==='atlas'?'Chess Atlas':'TimeSkipChess'),tag('Date',d.getFullYear()+'.'+pad(d.getMonth()+1)+'.'+pad(d.getDate())),
  tag('White','?'),tag('Black','?'),tag('Result','*'),tag('Orientation',f.side==='b'?'black':'white')];
 if(f.start)head.push(tag('SetUp','1'),tag('FEN',f.start));
 const T=[];const rc=cmtOut(f.root);if(rc)T.push(rc);
 const emit=(n,force)=>{const q=plyNo(n._ply,f);if(q.w)T.push(q.no+'.');else if(force)T.push(q.no+'...');T.push(n.s);
  if(n.g)T.push('$'+(SYM.indexOf(n.g)+1));const c=cmtOut(n);if(c)T.push(c);
  if(n.nm&&!kids(n).length)T.push('{Line: '+String(n.nm).replace(/}/g,')')+'}');return !!c||!!(n.nm&&!kids(n).length);};
 const line=(p,force)=>{while(kids(p).length){const main=p.k[0];let fr=emit(main,force);
  for(let i=1;i<p.k.length;i++){T.push('(');const a=p.k[i],c=emit(a,true);line(a,c);T.push(')');fr=true;}
  force=fr;p=main;}};
 line(f.root,true);T.push('*');
 const lines=[];let cur='';
 for(let t of T){if(t==='(' ){cur+=(cur&&!cur.endsWith('(')?' ':'')+'(';continue;}
  if(t===')'){cur+=')';continue;}
  const sep=cur&&!cur.endsWith('(')?' ':'';
  if(cur&&(cur+sep+t).length>80&&!cur.endsWith('(')){lines.push(cur);cur=t;}else cur+=sep+t;}
 if(cur)lines.push(cur);
 return head.join('\n')+'\n\n'+lines.join('\n')+'\n';
}
// ---------- board (the window's own; the host's board is never touched)
let fo=null,cn=null,PR=null;
const S={fx:new Map(),view:'study',hq:'',newSt:false,edit:null,flip:false,lay:-1,exp:new Set(),noteU:false,newRow:false,newSide:null,renaming:false,bar:false,from:null,notes:true,stT:0,opener:null,pushed:false,big:false,sum:null};
const BD={el:null,sqs:[],pc:new Map(),pos:null,legal:[],flip:null,sel:-1,last:null,marks:[],arrows:[],drag:null,promo:null,lp:0,input:true};
const GLYPH={wK:'♔',wQ:'♕',wR:'♖',wB:'♗',wN:'♘',wP:'♙',bK:'♚',bQ:'♛',bR:'♜',bB:'♝',bN:'♞',bP:'♟'};
const MC={G:'#15781b',R:'#c0392b',B:'#1d5fbf',Y:'#e68f00'};
const NAGC={'!':'#22ac38','!!':'#168226','?':'#e69f00','??':'#df5353','!?':'#ea45d8','?!':'#56b4e9'};   // the usual analysis-board colours
const d2s=i=>{const r=i>>3,c=i&7;return BD.flip?r*16+(7-c):(7-r)*16+c;};
const s2d=s=>{const f=s&7,r=s>>4;return BD.flip?(r<<3)+(7-f):((7-r)<<3)+f;};
const sqN=s=>'abcdefgh'[s&7]+((s>>4)+1);
const nSq=n=>(n.charCodeAt(1)-49)*16+(n.charCodeAt(0)-97);
function bdBuild(){
 const sq=q('.srp-sqs');let h='';
 for(let i=0;i<64;i++){const s=d2s(i),light=((s>>4)+(s&7))%2===1;let co='';
  if((i&7)===0)co+='<span class="srp-co r">'+((s>>4)+1)+'</span>';if(i>>3===7)co+='<span class="srp-co f">'+'abcdefgh'[s&7]+'</span>';
  h+='<div class="srp-sq '+(light?'l':'d')+'" style="--f:'+(i&7)+';--r:'+(i>>3)+'">'+co+'</div>';}   // --f/--r place the board's look (skin.js) on each square
 sq.innerHTML=h;BD.sqs=[...sq.children];q('.srp-pcs').innerHTML='';BD.pc.clear();
}
function pcCode(p){return (p>0?'w':'b')+' PNBRQK'[Math.abs(p)];}
function pcEl(code){const P=pieces();let e;if(P[code]){e=document.createElement('img');e.src=P[code];e.alt='';e.draggable=false;}
 else{e=document.createElement('span');e.textContent=GLYPH[code];e.classList.add('gl');e.style.color=code[0]==='w'?'#fff':'#111';}
 e.classList.add('srp-pc');return e;}
function place(e,s){const i=s2d(s);e.style.left=(i&7)*12.5+'%';e.style.top=(i>>3)*12.5+'%';}
// draw a position; anim: [[from,to],...] slides those pieces in
function bdDraw(pos,o){
 o=o||{};const flip=(fo&&fo.side==='b')!==S.flip;
 if(BD.flip!==flip||!BD.sqs.length){BD.flip=flip;bdBuild();}
 BD.pos=pos;BD.hov=null;BD.legal=BD.input?pos.legal():[];BD.last=o.last||null;BD.marks=o.marks||[];BD.arrows=o.arrows||[];
 if(o.keepSel!==true)BD.sel=-1;
 q('.srp-bd').dataset.fen=pos.toFEN();
 const lay=q('.srp-pcs'),seen=new Set();
 for(let s=0;s<120;s++){if(s&0x88){s+=7;continue;}const p=pos.b[s];if(!p)continue;const code=pcCode(p);seen.add(s);
  let x=BD.pc.get(s);if(x&&x.code===code){x.e.classList.remove('drag');x.e.style.transform='';place(x.e,s);continue;}
  if(x)x.e.remove();const e=pcEl(code);place(e,s);lay.appendChild(e);BD.pc.set(s,{code,e});}
 for(const [s,x] of BD.pc)if(!seen.has(s)){x.e.remove();BD.pc.delete(s);}
 if(o.anim&&!RM())for(const [f,t] of o.anim){const x=BD.pc.get(t);if(!x)continue;const a=s2d(f),b=s2d(t);
  x.e.classList.remove('an');x.e.style.transform='translate('+((a&7)-(b&7))*100+'%,'+((a>>3)-(b>>3))*100+'%)';void x.e.offsetWidth;
  x.e.classList.add('an');x.e.style.transform='';setTimeout(()=>x.e.classList.remove('an'),200);}
 bdMarks();
}
function bdMarks(){
 const pos=BD.pos,ks=pos.ksq[pos.side>0?0:1],chk=pos.inCheck();
 const dests=new Map();if(BD.sel>=0)for(const m of BD.legal)if((m&127)===BD.sel)dests.set((m>>7)&127,m);
 for(let i=0;i<64;i++){const s=d2s(i),c=BD.sqs[i].classList;
  c.toggle('lm',!!BD.last&&(BD.last[0]===s||BD.last[1]===s));c.toggle('sel',BD.sel===s);c.toggle('chk',chk&&s===ks);
  const d=dests.has(s);c.toggle('dot',d&&!pos.b[s]&&!((dests.get(s)>>17)&1));c.toggle('cap',d&&(!!pos.b[s]||!!((dests.get(s)>>17)&1)));}
 const svg=q('.srp-svg');let h='';
 const C=s=>{const i=s2d(s);return[(i&7)+.5,(i>>3)+.5];};
 const arrow=(a,b,col,op,w,hit,u)=>{const [x1,y1]=C(a),[x2,y2]=C(b),dx=x2-x1,dy=y2-y1,L=Math.hypot(dx,dy),ux=dx/L,uy=dy/L,vx=-uy,vy=ux;
  const hl=.42,hw=w*2.4,tx=x2-ux*.12,ty=y2-uy*.12,bx=tx-ux*hl,by=ty-uy*hl,sx=x1+ux*.18,sy=y1+uy*.18;
  const P=[[sx+vx*w,sy+vy*w],[bx+vx*w,by+vy*w],[bx+vx*hw,by+vy*hw],[tx,ty],[bx-vx*hw,by-vy*hw],[bx-vx*w,by-vy*w],[sx-vx*w,sy-vy*w]];
  h+='<polygon points="'+P.map(p=>p[0].toFixed(3)+','+p[1].toFixed(3)).join(' ')+'" style="fill:'+col+'" opacity="'+op+'"/>';
  if(hit)h+='<circle class="hit srp-ah" data-u="'+u+'" cx="'+(tx-ux*.3).toFixed(3)+'" cy="'+(ty-uy*.3).toFixed(3)+'" r=".36" fill="transparent"/>';};
 for(const a of BD.arrows)arrow(nSq(a.u.slice(0,2)),nSq(a.u.slice(2,4)),a.col,a.op,a.w,a.hit,a.u);
 if(BD.hov&&Chess.findMove(pos,BD.hov)){const n=h.length;arrow(nSq(BD.hov.slice(0,2)),nSq(BD.hov.slice(2,4)),MC.B,.8,.085);h=h.slice(0,n)+h.slice(n).replace('<polygon','<polygon data-hov="'+BD.hov+'"');}   // the Database move under the mouse
 for(const m of BD.marks){const col=MC[m[0]]||MC.G;if(m.length===5)arrow(nSq(m.slice(1,3)),nSq(m.slice(3,5)),col,.8,.075);
  else{const [x,y]=C(nSq(m.slice(1,3)));h+='<circle cx="'+x+'" cy="'+y+'" r=".44" fill="none" stroke="'+col+'" stroke-width=".07" opacity=".85"/>';}}
 // the move's symbol (! ? !! ?? !? ?!) as a badge on the piece that just moved, as analysis boards show it
 if(!PR&&cn&&cn._p&&NAGC[cn.g]){   // outside practice the board always shows cn
  const t=cn.m.slice(2,4),[x,y]=C(nSq(t));
  h+='<g class="srp-nag" data-sq="'+t+'"><circle cx="'+(x+.33)+'" cy="'+(y-.33)+'" r=".19" fill="'+NAGC[cn.g]+'" stroke="rgba(0,0,0,.35)" stroke-width=".02"/>'+
   '<text x="'+(x+.33)+'" y="'+(y-.33)+'" dy=".085" text-anchor="middle" font-size="'+(cn.g.length>1?.2:.25)+'" font-weight="800" fill="#fff" font-family="system-ui,sans-serif">'+cn.g+'</text></g>';}
 svg.innerHTML=h;
}
function sqAt(e){const r=q('.srp-bd').getBoundingClientRect(),c=Math.floor((e.clientX-r.left)/r.width*8),w=Math.floor((e.clientY-r.top)/r.height*8);
 if(c<0||c>7||w<0||w>7)return -1;return d2s(w*8+c);}
function markCol(e){return e.shiftKey&&e.altKey?'Y':e.shiftKey?'R':e.altKey?'B':'G';}
function bdDown(e){
 const ah=e.target.closest&&e.target.closest('.srp-ah');
 if(ah&&e.button===0){e.preventDefault();userMove(ah.dataset.u,true);return;}
 if(BD.promo){promoClose();return;}
 const s=sqAt(e);if(s<0)return;
 if(e.button===2){BD.mk={a:s,col:markCol(e)};return;}
 if(e.button!==0)return;
 const el=q('.srp-bd');try{el.setPointerCapture(e.pointerId);}catch(x){}
 BD.drag={s,x:e.clientX,y:e.clientY,on:false,id:e.pointerId,touch:e.pointerType==='touch',was:BD.sel===s,col:markCol(e)};
 if(BD.drag.touch){clearTimeout(BD.lp);BD.lp=setTimeout(()=>{if(BD.drag&&!BD.drag.on){BD.mk={a:BD.drag.s,col:'G'};BD.drag=null;BD.sel=-1;bdMarks();}},350);}
 const p=BD.pos.b[s];
 if(!BD.input)return;
 if(p&&(p>0)===(BD.pos.side>0)){if(BD.sel!==s){BD.sel=s;bdMarks();}}
}
function bdMove(e){
 const d=BD.drag;if(!d||d.id!==e.pointerId)return;
 if(!d.on){if(Math.hypot(e.clientX-d.x,e.clientY-d.y)<3)return;clearTimeout(BD.lp);
  const x=BD.pc.get(d.s);if(!BD.input||!x||BD.sel!==d.s)return;d.on=true;d.el=x.e;x.e.classList.add('drag');}
 d.el.style.transform='translate('+(e.clientX-d.x)+'px,'+(e.clientY-d.y)+'px)';
}
function bdUp(e){
 clearTimeout(BD.lp);
 if(BD.mk){const s=sqAt(e),mk=BD.mk;BD.mk=null;if(s>=0&&(e.button===2||e.pointerType==='touch'))toggleMark(mk.col+sqN(mk.a)+(s===mk.a?'':sqN(s)));return;}
 const d=BD.drag;BD.drag=null;if(!d||!BD.input)return;
 const s=sqAt(e);
 if(d.on){if(s>=0&&s!==d.s&&tryMove(d.s,s,true))return;if(d.el){d.el.classList.remove('drag');d.el.style.transform='';}return;}
 if(s<0)return;
 if(s===BD.sel){if(d.was&&s===d.s){BD.sel=-1;bdMarks();}return;}
 if(BD.sel>=0){if(tryMove(BD.sel,s,false))return;const p=BD.pos.b[s];BD.sel=p&&(p>0)===(BD.pos.side>0)?s:-1;bdMarks();}
}
function tryMove(f,t,dragged){
 const ms=BD.legal.filter(m=>(m&127)===f&&((m>>7)&127)===t);if(!ms.length)return false;
 if(ms.length>1){promoOpen(f,t,dragged);return true;}
 BD.sel=-1;userMove(Chess.moveUci(ms[0]),!dragged);return true;
}
function promoOpen(f,t,dragged){
 const x=BD.pc.get(f);if(x&&dragged){x.e.classList.remove('drag');x.e.style.transform='';}
 const i=s2d(t),w=BD.pos.side>0?'w':'b',box=document.createElement('div');box.className='srp-promo';
 box.style.left=(i&7)*12.5+'%';const top=(i>>3)===0;box.style[top?'top':'bottom']='0';
 box.innerHTML=['Q','N','R','B'].map(p=>{const P=pieces()[w+p];return '<button type="button" data-p="'+p.toLowerCase()+'" aria-label="'+({Q:'Queen',N:'Knight',R:'Rook',B:'Bishop'})[p]+'">'+(P?'<img src="'+P+'" alt="">':GLYPH[w+p])+'</button>';}).join('');
 box.addEventListener('pointerdown',e=>{e.stopPropagation();const b=e.target.closest('button');if(!b)return;e.preventDefault();promoClose();BD.sel=-1;userMove(sqN(f)+sqN(t)+b.dataset.p,true);});
 q('.srp-bd').appendChild(box);BD.promo=box;
}
function promoClose(){if(BD.promo){BD.promo.remove();BD.promo=null;BD.sel=-1;bdMarks();}}
// ---------- editor
function status(t,warn,ms){const e=D&&q('.srp-st');if(!e)return;e.textContent=t||'';e.classList.toggle('warn',!!warn);clearTimeout(S.stT);if(ms)S.stT=setTimeout(()=>{if(e.textContent===t)e.textContent='';},ms);}
function setFolder(f,keyPath){
 if(PR)prStop(true);fo=f||null;IDX.cur=fo?fo.id:null;if(fo){const st=stOf(fo.id);if(st)IDX.study=st.id;}saveIdx();S.flip=false;S.exp.clear();S.bar=false;S.sum=null;S.lay=-1;
 cn=fo?(fo._by.get(keyPath!=null?keyPath:fo.last)||fo.root):null;
}
function setArrows(on){IDX.ui.arrows=on;saveIdx();showCur();renderNav();status(on?'Arrows on: the next moves are shown.':'Arrows off: recall the next moves yourself.',false,2000);}
function sideToMove(n){const p=plyNo((n._ply||0)+1);return p.w?'w':'b';}
function folderArrows(){
 if(!IDX.ui.arrows||PR||!cn)return[];
 return kids(cn).map((c,i)=>({u:c.m,col:i?'#9aa6b4':'var(--acc)',op:i?.55:.85,w:i?.06:.085,hit:true}));
}
function showCur(anim){
 if(!fo){return;}
 const pos=posOf(cn),last=cn._p?[nSq(cn.m.slice(0,2)),nSq(cn.m.slice(2,4))]:null;
 bdDraw(pos,{last,marks:PR?[]:(cn.a||[]),arrows:folderArrows(),anim});
}
function animOf(pos,u){// the squares that move for uci u in pos (castling moves the rook too)
 const f=nSq(u.slice(0,2)),t=nSq(u.slice(2,4)),out=[[f,t]];
 if(Math.abs(pos.b[f])===6&&Math.abs((t&7)-(f&7))===2){const rk=t>f?[f+3,f+1]:[f-4,f-1];out.push(rk);}return out;}
// a move from the board, the arrows, the keyboard API or the tests
function userMove(u,slide){
 if(!fo)return false;
 if(PR)return prMove(u,slide);
 const pos=posOf(cn),m=Chess.findMove(pos,u);if(!m)return false;
 const an=slide?animOf(pos,u):null;
 let c=kids(cn).find(x=>x.m===u);
 if(!c){
  pushU();const sib=kids(cn).length>0,wasLeaf=!kids(cn).length&&cn._p,oldKey=cn._key;
  c=addKid(cn,{m:u,s:Chess.san(pos,m)});reindex(fo);
  if(wasLeaf&&fo.prac[oldKey]){fo.prac[c._key]=Object.assign({},fo.prac[oldKey],{due:now()});delete fo.prac[oldKey];}
  saveF(fo);S.lay=-1;
  if(sib)status('New branch: '+lab(c),false,1500);
  cn=c;renderAll(an);return true;
 }
 go(c,an);return true;
}
function go(n,an){
 if(!fo||!n)return;if(PR)return;cn=n;fo.last=n._key;pend.add(fo.id);schedule();
 S.noteU=false;renderCursor(an);
}
function renderCursor(an){showCur(an);renderMoves();renderDb();renderNotes();renderOp();renderNav();hlLines();gPaint();gFollow();}
function renderAll(an){
 if(!D)return;if(fo&&cn&&fo.last!==cn._key){fo.last=cn._key;pend.add(fo.id);schedule();}
 D.classList.toggle('light',H.theme&&H.theme()==='light');
 D.classList.toggle('home',S.view==='home');syncUrl();
 if(S.view==='home'){if(S.bm)renderBm();else renderHome();return;}
 D.dataset.tab=IDX.ui.tab||'moves';
 q('.srp-mem').hidden=!MEM;
 renderTop();renderLeft();
 const none=!fo;q('.srp-mid').classList.toggle('none',none);
 for(const s of ['.srp-op','.srp-bd','.srp-nav','.srp-tr'])q(s).hidden=none;
 q('.srp-emptyc').hidden=!none;
 if(none){q('.srp-db').hidden=true;q('.srp-emptyc').innerHTML=emptyHTML();q('.srp-ml').innerHTML='<p class="srp-hint">Make a folder first.</p>';q('.srp-notes').hidden=true;q('.srp-pp').hidden=true;q('.srp-ed').hidden=false;gLayout();gPaint();return;}
 q('.srp-notes').hidden=false;
 if(PR||S.bar||S.sum){q('.srp-pp').hidden=false;q('.srp-ed').hidden=true;renderPP();}else{q('.srp-pp').hidden=true;q('.srp-ed').hidden=false;}
 q('.srp-pcap').hidden=!PR;
 showCur(an);renderMoves();renderDb();renderNotes();renderOp();renderNav();gLayout();gPaint();gFollow();
}
function emptyHTML(){
 return '<div class="srp-empty"><button type="button" class="srp-b pri" data-a="newf">'+ICON.folder.replace('<svg','<svg width="18" height="18"')+'New folder</button><div>Make one for each opening, then play or paste its lines.'+
  (H.site==='tsc'?' Or press From the board after a game.':H.site==='atlas'?' Or pick a line in the atlas and press Add to folder.':'')+'</div></div>';}
function renderTop(){
 const n=q('.srp-fname'),st=curSt();q('.srp-crumb').textContent=st?st.name:'';q('.srp-crumb').hidden=q('.srp-sl').hidden=!st;
 if(!S.renaming){n.innerHTML='<span>'+esc(fo?fo.name:'No folder yet')+'</span>'+(fo?ICON.pen:'');n.disabled=!fo;n.title=fo?'Rename':'';}
 q('.srp-side').hidden=!fo;
 for(const b of D.querySelectorAll('[data-side]'))b.setAttribute('aria-pressed',String(!!fo&&b.dataset.side===fo.side));
 const pr=q('[data-a=prac]'),ok=fo&&linesOf(fo).some(l=>l.mine);
 pr.disabled=!fo||(!ok&&!PR);pr.title=!fo?'':!fo.root.k?'Add a line first':!ok?'Add at least one move of yours first.':'Practise this folder (P)';
 pr.textContent=PR?'Stop':'Practice';
 const op=q('[data-a=open]');op.textContent=H.openLabel||'Open on board';op.hidden=!H.openLine||!fo;
}
function folderRow(f){
 const L=linesOf(f),due=dueCount(f),on=f===fo&&!!f,open=fOpen(f)&&!!L.length,ph=isPhone();
 let h='<div class="srp-f'+(on?' on':'')+'" data-f="'+f.id+'" role="button" tabindex="0" aria-current="'+on+'">'+(ph?'<span class="srp-dot '+f.side+'" title="'+(f.side==='w'?'You play White':'You play Black')+'"></span>':'<button type="button" class="srp-fx" data-fx="'+f.id+'" aria-expanded="'+open+'"'+(L.length?'':' disabled')+' aria-label="'+(open?'Hide':'Show')+' its lines" title="'+(f.side==='w'?'You play White':'You play Black')+(L.length?' · '+(open?'hide':'show')+' its lines':'')+'"><span class="srp-dot '+f.side+'"></span></button>')+'<span class="nm">'+esc(f.name)+'</span>'+
  '<span class="srp-cnt">'+L.length+(due?' · <b>'+due+' due</b>':'')+'</span><button type="button" class="srp-dots" data-fm="'+f.id+'" aria-label="Folder menu" title="Folder menu">'+ICON.dots+'</button></div>';
 if(open&&!isPhone())h+=linesHTML(f);
 return h;
}
// a folder's lines show under it while it is the open folder; its circle shows or hides them by hand (kept until you open that folder again)
function fOpen(f){return S.fx.has(f.id)?S.fx.get(f.id):f===fo;}
const rin=(t,id,v,lbl)=>'<input class="srp-in srp-rin" data-rin="'+t+'|'+esc(id)+'" maxlength="80" value="'+esc(v)+'" aria-label="'+lbl+'">';
function lineRow(f,l){const st=l.mine?lstate(f,l.key):null,cur=f===fo;
 if(cur&&S.edit&&S.edit.t==='ln'&&S.edit.id===l.key)return '<div class="srp-ln ed">'+rin('ln',l.key,l.n.nm||l.t,'Line name')+'</div>';
 return '<div class="srp-ln'+(cur&&cn&&cn._key===l.key?' on':'')+'" data-l="'+esc(l.key)+'"'+(cur?'':' data-lf="'+f.id+'"')+' role="button" tabindex="0" title="'+esc((l.op!==l.t?l.op+'\n':'')+numbered(pathOf(l.n),f))+'"><span class="t">'+esc(l.t)+'</span>'+(st?'<span class="srp-pill '+st.s+'">'+st.t+'</span>':'')+
  (cur?'<button type="button" class="srp-dots" data-lm="'+esc(l.key)+'" aria-label="Line menu" title="Rename or delete">'+ICON.dots+'</button>':'')+'</div>';}
function linesHTML(f){return linesOf(f).map(l=>lineRow(f,l)).join('');}
function renderLeft(){
 const L=q('.srp-left');let h='<div class="srp-rail"><button type="button" data-a="drawer" title="Folders" aria-label="Folders">'+ICON.folder.replace('<svg','<svg width="18" height="18"')+'</button>'+
  stFolders(curSt()).map(f=>{const id=f.id;return '<button type="button" data-f="'+id+'" class="'+(f===fo?'on':'')+'" title="'+esc(f.name)+'">'+esc(f.name.trim().slice(0,2))+'</button>';}).join('')+'</div>';
 h+='<div class="srp-fl"><button type="button" class="srp-b srp-new" data-a="newf">+ New folder</button>';
 if(S.newRow){const sd=S.newSide||newSide();
  h+='<div class="srp-nf"><input class="srp-in srp-nfn" maxlength="60" placeholder="Opening name, e.g. Najdorf" aria-label="Folder name"><div class="srp-row"><span class="srp-seg" role="group" aria-label="Your side"><button type="button" data-ns="w" aria-pressed="'+(sd==='w')+'">White</button><button type="button" data-ns="b" aria-pressed="'+(sd==='b')+'">Black</button></span><button type="button" class="srp-b pri" data-a="create">Create</button></div></div>';}
 for(const f of stFolders(curSt()))h+=folderRow(f);
 const st0=curSt(),tr=IDX.trash.filter(t=>!st0||!t.st||t.st===st0.id||!stById(t.st));
 if(tr.length)h+='<details class="srp-del"><summary>Recently deleted ('+tr.length+')</summary>'+tr.map(t=>'<div class="srp-ln"><span class="t">'+esc(t.name)+'</span><button type="button" class="srp-b q" data-restore="'+t.id+'">Restore</button></div>').join('')+'</details>';
 h+='</div>';
 const keep=L.querySelector('.srp-nfn'),val=keep&&keep.value;
 L.innerHTML=h;
 const ni=L.querySelector('.srp-nfn');if(ni){if(val)ni.value=val;if(S.newRow==='focus'){S.newRow=true;setTimeout(()=>ni.focus(),0);}}
 q('.srp-lines').innerHTML=fo?(linesOf(fo).length?linesHTML(fo):'<p class="srp-hint">No lines yet. Play the first moves of your opening, or paste a PGN.</p>'):'';
 bindRin();
}
function bindRin(){const inp=D.querySelector('.srp-rin');if(!inp||inp.dataset.b)return;inp.dataset.b=1;
 const [t,id]=inp.dataset.rin.split('|');let done=false;
 const fin=ok=>{if(done)return;done=true;const v=inp.value;S.edit=null;if(ok){if(t==='st')renameSt(id,v);else{const n=fo&&fo._by.get(id);if(n&&v.trim()!==lineName(n)&&v.trim()!==lineTitle(n))nameLine(n,v);}}if(t==='st')renderHome();else renderLeft();};
 inp.addEventListener('keydown',e=>{e.stopPropagation();if(e.key==='Enter'){e.preventDefault();fin(true);}else if(e.key==='Escape'){e.preventDefault();fin(false);}});
 inp.addEventListener('blur',()=>fin(true));setTimeout(()=>{inp.focus();inp.select();},0);}
function lineMenu(key,anchor){const n=fo&&fo._by.get(key);if(!n)return;
 const l=linesOf(fo).find(x=>x.key===key),mine=!!(l&&l.mine);
 pop(anchor,[{t:'Practise this line',dis:!mine,title:mine?'Test yourself on just this line':'No moves of yours in this line yet',f:()=>{if(PR)prStop(true);S.from=null;prStart('one',null,key);}},{t:'Rename',f:()=>{S.edit={t:'ln',id:key};renderLeft();}},{sep:1},{t:'Delete line',dng:1,f:()=>delLine(key)}],{head:esc(lineName(n))+(n.nm?'':' · '+esc(lineTitle(n)))});}
function hlLines(){for(const e of D.querySelectorAll('.srp-ln[data-l]:not([data-lf])'))e.classList.toggle('on',!!cn&&e.dataset.l===cn._key);}
function renderOp(){
 const e=q('.srp-op');if(!fo){e.textContent='';return;}
 let t='';if(!fo.start){const o=opName(cn);if(o)t=o.eco+' · '+o.name+(o.past?' · '+pl(o.past,'move')+' past the book name':'');}
 if(PR)t='';
 if(fo._n>5000)t=(t?t+' · ':'')+'Large folder: the tree may be slow on phones.';
 e.textContent=t;e.title=t;
 // transpositions
 const tr=q('.srp-tr');tr.innerHTML='';
 if(!PR&&cn._p){const M=tpMap(),p=posOf(cn),o=(M.get(p.h1+','+p.h2)||[]).filter(x=>x!==cn);
  if(o.length){const x=o[0],pp=pathOf(x);tr.innerHTML='Same position as '+esc(numbered(pp.slice(-4)))+(pp.length>4?'':'')+' · <button type="button" data-go="'+esc(x._key)+'">Go</button>';}}
 if(!PR&&!fo.root.k)tr.textContent='Play the first moves of your opening, or paste a PGN.';
}
// the position on the board, on the TimeSkipChess board in a new tab (moves from the start; a folder with its own start position goes as a game from there)
function anUrl(n){const base=H.site==='tsc'&&/^https?:/.test(location.protocol)?location.origin+location.pathname:'https://timeskipchess.github.io/',u=uciOf(n);
 return fo.start?base+'#game='+encodeURIComponent(fo.start.replace(/ /g,'_'))+'~'+u.join('.'):base+(u.length?'#line='+u.join('.'):'');}
// ---------- bookmarks: positions you keep (a folder and the moves to it), all in one place on My studies
const bmHas=(f,n)=>IDX.bm.some(x=>x.f===f.id&&x.k===n._key);
function bmLive(){return IDX.bm.filter(x=>{const f=FO.get(x.f);return f&&x.k&&f._by.get(x.k);});}
function bmToggle(){if(!fo)return;const n=PR?(PR.view||PR.node):cn;if(!n||!n._p)return;const i=IDX.bm.findIndex(x=>x.f===fo.id&&x.k===n._key);
 if(i>=0){const old=IDX.bm.splice(i,1)[0];saveIdx();renderNav();toast('Bookmark removed.',[{t:'Undo',f:()=>{IDX.bm.splice(i,0,old);saveIdx();renderNav();}}],4000);return;}
 IDX.bm.unshift({f:fo.id,k:n._key,t:now()});saveIdx();renderNav();toast('Bookmarked '+lab(n)+'. Find it under Bookmarks on My studies.',[],3500);}
function thumbAt(n,f){let pos;try{pos=posOf(n,f);}catch(e){pos=Chess.Pos.fromFEN(Chess.START);}const flip=f.side==='b';let h='';
 for(let i=0;i<64;i++){const r=i>>3,c=i&7,sq=flip?r*16+(7-c):(7-r)*16+c,p=pos.b[sq];h+='<i class="'+((r+c)&1?'d':'l')+'">'+(p?pcHTML(pcCode(p)):'')+'</i>';}
 return '<div class="srp-th" aria-hidden="true">'+h+'</div>';}
function renderBm(){const el=q('.srp-home'),L=bmLive();
 let h='<div class="srp-hw"><div class="srp-hh"><button type="button" class="srp-b q" data-a="bmback">'+ICON.back+'<span>My studies</span></button><h2>'+ICON.bm+'Bookmarks</h2><span class="srp-sp"></span><button type="button" class="srp-b ic q" data-a="close" aria-label="Close" title="Close (Esc)">'+ICON.x+'</button></div>';
 if(!L.length)h+='<div class="srp-hempty">'+ICON.bm.replace('<svg','<svg width="34" height="34"')+'<div>No bookmarks yet. In a study, press the bookmark button under the board to keep that position here,<br>so positions that look alike are easy to find and compare.</div></div>';
 else h+='<div class="srp-bmg">'+L.map(x=>{const f=FO.get(x.f),n=f._by.get(x.k),st=stOf(f.id);
  return '<div class="srp-bmc" data-bmo="'+esc(x.f+'|'+x.k)+'" role="button" tabindex="0" title="'+esc(numbered(pathOf(n),f))+'">'+thumbAt(n,f)+'<div class="srp-bmt"><b>'+esc(f.name)+'</b><small>'+(st&&st.name!==f.name?esc(st.name)+' · ':'')+esc(lab(n,f))+'</small></div>'+
   '<button type="button" class="srp-dots" data-bmx="'+esc(x.f+'|'+x.k)+'" aria-label="Remove bookmark" title="Remove bookmark">'+ICON.x.replace('<svg','<svg width="14" height="14"')+'</button></div>';}).join('')+'</div>';
 el.innerHTML=h+'</div>';}
function bmOpen(v){const E=ent(v);if(!E.f||!E.f._by.get(E.key))return;const st=stOf(E.f.id);S.view='study';S.bm=false;if(st)IDX.study=st.id;setFolder(E.f,E.key);renderAll();G.v='';gLayout();gFollow(true);}
function renderNav(){
 const nav=q('.srp-nav');if(!nav.dataset.b){nav.dataset.b=1;
  nav.innerHTML='<button type="button" class="srp-b ic" data-nv="first" aria-label="Start" title="Start (Home)">'+ICON.first+'</button><button type="button" class="srp-b ic" data-nv="prev" aria-label="Back" title="Back (←)">'+ICON.prev+'</button><button type="button" class="srp-b ic" data-nv="next" aria-label="Forward" title="Forward (→)">'+ICON.next+'</button><button type="button" class="srp-b ic" data-nv="last" aria-label="End of line" title="End of line (End)">'+ICON.last+'</button>'+
   '<button type="button" class="srp-b ic" data-nv="flip" aria-label="Flip the board" title="Flip (F)">'+ICON.flip+'</button><button type="button" class="srp-b srp-hints" data-nv="hints" aria-pressed="true" title="Show the next moves as arrows (A)">Arrows</button><button type="button" class="srp-b" data-nv="board">From the board</button><button type="button" class="srp-b" data-nv="undo" title="Undo (Ctrl+Z)">'+ICON.undo+'Undo</button><button type="button" class="srp-b ic srp-bmb" data-nv="bm" aria-pressed="false" aria-label="Bookmark this position" title="Bookmark this position (B)">'+ICON.bm+'</button><a class="srp-b srp-an" data-nv="analyse" target="_blank" rel="noopener" title="Try other moves from here on the TimeSkipChess board, with Stockfish (opens a new tab; your folder is not changed)">'+ICON.ext+'Analyse</a>';}
 const ed=!PR&&!!fo,pat=PR&&(PR.view||PR.node);
 {const m=nav.querySelector('[data-nv=bm]'),at=PR?pat:cn,on=!!(fo&&at&&bmHas(fo,at));m.disabled=!fo||!at||!at._p;m.setAttribute('aria-pressed',String(on));m.title=on?'Bookmarked: press to remove (B)':'Bookmark this position (B)';}
 {const a=nav.querySelector('[data-nv=analyse]'),at=PR?pat:cn;if(fo&&at){a.href=anUrl(at);a.removeAttribute('aria-disabled');}else{a.removeAttribute('href');a.setAttribute('aria-disabled','true');}}
 for(const b of nav.querySelectorAll('[data-nv]')){const k=b.dataset.nv;
  if(PR&&(k==='first'||k==='prev'))b.disabled=!pat._p;else if(PR&&(k==='next'||k==='last'))b.disabled=!PR.view;
  else if(k==='first'||k==='prev')b.disabled=!ed||!cn._p;else if(k==='next'||k==='last')b.disabled=!ed||!kids(cn).length;else if(k==='undo')b.disabled=!ed||!U(fo).u.length;else if(k==='flip')b.disabled=!fo;else if(k==='hints'){b.disabled=!fo||!!PR;b.setAttribute('aria-pressed',String(!!IDX.ui.arrows));b.title=IDX.ui.arrows?'Arrows show the next moves. Turn off to recall them yourself (A)':'Arrows off: recall the next moves yourself. Turn on to see them (A)';}}
 const fb=nav.querySelector('[data-nv=board]'),bl=hostLine();fb.hidden=!ed||!bl||!bl.uci.length;
 if(bl&&fo){const same=(bl.start||null)===(fo.start||null);fb.disabled=!same;fb.title=same?'Add the moves on the main board to this folder':'This folder starts from a different position';}
}
function hostLine(){if(!H.boardLine)return null;try{const l=H.boardLine();if(!l||!Array.isArray(l.uci))return null;return{start:l.start&&l.start!==Chess.START?normFen(l.start):null,uci:l.uci.slice()};}catch(e){return null;}}
// the move list: numbered pairs, variations indented under the move they replace
function renderMoves(){
 const box=q('.srp-ml');if(!fo){box.innerHTML='';return;}
 if(PR){const p=pathOf(PR.node);box.innerHTML=p.length?'<div>'+p.map((n,i)=>mvHTML(n,i===0,true)).join('')+'</div>':'<p class="srp-hint">Your moves appear here.</p>';return;}
 if(!fo.root.k){box.innerHTML='<p class="srp-hint">Play the first moves of your opening, or paste a PGN.</p>';const c=cmHTML(fo.root);if(c)box.innerHTML=c+box.innerHTML;return;}
 const on=new Set();for(let x=cn;x;x=x._p)on.add(x);for(let x=cn;x.k&&x.k.length;){x=x.k[0];on.add(x);}
 const big=fo._n>3000;
 const line=(p,lv,force)=>{let h='';while(kids(p).length){const main=p.k[0];h+=mvHTML(main,force,on.has(main));force=!!main.c;
   for(let i=1;i<p.k.length;i++)h+=varHTML(p.k[i],lv+1);if(p.k.length>1)force=true;p=main;}return h;};
 const varHTML=(n,lv)=>{const inCur=isAnc(n,cn),len=depthOf(n);
  if(!inCur&&!S.exp.has(n._key)&&(big||lv>2||len>8))return '<button type="button" class="srp-chip" data-x="'+esc(n._key)+'" title="'+esc(numbered([n]))+'…">'+esc(lab(n))+' +'+(count(n)-1)+'</button>';
  return '<div class="srp-var'+(lv>4?' deep':'')+'">'+mvHTML(n,true,on.has(n))+line(n,lv,!!n.c)+'</div>';};
 box.innerHTML=cmHTML(fo.root)+'<div>'+line(fo.root,0,true)+'</div>';
 const c=box.querySelector('.cur');if(c)c.scrollIntoView({block:'nearest'});
}
function depthOf(n){let d=0;while(n){d++;n=n.k&&n.k[0];}return d;}
function cmHTML(n){return n.c?'<span class="srp-cm">'+esc(n.c)+'</span>':'';}
function mvHTML(n,force,onp){const q2=plyNo(n._ply);
 return '<span class="srp-mv'+(n===cn||(PR&&n===(PR.view||PR.node))?' cur':'')+(onp?'':' off')+'" data-p="'+esc(n._key)+'">'+(q2.w?'<span class="srp-num">'+q2.no+'.</span>':force?'<span class="srp-num">'+q2.no+'…</span>':'')+esc(n.s)+(n.g?'<span class="srp-sym">'+esc(n.g)+'</span>':'')+'</span>'+(PR?'':cmHTML(n));}
function renderNotes(){
 if(!fo||PR)return;
 const ta=q('.srp-ta'),root=!cn._p;
 q('.srp-nl').textContent=root?'About this folder':'Note on '+lab(cn);
 if(document.activeElement!==ta){ta.value=cn.c||'';}
 ta.placeholder=root?'What this folder is for':'Note for this move';fitTa();
 for(const b of D.querySelectorAll('.srp-syms button')){b.disabled=root;b.setAttribute('aria-pressed',String(!root&&cn.g===b.dataset.g));}
}
function fitTa(){const ta=q('.srp-ta');ta.style.height='auto';ta.style.height=Math.min(ta.scrollHeight+2,6*19.6+18)+'px';}
// ---------- edits
function setNote(v){if(!fo)return;if(!S.noteU){pushU();S.noteU=true;}const t=v.trim().slice(0,2000);if(t)cn.c=t;else delete cn.c;saveF(fo);S.lay=-1;
 clearTimeout(S.noteT);S.noteT=setTimeout(()=>{renderMoves();gPaint();},250);}
function setSym(g){if(!fo||!cn._p)return;pushU();if(cn.g===g)delete cn.g;else cn.g=g;saveF(fo);renderMoves();renderNotes();gPaint();if(!PR&&BD.pos)bdMarks();}
function toggleMark(m){if(!fo||PR)return;pushU();const a=new Set(cn.a||[]);if(a.has(m))a.delete(m);else{
  // one mark per square / arrow whatever the colour: a new colour replaces the old one
  for(const x of [...a])if(x.slice(1)===m.slice(1))a.delete(x);a.add(m);}
 const n=normA([...a]);if(n.length)cn.a=n;else delete cn.a;saveF(fo);bdMarks2();}
function bdMarks2(){BD.marks=cn.a||[];bdMarks();}
function delFrom(n){
 if(!fo||!n||!n._p||PR)return;pushU();const p=n._p,c=count(n)-1,l=lab(n),k=n._key;
 p.k.splice(p.k.indexOf(n),1);if(!p.k.length)delete p.k;
 for(const key of Object.keys(fo.prac))if(key===k||key.startsWith(k+'.'))delete fo.prac[key];
 reindex(fo);saveF(fo);cn=p;S.lay=-1;renderAll();
 toast('Deleted '+l+(c?' and '+pl(c,'move')+' after it':'')+'.',[{t:'Undo',f:()=>undo()}]);
}
function promote(n){if(!fo||!n._p)return;pushU();for(let x=n;x._p;x=x._p){const a=x._p.k,i=a.indexOf(x);if(i>0){a.splice(i,1);a.unshift(x);}}
 reindex(fo);saveF(fo);S.lay=-1;renderAll();status('Main line now goes through '+lab(n)+'.',false,2500);}
function moveSib(n,d){if(!fo||!n._p)return;const a=n._p.k,i=a.indexOf(n),j=i+d;if(j<0||j>=a.length)return;pushU();a.splice(i,1);a.splice(j,0,n);reindex(fo);saveF(fo);S.lay=-1;renderAll();}
function nameLine(n,v){pushU();v=(v||'').trim().slice(0,80);if(v)n.nm=v;else delete n.nm;reindex(fo);saveF(fo);renderAll();}
// ---------- My studies (the page that lists every study)
function stInfo2(st){let lines=0,mine=0,got=0,due=0;for(const f of stFolders(st)){for(const l of linesOf(f)){lines++;if(!l.mine)continue;mine++;const r=f.prac[l.key];got+=r?Math.min(r.step||0,3)/3:0;}due+=dueCount(f);}
 return{lines,mine,due,pct:mine?Math.round(got/mine*100):0};}
function pcHTML(code){const P=pieces();return P[code]?'<img src="'+P[code]+'" alt="" draggable="false">':'<span class="gl" style="color:'+(code[0]==='w'?'#fff':'#111')+'">'+GLYPH[code]+'</span>';}
function thumb(f){let n=f?f.root:null;for(let i=0;n&&n.k&&n.k.length&&i<8;i++)n=n.k[0];
 let pos;try{pos=f?posOf(n,f):Chess.Pos.fromFEN(Chess.START);}catch(e){pos=Chess.Pos.fromFEN(Chess.START);}
 const flip=!!f&&f.side==='b';let h='';
 for(let i=0;i<64;i++){const r=i>>3,c=i&7,sq=flip?r*16+(7-c):(7-r)*16+c,p=pos.b[sq];h+='<i class="'+((r+c)&1?'d':'l')+'">'+(p?pcHTML(pcCode(p)):'')+'</i>';}
 return '<div class="srp-th" aria-hidden="true">'+h+'</div>';}
function studyCard(st){const fs=stFolders(st),k=stInfo2(st);
 if(S.edit&&S.edit.t==='st'&&S.edit.id===st.id)return '<div class="srp-sc ed">'+thumb(fs[0])+'<div class="srp-si">'+rin('st',st.id,st.name,'Study name')+'</div><div></div><div></div></div>';
 return '<div class="srp-sc" data-st="'+st.id+'" role="button" tabindex="0">'+thumb(fs[0])+'<div class="srp-si"><b>'+esc(st.name)+'</b><small>'+
  (fs.length?pl(fs.length,'folder')+' · '+pl(k.lines,'line')+(fs.length>1||fs[0].name!==st.name?' · '+esc(fs.map(f=>f.name).join(', ')):''):'Empty: open it to add a folder')+'</small></div>'+
  '<div class="srp-spg">'+k.pct+'%<span class="bar"><b style="width:'+k.pct+'%"></b></span>'+(k.due?'<em>'+k.due+' to practise</em>':k.mine?'All practised for today':'')+'</div>'+
  '<button type="button" class="srp-dots" data-stm="'+st.id+'" aria-label="Study menu" title="Study menu">'+ICON.dots+'</button></div>';}
function renderHome(){
 const el=q('.srp-home'),v=S.hq.trim().toLowerCase();
 const L=IDX.studies.filter(st=>!v||st.name.toLowerCase().includes(v)||stFolders(st).some(f=>f.name.toLowerCase().includes(v)));
 let h='<div class="srp-hw"><div class="srp-hh"><h2>'+ICON.folder+'My studies</h2><span class="srp-sp"></span>'+
  '<button type="button" class="srp-b q" data-a="bm" title="Positions you bookmarked">'+ICON.bm+'<span>Bookmarks'+(bmLive().length?' ('+bmLive().length+')':'')+'</span></button><button type="button" class="srp-b q dsk" data-a="io">Import</button><button type="button" class="srp-b pri" data-a="newst">+<span> Create a study</span></button>'+
  '<button type="button" class="srp-b ic q" data-a="close" aria-label="Close" title="Close (Esc)">'+ICON.x+'</button></div>';
 if(S.newSt)h+='<div class="srp-nst"><input class="srp-in srp-nsn" maxlength="60" placeholder="Study name, e.g. English" aria-label="Study name"><button type="button" class="srp-b pri" data-a="mkst">Create</button><button type="button" class="srp-b q" data-a="nost">Cancel</button></div>';
 if(!IDX.studies.length)h+='<div class="srp-hempty">'+ICON.folder.replace('<svg','<svg width="34" height="34"')+'<div>A study holds one opening: its folders, each with your lines.<br>'+
  (H.site==='tsc'?'Make one here, or press From the board after a game.':H.site==='atlas'?'Make one here, or pick a line in the atlas and press Add to folder.':'Make one to start.')+'</div>'+(S.newSt?'':'<button type="button" class="srp-b pri" data-a="newst">+ Create a study</button>')+'</div>';
 else{h+='<input class="srp-in srp-hs" type="search" placeholder="Search studies and folders" aria-label="Search" value="'+esc(S.hq)+'">'+
  '<div class="srp-hcol"><b>Studies</b><span>Progress</span><span></span></div>'+(L.length?L.map(studyCard).join(''):'<div class="srp-hempty">No study matches “'+esc(S.hq)+'”.</div>');}
 h+='</div>';
 const hs=el.querySelector('.srp-hs'),hadF=!!hs&&document.activeElement===hs,pos=hadF?hs.selectionStart:0,nsv=el.querySelector('.srp-nsn'),nv=nsv&&nsv.value;
 el.innerHTML=h;
 const hs2=el.querySelector('.srp-hs');if(hs2){hs2.addEventListener('input',()=>{S.hq=hs2.value;renderHome();});if(hadF){hs2.focus();hs2.setSelectionRange(pos,pos);}}
 const ns=el.querySelector('.srp-nsn');if(ns){if(nv)ns.value=nv;if(S.newSt==='focus'){S.newSt=true;setTimeout(()=>ns.focus(),0);}}
 bindRin();
}
function goHome(){if(PR)prStop(true);popClose();S.view='home';S.bm=false;S.newRow=false;renderAll();setTimeout(()=>{const c=q('.srp-sc[data-st="'+(IDX.study||'')+'"]')||q('.srp-sc');if(c)c.focus({preventScroll:false});},0);}
function openStudy(st){if(!st)return;S.view='study';S.hq='';IDX.study=st.id;const fs=stFolders(st);setFolder(fo&&fs.includes(fo)?fo:fs[0]||null);IDX.study=st.id;saveIdx();
 if(!fs.length)S.newRow='focus';renderAll();G.v='';gLayout();G.sx=G.sy=0;gFollow(true);}
function createStudy(){const inp=q('.srp-nsn');const st=makeStudy(inp?inp.value:'');S.newSt=false;openStudy(st);status('Study made. Now make its first folder.',false,4000);}
function renameSt(id,v){const st=stById(id);v=(v||'').trim().slice(0,60);if(!st||!v||v===st.name)return;st.name=v;saveIdx();}
function delStudy(st){const fs=stFolders(st),name=st.name,at=IDX.studies.indexOf(st),ids=fs.map(f=>f.id);
 for(const f of fs)trashFolder(f);IDX.studies.splice(IDX.studies.indexOf(st),1);if(IDX.study===st.id)IDX.study=null;if(fo&&ids.includes(fo.id))setFolder(null);saveIdx();renderAll();
 toast('Deleted ‘'+name+'’'+(ids.length?' and its '+pl(ids.length,'folder'):'')+'.',[{t:'Undo',f:()=>{const back={id:st.id,name:st.name,fids:[]};IDX.studies.splice(Math.min(at,IDX.studies.length),0,back);
  for(const id of ids){const t=IDX.trash.find(x=>x.id===id);if(t){t.st=back.id;t.si=null;}restoreFolder(id);}saveIdx();renderAll();}}],8000);}
function stMenu(st,anchor){const n=stFolders(st).length,sd=stSide(st),to=sd==='w'?'b':'w';
 pop(anchor,[{t:'Open',f:()=>openStudy(st)},{t:'Rename',f:()=>{S.edit={t:'st',id:st.id};renderHome();}},
  multiItem(st),
  {t:'Copy link',small:'#/'+stSlug(st),title:'A link that opens this study (on this device)',f:()=>copy(location.origin.replace(/^null$/,'')+stUrl(st)).then(()=>toast('Link copied.',[],2500))},
  {t:sd==='mix'?'You play both sides':sd==='w'?'You play White':'You play Black',small:sd==='mix'?'all White':'switch to '+(to==='w'?'White':'Black'),title:'Every folder in this study opens with the board from this side',f:()=>setStSide(st,sd==='mix'?'w':to)},{sep:1},{t:'Delete study',small:n?'and its '+pl(n,'folder'):'',dng:1,f:()=>delStudy(st)}],{head:esc(st.name)});}
// a study's side: the side of its folders (set for all at once from the study menu); new folders in it start on that side
function stSide(st){if(!st)return IDX.ui.lastSide||'w';const ss=new Set(stFolders(st).map(f=>f.side));return ss.size>1?'mix':ss.size?[...ss][0]:st.side||IDX.ui.lastSide||'w';}
function newSide(){const sd=stSide(curSt());return sd==='mix'?IDX.ui.lastSide||'w':sd;}
function setStSide(st,s){st.side=s;for(const f of stFolders(st))if(f.side!==s){if(f===fo)pushU();f.side=s;reindex(f);saveF(f);}
 IDX.ui.lastSide=s;saveIdx();if(fo&&stFolders(st).includes(fo)){S.flip=false;S.lay=-1;}renderAll();toast('‘'+st.name+'’: you play '+(s==='w'?'White':'Black')+'. Its folders open from that side.',[],3000);}
function setSide(s){if(!fo||fo.side===s)return;pushU();fo.side=s;IDX.ui.lastSide=s;reindex(fo);saveF(fo);S.flip=false;S.lay=-1;renderAll();}
function renameF(f,v){v=(v||'').trim().slice(0,60);if(!v||v===f.name)return;if(f===fo)pushU();f.name=v;reindex(f);saveF(f);renderAll();}
function createFolder(){
 const inp=q('.srp-nfn');const f=makeFolder(inp?inp.value:'',S.newSide||newSide());S.newRow=false;S.newSide=null;q('.srp-left').classList.remove('drawer');
 setFolder(f,'');renderAll();status('Folder made. Play the first moves of your opening, or paste a PGN.',false,4000);return f;}
function dupFolder(f){flush();const g=fixF(JSON.parse(JSON.stringify({name:uniqName(f.name+' copy'),side:f.side,start:f.start,root:f.root,prac:{},created:now()})),newId());
 FO.set(g.id,g);IDX.order.splice(IDX.order.indexOf(f.id)+1,0,g.id);const st=stOf(f.id);if(st)putIn(st,g.id,st.fids.indexOf(f.id)+1);else fixStudies();saveF(g);saveIdx();setFolder(g,'');renderAll();status('Made "'+g.name+'".',false,3000);}
function delFolder(f){
 const name=f.name,id=f.id,st=stOf(f.id),i=trashFolder(f);if(i<0)return;if(f===fo){setFolder(stFolders(st)[0]||null);if(st)IDX.study=st.id;}
 renderAll();toast('Deleted ‘'+name+'’.',[{t:'Undo',f:()=>{const g=restoreFolder(id);if(g){setFolder(g);renderAll();}}}],8000);}
function moveFolder(f,d){const st=stOf(f.id);if(!st)return;const a=st.fids,i=a.indexOf(f.id),j=i+d;if(j<0||j>=a.length)return;a.splice(i,1);a.splice(j,0,f.id);saveIdx();renderLeft();}
function toStudy(f,st){if(!st)st=makeStudy(f.name);putIn(st,f.id);IDX.study=st.id;saveIdx();renderAll();status('Moved ‘'+f.name+'’ to '+st.name+'.',false,3000);}
function studyMenu(f,anchor){const cur=stOf(f.id),others=IDX.studies.filter(x=>x!==cur);
 pop(anchor,others.map(x=>({t:x.name,small:pl(stFolders(x).length,'folder'),f:()=>toStudy(f,x)})).concat(others.length?[{sep:1}]:[],[{t:'+ New study “'+f.name+'”',f:()=>toStudy(f,null)}]),{head:'Move ‘'+esc(f.name)+'’ to'});}
// typed or pasted moves: where they attach, and a live caption
function typePlan(text){
 const t=text.trim();if(!t)return null;
 if(/^\s*\[/.test(t)||/(^|\s)(1-0|0-1|1\/2-1\/2|\*)\s*\S/.test(t))return{multi:true};
 const tryAt=(n,fen)=>{const r=parseGames(t,{fen});const g=r.games[0];if(!g)return{err:r.bad[0]?r.bad[0].reason:'No moves to add.'};return{g,sk:r.skipped,at:n};};
 const fromRoot=/^\s*1\s*\./.test(t)||!cn._p;
 // "7...Nd7" or "12.Be3": start at the move with that number on the way to the cursor, when there is one
 let at=cn;const mn=/^\s*(\d+)\s*(\.\.\.|…|\.)/.exec(t);
 if(mn&&!fromRoot){const want=+mn[1],blk=mn[2]!=='.';for(let x=cn;x;x=x._p){const q2=plyNo(x._ply+1);if(q2.no===want&&q2.w===!blk){at=x;break;}}}
 let r=fromRoot?tryAt(fo.root,fo.start):tryAt(at,posOf(at).toFEN());
 if(!fromRoot&&(r.err||(r.sk.length&&!kids(r.g.root).length))){const r2=tryAt(fo.root,fo.start);if(!r2.err&&kids(r2.g.root).length&&(!r2.sk.length||r2.sk[0].no>1))r=r2;}
 if(r.err)return{err:r.err};
 let n=r.g.root,mv=0;while(n.k&&n.k.length){n=n.k[0];mv++;}
 const base=r.at._ply,fake={start:fo.start};
 const endL=mv?(()=>{const q2=plyNo(base+mv,fake);return q2.no+(q2.w?'.':'…')+n.s;})():'';
 return{at:r.at,g:r.g,mv,end:endL,sk:r.sk,total:count(r.g.root)-1};
}
function typeCaption(){
 const inp=q('.srp-type'),cap=q('.srp-cap');const p=fo?typePlan(inp.value):null;cap.classList.remove('bad');inp.dataset.ok='';
 if(!p){cap.textContent='';return;}
 if(p.multi){cap.textContent='A PGN: press Enter to add every game in it.';inp.dataset.ok='1';return;}
 if(p.err){cap.textContent=p.err;cap.classList.add('bad');return;}
 if(p.sk.length){const s=p.sk[0];cap.textContent='Move '+s.no+' ‘'+s.token+'’ is not legal here';cap.classList.add('bad');return;}
 if(!p.total){cap.textContent='';return;}
 cap.textContent=pl(p.total,'move')+' · ends '+p.end+(p.at===fo.root&&cn._p?' · from the start':'');inp.dataset.ok='1';
}
function typeCommit(){
 const inp=q('.srp-type');if(!fo||inp.dataset.ok!=='1')return;const p=typePlan(inp.value);if(!p||p.err||(p.sk&&p.sk.length))return;
 if(p.multi){const r=importText(inp.value);if(r&&(r.added||r.same))inp.value='';typeCaption();return;}
 pushU();const st=mergeTree(fo,p.at,p.g.root);saveF(fo);
 let n=p.at;let g=p.g.root;while(g.k&&g.k.length){g=g.k[0];n=kids(n).find(x=>x.m===g.m)||n;}
 cn=n;S.lay=-1;inp.value='';typeCaption();renderAll();
 status(st.added?'Added '+pl(st.added,'move')+(st.same?' · '+st.same+' already here':'')+'.':'Already in this folder.',false,3000);
}
function fromBoard(){const bl=hostLine();if(!fo||!bl||!bl.uci.length)return;if((bl.start||null)!==(fo.start||null)){status('This folder starts from a different position.',true,3000);return;}
 const g=parseGames(bl.uci.join(' '),{fen:fo.start}).games[0];if(!g)return;pushU();const st=mergeTree(fo,fo.root,g.root);saveF(fo);
 let n=fo.root;for(const u of bl.uci){const c=kids(n).find(x=>x.m===u);if(!c)break;n=c;}cn=n;S.lay=-1;renderAll();
 status(st.added?'Added '+pl(st.added,'new move')+' from the board.':'Those moves are already here.',false,3000);}
function openOnBoard(){
 if(!fo||!H.openLine)return;let r;try{r=H.openLine(uciOf(cn),fo.start,fo.side);}catch(e){r='That did not work here.';}
 if(typeof r==='string'){status(r,true,6000);return;}
 if(r!==false)close();
}
// ---------- graph: every branch as one strip, laid out once per change and only repainted as the cursor moves
const G={cv:null,ctx:null,z:1,sx:0,sy:0,W:0,H:0,dpr:1,ent:[],cols:[],pos:new Map(),v:'',lanes:1,maxPly:0,anim:0,ptr:new Map(),pinch:null,tip:null,lp:0,titles:new Map()};
// each move is a pill in its ply's column: the text sits inside, links run pill to pill, a branch point carries a
// fold button (− shows its side branches, + hides them). No opening names here: the list on the left names the lines.
const COL=92,LANE=36,X0=52,Y0=24,PH=22;
function gLayout(){   // cached per tree: a reload or undo makes new nodes, so the root object is part of the key
 if(!fo){G.ent=[];G.cols=[];G.pos.clear();G.v='';return;}
 if(!G.fold)G.fold=new Set();
 const v=fo.id+':'+fo._v+':'+G.fold.size+':'+[...G.fold].join(',');if(G.v===v&&G.root===fo.root)return;G.v=v;G.root=fo.root;G.pos.clear();G.ent=[];G.cols=[];let lane=0,maxP=0;
 const L=n=>{const e={n,ply:n._ply,lane:0,pw:0};G.pos.set(n,e);const k=G.fold.has(n._key)?kids(n).slice(0,1):kids(n);
  if(!k.length)e.lane=lane++;else{L(k[0]);e.lane=G.pos.get(k[0]).lane;for(let i=1;i<k.length;i++)L(k[i]);}
  G.ent.push(e);if(e.ply>maxP)maxP=e.ply;(G.cols[e.ply]||(G.cols[e.ply]=[])).push(e);};
 L(fo.root);for(const c of G.cols)if(c)c.sort((a,b)=>a.lane-b.lane);G.lanes=Math.max(1,lane);G.maxPly=maxP;
}
const gx=p=>X0+p*COL*G.z-G.sx,gy=l=>Y0+l*LANE*G.z-G.sy;
function gSize(){const r=G.cv.getBoundingClientRect(),dpr=window.devicePixelRatio||1;
 if(r.width!==G.W||r.height!==G.H||dpr!==G.dpr){G.W=r.width;G.H=r.height;G.dpr=dpr;G.cv.width=Math.max(1,Math.round(r.width*dpr));G.cv.height=Math.max(1,Math.round(r.height*dpr));}}
function gVars(){const cs=getComputedStyle(D),g=k=>cs.getPropertyValue(k).trim();return{text:g('--text'),muted:g('--muted'),acc:g('--acc'),line2:g('--line2'),panel:g('--panel'),bg:g('--bg')};}
function gText(n){if(!n._p)return 'Start';const q2=plyNo(n._ply);return (q2.w?q2.no+'. ':q2.no+'… ')+n.s+(n.g||'');}
function gPaint(){
 if(!G.cv||!D||!D.open)return;gSize();const c=G.ctx,W=G.W,Hh=G.H;c.setTransform(G.dpr,0,0,G.dpr,0,0);c.clearRect(0,0,W,Hh);
 const empty=!fo||!fo.root.k;q('.srp-gempty').textContent=empty?(fo?'Play a move, type moves, or paste a PGN. Branches appear here.':''):'';
 q('.srp-gn').textContent=fo&&fo._n?pl(fo._n,'move'):'';q('[data-a=fit]').hidden=empty;
 if(empty||!G.ent.length)return;
 const V=gVars(),z=G.z,cur=PR?PR.node:cn,path=new Set();for(let x=cur;x;x=x._p)path.add(x);
 const only=PR?path:null,ff=getComputedStyle(D).fontFamily,light=D.classList.contains('light');
 const p0=Math.max(0,Math.floor((G.sx-X0)/(COL*z))-1),p1=Math.min(G.maxPly,Math.ceil((G.sx+W-X0)/(COL*z))+1);
 const l0=(G.sy-Y0)/(LANE*z)-2,l1=(G.sy+Hh-Y0)/(LANE*z)+2;
 // a faint band behind every other full move, so columns read at a glance
 c.fillStyle=light?'rgba(0,0,0,.035)':'rgba(255,255,255,.028)';
 for(let p=Math.max(1,p0);p<=p1;p++){if(plyNo(p).no%2)continue;c.fillRect(gx(p)-COL*z/2,0,COL*z,Hh);}
 // pill sizes first (the links start and end at their edges)
 const fz=Math.round(Math.max(8,Math.min(13,12*z))),ph=PH*z,maxW=COL*z-14;
 for(let p=p0;p<=p1;p++){const col=G.cols[p];if(!col)continue;
  for(const e of col){let f=fz;c.font='600 '+f+'px '+ff;let tw=c.measureText(gText(e.n)).width;
   while(tw+14*z>maxW&&f>7){f--;c.font='600 '+f+'px '+ff;tw=c.measureText(gText(e.n)).width;}e.fz=f;e.pw=Math.min(maxW,tw+14*z);}}
 // links: other branches first, then the way to the cursor on top
 const pw=e=>e.pw||40*z;
 for(const pass of [0,1]){c.beginPath();
  for(let p=Math.max(1,p0);p<=p1+1;p++){const col=G.cols[p];if(!col)continue;
   for(const e of col){const on=path.has(e.n);if(only&&!on)continue;if((pass===1)!==on)continue;const pe=G.pos.get(e.n._p);if(!pe)continue;
    if(Math.max(e.lane,pe.lane)<l0||Math.min(e.lane,pe.lane)>l1)continue;
    const x1=gx(pe.ply)+pw(pe)/2+(kids(pe.n).length>1&&!PR?9*z:0),y1=gy(pe.lane),x2=gx(e.ply)-pw(e)/2,y2=gy(e.lane);c.moveTo(x1,y1);
    if(y1===y2)c.lineTo(x2,y2);else{const mx=x1+(x2-x1)*.5;c.bezierCurveTo(mx,y1,mx,y2,x2,y2);}}}
  c.strokeStyle=pass?V.acc:(light?'rgba(0,0,0,.22)':'rgba(255,255,255,.18)');c.lineWidth=pass?2:1.2;c.stroke();}
 // the pills
 let drawn=0;c.textAlign='center';c.textBaseline='middle';
 for(let p=p0;p<=p1;p++){const col=G.cols[p];if(!col)continue;
  for(const e of col){if(e.lane<l0||e.lane>l1)continue;const n=e.n,on=path.has(n);if(only&&!on)continue;
   const x=gx(p),y=gy(e.lane),w=e.pw,wm=!n._p||plyNo(n._ply).w;drawn++;
   c.beginPath();c.roundRect(x-w/2,y-ph/2,w,ph,Math.min(8*z,ph/2));
   c.fillStyle=!n._p?(light?'#e8e3d8':'#2a2f38'):wm?'#f3efe6':'#0b0d11';c.fill();
   if(n===cur){c.lineWidth=2.5;c.strokeStyle=V.acc;c.stroke();}
   else if(on){c.lineWidth=1.6;c.strokeStyle=V.acc;c.stroke();}
   else if(!wm||!n._p){c.lineWidth=1;c.strokeStyle=light?'rgba(0,0,0,.25)':'rgba(255,255,255,.2)';c.stroke();}
   c.font='600 '+e.fz+'px '+ff;c.fillStyle=!n._p?(light?'#333':'#dfe3ea'):wm?'#16130d':'#eef0f3';c.fillText(gText(n),x,y+.5);
   if(!PR&&n.c){c.beginPath();c.arc(x+w/2-3*z,y-ph/2+3*z,3.4*z,0,7);c.fillStyle='#64e986';c.fill();c.lineWidth=z;c.strokeStyle='rgba(0,0,0,.45)';c.stroke();}   // has a note: green, apart from the gold of the move pills
   // fold button on a branch point
   if(!PR&&kids(n).length>1){const bx=x+w/2+5*z,r=6.5*z,f=G.fold.has(n._key);c.beginPath();c.arc(bx,y,r,0,7);c.fillStyle=V.acc;c.fill();
    c.strokeStyle='#14110a';c.lineWidth=Math.max(1.2,1.6*z);c.beginPath();c.moveTo(bx-r*.5,y);c.lineTo(bx+r*.5,y);if(f){c.moveTo(bx,y-r*.5);c.lineTo(bx,y+r*.5);}c.stroke();}
  }}
 G.drawn=drawn;
}
function gAt(cx,cy){if(!G.cv||!fo)return null;const r=G.cv.getBoundingClientRect(),x=cx-r.left,y=cy-r.top,z=G.z;
 const p=Math.round((x+G.sx-X0)/(COL*z)),col=G.cols[p];if(!col)return null;const l=(y+G.sy-Y0)/(LANE*z);
 let best=null,bd=.5;for(const e of col){const d=Math.abs(e.lane-l);if(d<bd){bd=d;best=e;}}
 if(!best)return null;if(PR){const pt=new Set();for(let x2=PR.node;x2;x2=x2._p)pt.add(x2);if(!pt.has(best.n))return null;}
 const w=best.pw||40*z,dx=x-gx(p),dy=y-gy(best.lane);
 if(!PR&&kids(best.n).length>1&&Math.hypot(dx-(w/2+5*z),dy)<=9*z)return{n:best.n,fold:true};
 if(Math.abs(dx)>w/2+3||Math.abs(dy)>PH*z/2+4)return null;return{n:best.n};}
function gHit(cx,cy){const h=gAt(cx,cy);return h&&!h.fold?h.n:null;}
function gToggleFold(n){if(!G.fold)G.fold=new Set();if(G.fold.has(n._key))G.fold.delete(n._key);else G.fold.add(n._key);G.v='';gLayout();gClamp();gPaint();}
function gClamp(){const cw=X0*2+G.maxPly*COL*G.z+220,ch=Y0+G.lanes*LANE*G.z+20;
 G.sx=Math.max(0,Math.min(G.sx,Math.max(0,cw-G.W)));G.sy=Math.max(0,Math.min(G.sy,Math.max(0,ch-G.H)));}
function gFollow(jump){
 if(!G.cv||!fo||!D.open)return;gSize();
 // the cursor inside a folded branch: open that fold so it can be seen
 let ch=false;for(let x=PR?PR.node:cn;x&&x._p;x=x._p)if(G.fold&&G.fold.has(x._p._key)&&x._p.k[0]!==x){G.fold.delete(x._p._key);ch=true;}
 if(ch){G.v='';gLayout();gPaint();}
 const e=G.pos.get(PR?PR.node:cn);if(!e||!G.W)return;
 const x=gx(e.ply),y=gy(e.lane),W=G.W,Hh=G.H;
 if(x>W*.15&&x<W*.85&&y>Hh*.15&&y<Hh*.85&&!jump)return;
 let tx=G.sx,ty=G.sy;if(x<W*.15||x>W*.85||jump)tx=G.sx+x-W*.4;if(y<Hh*.15||y>Hh*.85||jump)ty=G.sy+y-Hh/2;
 const fx=G.sx,fy=G.sy;G.sx=tx;G.sy=ty;gClamp();tx=G.sx;ty=G.sy;G.sx=fx;G.sy=fy;
 cancelAnimationFrame(G.anim);
 if(jump||RM()){G.sx=tx;G.sy=ty;gPaint();return;}
 const t0=performance.now();const step=t=>{const k=Math.min(1,(t-t0)/180),e2=1-Math.pow(1-k,3);G.sx=fx+(tx-fx)*e2;G.sy=fy+(ty-fy)*e2;gPaint();if(k<1)G.anim=requestAnimationFrame(step);};
 G.anim=requestAnimationFrame(step);
}
function gFit(){if(!G.cv||!fo)return;gSize();const cw=X0*2+G.maxPly*COL+200,ch=Y0+G.lanes*LANE+10;
 G.z=Math.max(.5,Math.min(1.6,Math.min(G.W/cw,G.H/ch)));G.sx=0;G.sy=0;gPaint();}
function gZoom(k,px,py){const z2=Math.max(.5,Math.min(1.6,G.z*k));if(z2===G.z)return;
 const wx=(px+G.sx-X0)/(COL*G.z),wy=(py+G.sy-Y0)/(LANE*G.z);G.z=z2;G.sx=X0+wx*COL*z2-px;G.sy=Y0+wy*LANE*z2-py;gClamp();gPaint();}
function gTip(n,cx,cy){
 if(!n||!n._p){if(G.tip)G.tip.hidden=true;return;}
 if(!G.tip){G.tip=document.createElement('div');G.tip.className='srp-tip';D.appendChild(G.tip);}
 const p=pathOf(n),t=numbered(p.length>14?p.slice(-14):p);G.tip.innerHTML=esc((p.length>14?'… ':'')+t)+(n.c?'<i>'+esc(n.c.slice(0,80))+(n.c.length>80?'…':'')+'</i>':'');
 G.tip.hidden=false;const w=G.tip.offsetWidth,h=G.tip.offsetHeight;G.tip.style.left=Math.min(innerWidth-w-8,cx+14)+'px';G.tip.style.top=Math.max(8,cy-h-12)+'px';}
function gEvents(){
 const cv=G.cv;
 cv.addEventListener('pointerdown',e=>{cv.focus({preventScroll:true});G.ptr.set(e.pointerId,{x:e.clientX,y:e.clientY});try{cv.setPointerCapture(e.pointerId);}catch(x){}
  if(G.ptr.size===2){const [a,b]=[...G.ptr.values()];G.pinch={d:Math.hypot(a.x-b.x,a.y-b.y),z:G.z};G.drag=null;clearTimeout(G.lp);return;}
  if(e.button!==0)return;G.drag={x:e.clientX,y:e.clientY,sx:G.sx,sy:G.sy,on:false,id:e.pointerId};
  if(e.pointerType==='touch'){clearTimeout(G.lp);G.lp=setTimeout(()=>{if(G.drag&&!G.drag.on){const n=gHit(G.drag.x,G.drag.y);G.drag=null;if(n&&!PR)nodeMenu(n,{x:e.clientX,y:e.clientY});}},450);}});
 cv.addEventListener('pointermove',e=>{
  if(G.ptr.has(e.pointerId))G.ptr.set(e.pointerId,{x:e.clientX,y:e.clientY});
  if(G.pinch&&G.ptr.size===2){const [a,b]=[...G.ptr.values()],d=Math.hypot(a.x-b.x,a.y-b.y),r=cv.getBoundingClientRect();gZoom(G.pinch.z*d/G.pinch.d/G.z,(a.x+b.x)/2-r.left,(a.y+b.y)/2-r.top);return;}
  const d=G.drag;
  if(d&&d.id===e.pointerId){if(!d.on&&Math.hypot(e.clientX-d.x,e.clientY-d.y)>4){d.on=true;clearTimeout(G.lp);gTip(null);}
   if(d.on){cancelAnimationFrame(G.anim);G.sx=d.sx-(e.clientX-d.x);G.sy=d.sy-(e.clientY-d.y);gClamp();gPaint();}return;}
  if(e.pointerType==='mouse'&&!e.buttons)gTip(gHit(e.clientX,e.clientY),e.clientX,e.clientY);});
 const up=e=>{G.ptr.delete(e.pointerId);clearTimeout(G.lp);if(G.ptr.size<2)G.pinch=null;const d=G.drag;G.drag=null;
  if(d&&d.id===e.pointerId&&!d.on&&e.type==='pointerup'){const h=gAt(e.clientX,e.clientY);if(h&&!PR){if(h.fold)gToggleFold(h.n);else go(h.n);}}};
 cv.addEventListener('pointerup',up);cv.addEventListener('pointercancel',up);
 cv.addEventListener('pointerleave',()=>gTip(null));
 cv.addEventListener('wheel',e=>{e.preventDefault();const r=cv.getBoundingClientRect();cancelAnimationFrame(G.anim);
  if(e.ctrlKey){gZoom(Math.exp(-e.deltaY*.01),e.clientX-r.left,e.clientY-r.top);return;}
  const k=e.deltaMode?20:1;if(e.shiftKey)G.sy+=(e.deltaY||e.deltaX)*k;else G.sx+=(Math.abs(e.deltaX)>Math.abs(e.deltaY)?e.deltaX:e.deltaY)*k;gClamp();gPaint();},{passive:false});
 cv.addEventListener('contextmenu',e=>{e.preventDefault();const n=gHit(e.clientX,e.clientY);if(n&&!PR)nodeMenu(n,{x:e.clientX,y:e.clientY});});
 // the strip's top edge: drag to make it taller or shorter
 const hd=q('.srp-gh');hd.addEventListener('pointerdown',e=>{e.preventDefault();hd.setPointerCapture(e.pointerId);const y0=e.clientY,h0=IDX.ui.graphH;
  const mv=ev=>{const h=Math.max(110,Math.min(380,h0-(ev.clientY-y0)));IDX.ui.graphH=h;D.style.setProperty('--gh',h+'px');};
  const fin=()=>{hd.removeEventListener('pointermove',mv);hd.removeEventListener('pointerup',fin);saveIdx();gPaint();};
  hd.addEventListener('pointermove',mv);hd.addEventListener('pointerup',fin);});
 if(window.ResizeObserver)new ResizeObserver(()=>{if(D.open)gPaint();}).observe(q('.srp-graph'));
}
// ---------- practice
// a queue entry is a line key in the open folder, or folderId|key when a drill runs over several chapters
function ent(e){const i=e.indexOf('|');return i<0?{f:fo,key:e}:{f:FO.get(e.slice(0,i))||null,key:e.slice(i+1)};}
function entOk(e){const E=ent(e);return !!(E.f&&E.f._by.get(E.key));}
const qkey=k=>PR&&PR.fids?fo.id+'|'+k:k;
const shuf=k=>{for(let i=k.length-1;i>0;i--){const j=Math.floor(Math.random()*(i+1));[k[i],k[j]]=[k[j],k[i]];}return k;};
// keep the drill going while it moves to another chapter's line
function swapFo(f){fo=f;IDX.cur=f.id;saveIdx();S.flip=false;S.exp.clear();S.lay=-1;cn=f._by.get(f.last)||f.root;}
function prQueue(scope,from,one){
 if(scope==='multi')return shuf((one||[]).map(id=>FO.get(id)).filter(Boolean).flatMap(f=>linesOf(f).filter(l=>l.mine).map(l=>f.id+'|'+l.key)));   // every line of the chosen chapters, mixed
 if(scope==='one')return one&&fo._by.get(one)?[one]:[];   // just this line
 const L=linesOf(fo).filter(l=>l.mine&&(!from||isAnc(from,l.n)));
 if(scope==='all')return L.map(l=>l.key);
 if(scope==='shuffle')return shuf(L.map(l=>l.key));   // every line once, random order
 const due=L.filter(l=>lstate(fo,l.key).s==='due').sort((a,b)=>fo.prac[a.key].due-fo.prac[b.key].due),nw=L.filter(l=>!fo.prac[l.key]);
 return due.concat(nw).map(l=>l.key);
}
function prCounts(from){return{due:prQueue('due',from).length,all:prQueue('all',from).length};}
function prBar(){if(!fo)return;if(PR){prStop();return;}S.sum=null;S.bar=!S.bar;if(S.bar){const c=prCounts(S.from);S.scope=c.due?'due':'all';}renderAll();
 if(S.bar&&isPhone()){IDX.ui.tab='moves';D.dataset.tab='moves';}}
function prStart(scope,from,one){
 if(!fo)return;const queue=prQueue(scope,from,one);if(!queue.length){status(from?'No lines of yours after that move.':'Add at least one move of yours first.',true,3000);return;}
 S.bar=false;S.sum=null;S.scope=scope;S.from=from||null;
 PR={scope,from:from||null,one:one||null,fids:scope==='multi'?one:null,queue,i:0,res:[],slips:0,rq:new Set(),node:fo.root,target:null,miss:0,here:0,between:false,paused:false,timer:0,missed:[],cap:'',capc:'',arrow:null,note:'',known:new Set()};
 if(isPhone()){IDX.ui.tab='moves';}prLine();
}
function prLine(){
 if(!PR)return;clearTimeout(PR.timer);
 while(PR.i<PR.queue.length&&!entOk(PR.queue[PR.i]))PR.i++;
 if(PR.i>=PR.queue.length){prEnd();return;}
 {const E=ent(PR.queue[PR.i]);if(E.f!==fo)swapFo(E.f);PR.target=fo._by.get(E.key);}PR.redo=PR.redoKey===PR.queue[PR.i];PR.redoKey=null;PR.node=fo.root;PR.view=null;PR.miss=0;PR.here=0;PR.between=false;PR.paused=false;PR.arrow=null;PR.note='';PR.last=null;
 S.flip=false;PR.cap=sideToMove(fo.root)===fo.side?'Your move.':'';PR.capc='';
 // a move you have already played right in this session, from the same position, is played for you: the line starts at your first new position.
 // A redo replays everything, and a line you know to the end still asks its last move of yours.
 if(!PR.redo&&IDX.ui.skipKnown!==false){let n=fo.root,skip=0,lastMine=null,lastSkip=0;
  while(n!==PR.target&&kids(n).length){const c=toward(n,PR.target);if(!c)break;
   if(sideToMove(n)===fo.side){if(!PR.known.has(fo.id+'|'+n._key+'>'+c.m))break;lastMine=n;lastSkip=skip;skip++;}n=c;}
  if((n===PR.target||!kids(n).length)&&lastMine){n=lastMine;skip=lastSkip;}
  if(skip){PR.node=n;PR.cap='Skipped '+pl(skip,'move')+' you already played. Your move.';}}
 renderAll();prNext();
}
function toward(n,t){return kids(n).find(c=>c===t||isAnc(c,t));}
function prNext(){
 if(!PR)return;const n=PR.node;
 if(n===PR.target||!kids(n).length){prDone();return;}
 if(sideToMove(n)!==fo.side){const c=toward(n,PR.target)||n.k[0];prShow();PR.timer=setTimeout(()=>{if(!PR)return;const pos=posOf(PR.node);PR.node=c;PR.here=0;PR.arrow=null;PR.cap='Your move.';PR.capc='';prShow(PR.view?null:animOf(pos,c.m));renderMoves();gPaint();gFollow();prNext();},420);return;}
 PR.cap=PR.cap||'Your move.';prShow();
}
function prShow(an){
 if(!PR)return;const n=PR.node,v=PR.view,mine=!v&&!PR.between&&sideToMove(n)===fo.side&&kids(n).length>0&&n!==PR.target;BD.input=mine;
 const at=v||n,last=at._p?[nSq(at.m.slice(0,2)),nSq(at.m.slice(2,4))]:null;
 bdDraw(posOf(at),{last,marks:!v&&PR.notes!==false&&S.notes&&PR.note?(n.a||[]):[],arrows:!v&&PR.arrow?[{u:PR.arrow,col:'var(--acc)',op:.9,w:.085}]:[],anim:an});
 const cap=q('.srp-pcap');cap.textContent=v?'Looking back. ▶ or → returns to '+(PR.between?'the end of the line.':'your move.'):PR.cap||'';cap.className='srp-pcap'+(!v&&PR.capc?' '+PR.capc:'');
 renderNav();
 q('.srp-pnote').textContent=S.notes&&PR.note?PR.note:'';
 renderPP();
}
function prNav(a){if(!PR)return;const n=PR.node,at=PR.view||n;let v=PR.view;
 if(a==='first')v=n===fo.root?null:fo.root;else if(a==='prev'){if(at._p)v=at._p;}else if(a==='last')v=null;
 else if(a==='next'&&v){const c=kids(v).find(x=>x===n||isAnc(x,n));v=!c||c===n?null:c;}
 if(v===PR.view)return;const from=PR.view||n,fwd=a==='next'&&v!==from._p;PR.view=v;
 const to=v||n;prShow(fwd&&to._p===from?animOf(posOf(from),to.m):null);renderMoves();}
function glow(s,cls,ms){const i=s2d(s),e=BD.sqs[i];if(!e)return;e.classList.add(cls);setTimeout(()=>e.classList.remove(cls),ms);}
function firstPick(c){const ls=leaves(c).filter(l=>hasMine(l,fo));for(const l of ls){const s=lstate(fo,l._key).s;if(s==='due'||s==='new')return l;}return ls[0]||firstLeaf(c);}
function prMove(u,slide){
 if(!PR||PR.between||PR.view||sideToMove(PR.node)!==fo.side)return false;
 const pos=posOf(PR.node),m=Chess.findMove(pos,u);if(!m)return false;
 const c=kids(PR.node).find(x=>x.m===u),to=nSq(u.slice(2,4)),fr=nSq(u.slice(0,2));
 if(c){
  if(!PR.here)PR.known.add(fo.id+'|'+PR.node._key+'>'+u);   // right first time: a later line that goes the same way skips it
  if(c!==PR.target&&!isAnc(c,PR.target))PR.target=firstPick(c);
  PR.node=c;PR.here=0;PR.arrow=null;PR.note=c.c||'';PR.cap=c.c&&S.notes?'':'Good.';PR.capc=c.c&&S.notes?'':'ok';
  prShow(slide?animOf(pos,u):null);glow(to,'okg',250);renderMoves();gPaint();gFollow();
  prNext();return true;
 }
 PR.miss++;PR.here++;PR.slips++;const exp=toward(PR.node,PR.target);
 if(exp&&!PR.missed.includes(qkey(exp._key)))PR.missed.push(qkey(exp._key));
 const tmp=posOf(PR.node);tmp.make(m);bdDraw(tmp,{});
 PR.cap=PR.here>=2&&exp?'Your move here: '+exp.s:'Not in this folder. Try again.';PR.capc='no';
 if(PR.here>=2&&exp)PR.arrow=exp.m;
 setTimeout(()=>{if(!PR)return;prShow(RM()?null:[[to,fr]]);glow(fr,'nog',450);},slide?170:30);
 return true;
}
function prHint(){if(!PR||PR.between)return;const exp=toward(PR.node,PR.target);if(!exp||sideToMove(PR.node)!==fo.side)return;
 if(!PR.arrow){PR.miss++;PR.slips++;if(!PR.missed.includes(qkey(exp._key)))PR.missed.push(qkey(exp._key));}PR.arrow=exp.m;PR.here=Math.max(PR.here,2);PR.cap='Your move here: '+exp.s;PR.capc='';prShow();}
function prDone(){
 const key=PR.target._key,qk=qkey(key),clean=PR.miss===0,t=now();
 const r=Object.assign({step:-1,seen:0,miss:0},fo.prac[key]);
 if(!PR.redo){   // a redo is extra practice: the line's schedule stays as its first go set it
  if(clean){r.step=Math.min(r.step+1,5);r.due=startOfDay(t)+INT[r.step]*DAY;}else{r.step=0;r.due=t+10*60000;r.miss++;}
  r.seen++;r.t=t;fo.prac[key]=r;def(fo,'_lines',null);saveF(fo);}
 PR.res.push({key:qk,ok:clean,miss:PR.miss,redo:PR.redo});
 if(!clean&&!PR.rq.has(qk)){PR.queue.push(qk);PR.rq.add(qk);}
 PR.between=true;PR.i++;PR.arrow=null;
 const days=clean?INT[r.step]:0;
 PR.chip=PR.redo?(clean?['ok','Clean','']:['no',pl(PR.miss,'slip'),'']):clean?['ok','Clean','Next: in '+pl(days,'day')]:PR.miss===1?['slip','1 slip','Next: in 10 min']:['no','Missed: back in 10 min',''];
 PR.cap=PR.note&&S.notes?'':'';prShow();renderLeft();
 if(!PR.paused&&!IDX.ui.stopEnd)PR.timer=setTimeout(()=>{if(PR&&PR.between&&!PR.paused)prLine();},1200);
}
// the line just played, once more, straight away (a later retry of it is folded into this one)
function prRedo(){if(!PR||!PR.between||!PR.res.length)return;clearTimeout(PR.timer);const key=PR.res[PR.res.length-1].key,j=PR.queue.lastIndexOf(key);
 if(j>=PR.i&&PR.rq.has(key)){PR.queue.splice(j,1);PR.rq.delete(key);}
 PR.queue.splice(PR.i,0,key);PR.redoKey=key;prLine();
}
function prEnd(){
 const res=PR.res,miss=PR.missed.slice(),scope=PR.scope,from=PR.from,one=PR.one,fs=PR.fids?PR.fids.map(id=>FO.get(id)).filter(Boolean):[fo];clearTimeout(PR.timer);PR=null;BD.input=true;
 const firsts=res.filter(r=>!r.redo),clean=firsts.filter(r=>r.ok).length;
 let next=null;const t=now();
 for(const f of fs)for(const l of linesOf(f)){const r=f.prac[l.key];if(l.mine&&r&&r.due>t&&(!next||r.due<next))next=r.due;}
 let nx='';if(next){const dd=Math.round((startOfDay(next)-startOfDay(t))/DAY),end=endOfDay(next);
  const cnt=fs.reduce((c,f)=>c+linesOf(f).filter(l=>l.mine&&f.prac[l.key]&&f.prac[l.key].due<=end).length,0);
  nx=' Next review: '+(dd<=0?'later today':dd===1?'tomorrow':'in '+dd+' days')+', '+pl(cnt,'line')+'.';}
 const re=res.length-firsts.length;
 S.sum={text:pl(firsts.length,'line')+' · '+clean+' clean · '+(firsts.length-clean)+' missed'+(re?' · '+pl(re,'redo'):'')+'.'+nx,miss,scope,from,one};
 renderAll();
}
function prStop(silent){if(!PR)return;clearTimeout(PR.timer);if(!silent&&PR.res.length){prEnd();return;}PR=null;BD.input=true;if(!silent)renderAll();}
function renderPP(){
 const box=q('.srp-pp');if(!fo)return;let h='';
 if(S.sum){h='<h3>'+(S.sum.scope==='shuffle'||S.sum.scope==='multi'?'Drill shuffle':S.sum.scope==='one'?'This line':'Practice')+' done</h3><p>'+esc(S.sum.text)+'</p>'+(S.sum.miss.length?'<p>Missed moves:</p><div class="srp-row2">'+S.sum.miss.map(k=>{const E=ent(k),n=E.f&&E.f._by.get(E.key);return n?'<button type="button" class="srp-chip" data-mk="'+esc(k)+'">'+esc(lab(n,E.f))+'</button>':'';}).join('')+'</div>':'')+
  '<div class="srp-row2"><button type="button" class="srp-b pri" data-pr="again">Practice again</button><button type="button" class="srp-b" data-pr="back">Back to folder</button></div>';}
 else if(PR){const n=PR.queue.length,i=Math.min(PR.i+(PR.between?0:1),n);
  h='<h3>'+(PR.scope==='shuffle'||PR.scope==='multi'?'Drill shuffle · Line '+i+' of '+n:PR.scope==='one'?'This line'+(n>1?' · try '+i+' of '+n:''):'Line '+i+' of '+n)+(PR.slips?' · '+pl(PR.slips,'slip'):'')+'</h3><div class="srp-pips">'+PR.queue.map((k,j)=>{const r=PR.res[j];return '<i class="'+(r?(r.ok?'ok':'no'):j===PR.i&&!PR.between?'now':'')+'"></i>';}).join('')+'</div>';
  if(PR.from)h+='<span class="srp-chipx">Practising: after '+esc(lab(PR.from))+'<button type="button" data-pr="unscope" aria-label="Practise the whole folder">'+ICON.x.replace('<svg','<svg width="12" height="12"')+'</button></span>';
  if(PR.target){const l=linesOf(fo).find(l=>l.n===PR.target);if(l)h+='<p>'+(PR.fids?'<b>'+esc(fo.name)+'</b> · ':'')+esc(l.t)+(l.op!==l.t?' · '+esc(l.op):'')+'</p>';}
  if(PR.between&&PR.chip)h+='<span class="srp-res '+PR.chip[0]+'">'+esc(PR.chip[1])+(PR.chip[2]?'<small>'+esc(PR.chip[2])+'</small>':'')+'</span>';
  h+='<div class="srp-row2">'+(PR.between?'<button type="button" class="srp-b pri" data-pr="next" title="Space">Next line</button><button type="button" class="srp-b" data-pr="redo" title="R: this line again, now">Redo</button>'+(PR.paused||IDX.ui.stopEnd?'':'<button type="button" class="srp-b" data-pr="pause">Pause</button>'):'<button type="button" class="srp-b" data-pr="hint" title="H">Hint</button><button type="button" class="srp-b" data-pr="skip">Skip line</button>')+'<button type="button" class="srp-b q" data-pr="stop" title="Esc">Stop</button></div>';
  h+='<label class="srp-sw"><input type="checkbox" data-pr="notes"'+(S.notes?' checked':'')+'> Show my notes after each move</label>'+'<label class="srp-sw"><input type="checkbox" data-pr="stopend"'+(IDX.ui.stopEnd?' checked':'')+'> Stop at the end of each line</label>'+'<label class="srp-sw"><input type="checkbox" data-pr="skipknown"'+(IDX.ui.skipKnown!==false?' checked':'')+'> Skip moves I already played this session</label>';}
 else if(S.bar){const c=prCounts(S.from),sc=S.scope==='due'&&c.due?'due':'all';S.scope=sc;
  h='<h3>Practice</h3><p>The board plays the other side. You play your moves from memory.</p>';
  if(S.from)h+='<span class="srp-chipx">Practising: after '+esc(lab(S.from))+'<button type="button" data-pr="unscope" aria-label="Practise the whole folder">'+ICON.x.replace('<svg','<svg width="12" height="12"')+'</button></span>';
  if(!c.all)h+='<p>Add at least one move of yours first.</p>';
  h+='<div class="srp-opts"><button type="button" class="srp-opt" data-pr="due" aria-pressed="'+(sc==='due')+'"'+(c.due?'':' disabled')+'>Due lines ('+c.due+')</button><button type="button" class="srp-opt" data-pr="all" aria-pressed="'+(sc==='all')+'">All lines ('+c.all+')</button></div>'+
   '<label class="srp-sw"><input type="checkbox" data-pr="notes"'+(S.notes?' checked':'')+'> Show my notes after each move</label>'+'<label class="srp-sw"><input type="checkbox" data-pr="stopend"'+(IDX.ui.stopEnd?' checked':'')+'> Stop at the end of each line</label>'+'<label class="srp-sw"><input type="checkbox" data-pr="skipknown"'+(IDX.ui.skipKnown!==false?' checked':'')+'> Skip moves I already played this session</label>'+
   '<div class="srp-row2"><button type="button" class="srp-b pri" data-pr="start"'+(c.all?'':' disabled')+'>Start</button><button type="button" class="srp-b q" data-pr="cancel">Cancel</button></div>';}
 box.innerHTML=h;
}
function prClick(a,el){
 if(a==='due'||a==='all'){S.scope=a;renderPP();}
 else if(a==='start')prStart(S.scope||'all',S.from);
 else if(a==='cancel'){S.bar=false;S.from=null;renderAll();}
 else if(a==='notes'){S.notes=el.checked;if(PR)prShow();}
 else if(a==='skipknown'){IDX.ui.skipKnown=el.checked;saveIdx();}
 else if(a==='stopend'){IDX.ui.stopEnd=el.checked;saveIdx();if(PR&&PR.between){clearTimeout(PR.timer);if(!el.checked&&!PR.paused)PR.timer=setTimeout(()=>{if(PR&&PR.between&&!PR.paused)prLine();},1200);renderPP();}}
 else if(a==='redo')prRedo();
 else if(a==='hint')prHint();
 else if(a==='skip'){if(PR){clearTimeout(PR.timer);PR.i++;prLine();}}
 else if(a==='stop')prStop();
 else if(a==='pause'){if(PR){PR.paused=true;clearTimeout(PR.timer);renderPP();}}
 else if(a==='next'){if(PR)prLine();}
 else if(a==='again'){const s=S.sum;S.sum=null;prStart(s.scope,s.from,s.one);}
 else if(a==='back'){S.sum=null;renderAll();}
 else if(a==='unscope'){S.from=null;if(PR){const sc=PR.scope;clearTimeout(PR.timer);PR=null;prStart(sc,null);}else renderPP();}
}
// ---------- popovers, toasts
let POP=null;
function host(){return D&&D.open?D:document.body;}
function themed(e){e.classList.add('srp-x');e.classList.toggle('light',!!(H.theme&&H.theme()==='light'));}
function popClose(){if(POP){if(syncMissed)setTimeout(syncIn,0);POP.el.remove();document.removeEventListener('pointerdown',POP.out,true);const f=POP.focus;POP=null;if(f&&f.focus&&document.contains(f))f.focus({preventScroll:true});}}
function pop(anchor,items,o){
 useCss();
 popClose();o=o||{};const el=document.createElement('div');el.className='srp-pop';if(!(D&&D.open))themed(el);el.setAttribute('role','menu');
 const render=()=>{el.innerHTML=(o.head?'<div class="srp-ph">'+o.head+'</div>':'')+(o.pre||'')+items.map((it,i)=>it.sep?'<div class="srp-psep"></div>':it.html?it.html:
  '<button type="button" class="srp-pi'+(it.dng?' dng':'')+'" role="menuitem" data-i="'+i+'"'+(it.dis?' disabled':'')+(it.title?' title="'+esc(it.title)+'"':'')+'>'+(it.icon||'')+'<span>'+esc(it.t)+'</span>'+(it.small?'<small>'+esc(it.small)+'</small>':'')+'</button>').join('')+(o.foot||'');};
 render();host().appendChild(el);
 const sheet=isPhone();el.classList.toggle('sheet',sheet);
 if(!sheet){const w=el.offsetWidth,h=el.offsetHeight;let r;
  if(anchor&&anchor.getBoundingClientRect)r=anchor.getBoundingClientRect();else r={left:anchor.x,right:anchor.x,top:anchor.y,bottom:anchor.y};
  let x=Math.min(Math.max(8,r.left),innerWidth-w-8),y=r.bottom+6;if(y+h>innerHeight-8)y=Math.max(8,r.top-h-6);el.style.left=x+'px';el.style.top=y+'px';}
 el.addEventListener('keydown',e=>{if(e.key==='Escape'){e.preventDefault();e.stopPropagation();popClose();}});
 el.addEventListener('click',e=>{const b=e.target.closest('[data-i]');if(!b||b.disabled)return;const it=items[+b.dataset.i];if(!it.keep)popClose();it.f&&it.f(b);});
 const out=e=>{if(!el.contains(e.target)&&!(anchor&&anchor.contains&&anchor.contains(e.target)))popClose();};
 setTimeout(()=>document.addEventListener('pointerdown',out,true),0);
 POP={el,out,focus:document.activeElement};const f=el.querySelector('input,button:not(:disabled)');if(f)f.focus({preventScroll:true});
 if(o.after)o.after(el);return el;
}
let TO=null,toT=0;
function toast(t,acts,ms){
 if(!TO){TO=document.createElement('div');TO.className='srp-toast';TO.setAttribute('role','status');TO.setAttribute('aria-live','polite');}
 const h=host();if(TO.parentNode!==h)h.appendChild(TO);if(h===document.body)themed(TO);else TO.classList.remove('srp-x');
 TO.innerHTML='<span>'+esc(t)+'</span>'+(acts||[]).map((a,i)=>'<button type="button" data-t="'+i+'">'+esc(a.t)+'</button>').join('');
 TO.onclick=e=>{const b=e.target.closest('[data-t]');if(!b)return;const a=acts[+b.dataset.t];TO.classList.remove('on');a.f();};
 TO.classList.add('on');clearTimeout(toT);toT=setTimeout(()=>TO.classList.remove('on'),ms||6000);
}
// ---------- menus
// Drill shuffle over several chapters: tick the chapters, then Practise; their lines are mixed into one drill
function multiItem(st){const fs=stFolders(st).filter(f=>linesOf(f).some(l=>l.mine));
 return {t:'Drill shuffle chapters…',small:fs.length>1?pl(fs.length,'chapter'):'',dis:!fs.length,keep:1,title:'Pick chapters; every line of yours in them, mixed',f:()=>multiPick(st)};}
function multiPick(st){const box=POP.el,fs=stFolders(st),n=f=>linesOf(f).filter(l=>l.mine).length;
 box.innerHTML='<div class="srp-ph">Drill shuffle: pick chapters</div><div class="srp-mp">'+fs.map(f=>'<label class="srp-sw"'+(n(f)?'':' title="No moves of yours in it yet"')+'><input type="checkbox" value="'+f.id+'"'+(n(f)?' checked':' disabled')+'><span>'+esc(f.name)+'</span><small>'+pl(n(f),'line')+'</small></label>').join('')+
  '</div><div class="srp-row2 srp-mpb"><button type="button" class="srp-b pri" data-mp="go">Practise</button><button type="button" class="srp-b q" data-mp="all">All</button><button type="button" class="srp-b q" data-mp="none">None</button></div>';
 const ch=()=>[...box.querySelectorAll('.srp-mp input:checked')].map(x=>x.value),upd=()=>{const k=ch(),t=k.reduce((c,id)=>c+n(FO.get(id)),0),g=box.querySelector('[data-mp=go]');g.disabled=!t;g.textContent=t?'Practise '+pl(t,'line'):'Practise';};
 box.addEventListener('change',upd);upd();(box.querySelector('.srp-mp input:not(:disabled)')||box).focus();
 box.addEventListener('click',e=>{const b=e.target.closest('[data-mp]');if(!b)return;e.stopPropagation();const a=b.dataset.mp;
  if(a==='all'||a==='none'){for(const x of box.querySelectorAll('.srp-mp input:not(:disabled)'))x.checked=a==='all';upd();return;}
  const ids=ch();if(!ids.length)return;popClose();if(PR)prStop(true);S.view='study';IDX.study=st.id;setFolder(FO.get(ids[0]));S.from=null;renderAll();prStart('multi',null,ids);});}
function folderMenu(f,anchor){
 const fs=stOf(f.id),a=fs?fs.fids:[f.id],i=a.indexOf(f.id);
 pop(anchor,[{t:'Rename',f:()=>{if(f!==fo){setFolder(f);renderAll();}startRename();}},{t:'Switch side',small:f.side==='w'?'to Black':'to White',f:()=>{if(f!==fo){setFolder(f);}setSide(f.side==='w'?'b':'w');}},
  {t:'Drill shuffle',small:pl(linesOf(f).filter(l=>l.mine).length,'line'),dis:!linesOf(f).some(l=>l.mine),title:'Every line of yours once, in random order',f:()=>{if(f!==fo)setFolder(f);if(PR)prStop(true);S.from=null;prStart('shuffle');}},...(stOf(f.id)&&stFolders(stOf(f.id)).length>1?[multiItem(stOf(f.id))]:[]),{sep:1},
  {t:'Duplicate',f:()=>dupFolder(f)},{t:'Export PGN',f:()=>download(slug(f.name)+'.pgn',pgnOf(f),'application/x-chess-pgn')},
  {t:'Move up',dis:i<=0,f:()=>moveFolder(f,-1)},{t:'Move down',dis:i>=a.length-1,f:()=>moveFolder(f,1)},{t:'Move to study…',f:()=>studyMenu(f,anchor)},{sep:1},{t:'Delete',dng:1,f:()=>delFolder(f)}]);
}
function nodeMenu(n,at){
 if(!n||!n._p||PR)return;let main=true;for(let x=n;x._p;x=x._p)if(x._p.k[0]!==x)main=false;
 const sib=n._p.k,i=sib.indexOf(n);
 const syms='<div class="srp-psyms srp-syms">'+SYM.map(g=>'<button type="button" data-ng="'+g+'" aria-pressed="'+(n.g===g)+'">'+g+'</button>').join('')+'</div>';
 const el=pop(at,[{t:'Make main line',dis:main,f:()=>promote(n)},{t:'Move up',dis:i<=0,f:()=>moveSib(n,-1)},{t:'Move down',dis:i>=sib.length-1,f:()=>moveSib(n,1)},
  {t:'Name this line',keep:1,f:()=>{const box=POP.el;box.innerHTML='<div class="srp-ph">Name for the line through '+esc(lab(n))+'</div><div class="srp-pin"><input class="srp-in" maxlength="80" placeholder="e.g. English Attack"></div>';
    const target=kids(n).length?firstLeaf(n):n,inp=box.querySelector('input');inp.value=target.nm||'';inp.focus();
    inp.addEventListener('keydown',e=>{if(e.key==='Enter'){e.preventDefault();popClose();nameLine(target,inp.value);}});}},
  {html:syms},{t:'Copy moves',f:()=>copy(numbered(pathOf(n))).then(ok=>status(ok?'Moves copied.':'Copy is blocked here.',!ok,2500))},
  {t:'Practice from here',dis:!leaves(n).some(l=>hasMine(l,fo)),f:()=>{go(n);prStart(prCounts(n).due?'due':'all',n);}},{sep:1},{t:'Delete from here',dng:1,f:()=>delFrom(n)}],{head:esc(numbered(pathOf(n).slice(-6)))});
 el.addEventListener('click',e=>{const b=e.target.closest('[data-ng]');if(!b)return;popClose();const was=cn;cn=n;setSym(b.dataset.ng);cn=was;renderCursor();});
}
function ioMenu(anchor){
 const items=[{t:'Export folder (.pgn)',dis:!fo,f:()=>download(slug(fo.name)+'.pgn',pgnOf(fo),'application/x-chess-pgn')},
  {t:'Copy PGN',dis:!fo,f:()=>copy(pgnOf(fo)).then(ok=>status(ok?'PGN copied.':'Copy is blocked here.',!ok,2500))},
  {t:'Export all (.json backup)',dis:!IDX.order.length,f:()=>download('opening-folders-'+isoDay()+'.json',exportAll(),'application/json')},{sep:1},
  {t:'Open file…',f:()=>pickFile(false)},{t:'Open file as a new folder…',f:()=>pickFile(true)},{t:'Paste PGN',dis:!fo,f:()=>{if(isPhone()){IDX.ui.tab='moves';D.dataset.tab='moves';}q('.srp-type').focus();status('Paste a PGN or moves into the box, then press Enter.',false,4000);}}];
 if(IDX.trash.length){items.push({sep:1});for(const t of IDX.trash)items.push({t:'Restore ‘'+t.name+'’',small:'deleted',f:()=>{const g=restoreFolder(t.id);if(g){setFolder(g);renderAll();}}});}
 pop(anchor,items,{foot:'<div class="srp-psep"></div><div class="srp-pnoteS">Folders are kept in this browser, on this site. Use Export and Import to move them.</div>'});
}
function moreMenu(anchor){
 if(!fo){ioMenu(anchor);return;}
 pop(anchor,[{t:fo.side==='w'?'You play White':'You play Black',small:'switch',f:()=>setSide(fo.side==='w'?'b':'w')},{t:'Import · Export…',f:()=>setTimeout(()=>ioMenu(anchor),0)},
  {t:H.openLabel||'Open on board',dis:!H.openLine,f:openOnBoard},{t:'Rename',f:startRename},{t:'Duplicate',f:()=>dupFolder(fo)},{sep:1},{t:'Delete folder',dng:1,f:()=>delFolder(fo)}]);
}
function startRename(){
 if(!fo)return;S.renaming=true;const b=q('.srp-fname'),inp=document.createElement('input');inp.className='srp-fin';inp.maxLength=60;inp.value=fo.name;inp.setAttribute('aria-label','Folder name');
 b.hidden=true;b.after(inp);inp.focus();inp.select();let done=false;
 const fin=ok=>{if(done)return;done=true;S.renaming=false;const v=inp.value;inp.remove();b.hidden=false;if(ok)renameF(fo,v);else renderTop();b.focus({preventScroll:true});};
 inp.addEventListener('keydown',e=>{if(e.key==='Enter'){e.preventDefault();fin(true);}else if(e.key==='Escape'){e.preventDefault();e.stopPropagation();fin(false);}});
 inp.addEventListener('blur',()=>fin(true));S.finRename=fin;
}
// ---------- files
const slug=s=>String(s).toLowerCase().normalize('NFKD').replace(/[^\w]+/g,'-').replace(/^-+|-+$/g,'').slice(0,60)||'folder';
function isoDay(){const d=new Date(now());return d.getFullYear()+'-'+String(d.getMonth()+1).padStart(2,'0')+'-'+String(d.getDate()).padStart(2,'0');}
function download(name,text,type){const a=document.createElement('a');a.href=URL.createObjectURL(new Blob([text],{type:type||'text/plain'}));a.download=name;host().appendChild(a);a.click();
 setTimeout(()=>{URL.revokeObjectURL(a.href);a.remove();},2000);}
function copy(t){if(navigator.clipboard&&navigator.clipboard.writeText)return navigator.clipboard.writeText(t).then(()=>true,()=>copyOld(t));return Promise.resolve(copyOld(t));}
function copyOld(t){try{const ta=document.createElement('textarea');ta.value=t;ta.style.position='fixed';ta.style.opacity='0';host().appendChild(ta);ta.select();const ok=document.execCommand('copy');ta.remove();return ok;}catch(e){return false;}}
function pickFile(asNew){const inp=document.createElement('input');inp.type='file';inp.accept='.pgn,.txt,.json';inp.multiple=true;inp.hidden=true;host().appendChild(inp);
 inp.onchange=()=>{readFiles([...inp.files],asNew);inp.remove();};inp.click();}
async function readFiles(files,asNew){for(const f of files){if(f.size>20e6){status('That file is too big to read here.',true,4000);continue;}
 const t=await f.text();importText(t,{name:f.name.replace(/\.[^.]+$/,''),newFolder:asNew||!fo});}}
// ---------- import
function sideGuess(tags,root,start){
 const o=(tags.Orientation||'').toLowerCase();if(o==='black')return 'b';if(o==='white')return 'w';
 let w=0,b=0;const ctx={start};const st=[root];while(st.length){const n=st.pop();const k=kids(n);if(k.length===1){if(plyNo((n._ply||0)+1,ctx).w)w++;else b++;}for(const c of k)st.push(c);}
 return b>w?'b':'w';
}
function suggestName(uci){
 const N=names();let best=null;for(let i=uci.length;i>0&&!best;i--){const v=N.get(uci.slice(0,i).join('.'));if(v)best=v[1];}
 if(!best)return 'New folder';
 const strip=s=>{const t=s.replace(/\b(Defen[cs]e|Opening|Game|Variation|Line|System)\b/g,'').replace(/\s+/g,' ').trim();return t||s.trim();};
 const fam=strip(family(best)),rest=best.includes(':')?strip(best.slice(best.indexOf(':')+1).split(',')[0]):'';return (fam+(rest?' '+rest:'')).slice(0,60);
}
function importText(text,opt){
 ensure();opt=opt||{};text=String(text||'');
 if(/^\s*\{/.test(text)){let o=null;try{o=JSON.parse(text);}catch(e){}if(o&&o.format==='opening-folders')return restoreBackup(o);}
 const r=parseGames(text,{});
 if(!r.games.length){const m=r.bad.length?r.bad[0].reason:'No moves found in that text.';if(D&&D.open)status(m,true,5000);else toast(m);return{added:0,lines:0,same:0,skipped:r.skipped,bad:r.bad,folders:[]};}
 const multi=r.games.length>1,made=new Map(),snaps=new Map(),touched=[];let added=0,lines=0,same=0,other=0;let firstEnd=null,firstF=null;
 for(const g of r.games){
  if(multi){const ch=g.tags.ChapterName||(g.tags.Event&&g.tags.Event.includes(': ')?g.tags.Event.slice(g.tags.Event.indexOf(': ')+2):'');if(ch){const lf=firstLeaf(g.root);if(lf!==g.root&&!lf.nm)lf.nm=ch.slice(0,80);}}
  let f=null;const st=g.start||null;
  if(!opt.newFolder&&fo&&(fo.start||null)===st)f=fo;
  else{const k=st||'';f=made.get(k);
   if(!f){const ev=g.tags.Event&&g.tags.Event!=='?'?(multi&&g.tags.Event.includes(': ')?g.tags.Event.split(': ')[0]:g.tags.Event):'';
    const mainU=[];for(let x=g.root;x.k&&x.k.length;){x=x.k[0];mainU.push(x.m);}
    f=makeFolder(g.tags.StudyName||ev||opt.name||(st?'':suggestName(mainU))||'Imported',sideGuess(g.tags,g.root,st),st);made.set(k,f);if(!opt.newFolder&&fo&&f!==fo)other++;}}
  if(![...made.values()].includes(f)&&!snaps.has(f.id)){snaps.set(f.id,snap(f));pushU(f);}
  const s=mergeTree(f,f.root,g.root);added+=s.added;lines+=s.lines;same+=s.same;saveF(f);if(!touched.includes(f))touched.push(f);
  if(!firstF){firstF=f;let n=f.root;for(let x=g.root;x.k&&x.k.length;){x=x.k[0];n=kids(n).find(y=>y.m===x.m)||n;}firstEnd=n._key;}
 }
 if(firstF&&(firstF!==fo||!D||!D.open)){setFolder(firstF,firstEnd);}else if(firstF===fo){cn=fo._by.get(firstEnd)||cn;}
 if(D&&D.open){S.lay=-1;renderAll();}
 const madeIds=[...made.values()].map(f=>f.id);
 let msg=(lines?'Added '+pl(lines,'line')+' · ':'')+(added?pl(added,'new move'):'Nothing new')+(same?' · '+same+' already here':'');
 if(madeIds.length&&fo&&!opt.newFolder&&other)msg+=' · '+pl(other,'game')+' with its own start went into a new folder';
 else if(madeIds.length)msg='New folder ‘'+[...made.values()][0].name+'’ · '+msg;
 const acts=[{t:'Undo',f:()=>{for(const [id,s] of snaps){const f=FO.get(id);if(f){applySnap(f,s);const u=U(f);u.u.pop();}}for(const id of madeIds){const f=FO.get(id);if(f)dropFolder(f);}
  if(fo&&!FO.has(fo.id))setFolder(FO.get(IDX.cur)||FO.get(IDX.order[0])||null);else if(fo)cn=fo._by.get(cn&&cn._key)||fo.root;if(D&&D.open){S.lay=-1;renderAll();}status('Import undone.',false,2500);}}];
 if(r.skipped.length){msg+=' · '+r.skipped.length+' skipped';acts.unshift({t:'Show',f:()=>status('Skipped: '+r.skipped.map(s=>'game '+s.game+' after '+s.after+': '+s.token).join('; '),true,15000)});}
 toast(msg+'.',acts,6000);
 return{added,lines,same,skipped:r.skipped,bad:r.bad,folders:madeIds};
}
function restoreBackup(o){
 if(+o.v>1){const m='Made by a newer version. Reload the page and try again.';if(D&&D.open)status(m,true,6000);else toast(m);return{added:0,lines:0,skipped:[],folders:[],newer:true};}
 const add=[],ids=new Map();let have=0,lines=0;
 for(const x of (Array.isArray(o.folders)?o.folders:[])){if(!x||!x.root)continue;
  const ex=x.id&&FO.get(x.id);
  const sig=f=>JSON.stringify([f.name,f.side,f.start||null,canon(f.root),f.prac||{}]);
  if(ex){let inc;try{inc=fixF(JSON.parse(JSON.stringify(x)),x.id);}catch(e){continue;}if(sig(ex)===sig(inc)){have++;continue;}}
  let f;try{f=fixF(JSON.parse(JSON.stringify(x)),ex||!x.id?newId():String(x.id));}catch(e){continue;}
  if(ex)f.name=(f.name+' (restored)').slice(0,70);
  const t=IDX.trash.findIndex(e=>e.id===f.id);if(t>=0)IDX.trash.splice(t,1);
  FO.set(f.id,f);IDX.order.push(f.id);saveF(f);add.push(f.id);if(x.id)ids.set(String(x.id),f.id);lines+=linesOf(f).length;}
 // the backup's studies: restored folders go back into theirs (a study here with the same id, or a new one); the rest get one each
 for(const x of (Array.isArray(o.studies)?o.studies:[])){if(!x||!Array.isArray(x.fids))continue;const fids=x.fids.map(id=>ids.get(String(id))).filter(Boolean);if(!fids.length)continue;
  const st=stById(x.id)||makeStudy(String(x.name||'Study'));if((x.side==='w'||x.side==='b')&&!st.side)st.side=x.side;for(const id of fids)putIn(st,id);}
 fixStudies();saveIdx();if(add.length)setFolder(FO.get(add[0]));if(D&&D.open){S.lay=-1;renderAll();}
 toast((add.length?'Added '+pl(add.length,'folder')+'.':'Nothing new.')+(have?' '+(have===1?'1 was':have+' were')+' already here.':''),add.length?[{t:'Undo',f:()=>{for(const id of add){const f=FO.get(id);if(f)dropFolder(f);}setFolder(FO.get(IDX.cur)||FO.get(IDX.order[0])||null);if(D&&D.open)renderAll();}}]:[],6000);
 return{added:add.length,lines,skipped:[],folders:add,already:have};
}
function exportAll(){ensure();flush();return JSON.stringify({format:'opening-folders',v:1,exported:new Date(now()).toISOString(),folders:IDX.order.map(id=>FO.get(id)),studies:IDX.studies});}
// ---------- "Add to folder" (a line from the host)
function chooser(anchor,line){
 ensure();const N=line.uci.length;
 const pv=(()=>{try{const p=Chess.Pos.fromFEN(line.start||Chess.START),out=[];for(const u of line.uci){const m=Chess.findMove(p,u);if(!m)break;const n={s:Chess.san(p,m)};def(n,'_ply',out.length+1);out.push(n);p.make(m);}
  const sl=out.slice(-6);return (out.length>6?'… ':'')+numbered(sl,{start:line.start});}catch(e){return '';}})();
 const ids=IDX.order.slice().sort((a,b)=>(b===IDX.ui.last)-(a===IDX.ui.last));
 const nm=suggestName(line.start?[]:line.uci),side=plyNo(N,{start:line.start}).w?'w':'b';
 const items=ids.map(id=>{const f=FO.get(id),diff=(f.start||null)!==(line.start||null);return{t:f.name,icon:'<span class="srp-dot '+f.side+'"></span>',small:diff?'different start position':(stOf(id)&&stOf(id).name!==f.name?stOf(id).name:''),dis:diff,id,f:()=>addTo(f,line)};});
 items.push({t:'+ New folder “'+nm+'”',f:()=>{const f=makeFolder(nm,side,line.start,'new');addTo(f,line,true);}});
 const el=pop(anchor,items,{head:esc(pv||'Start position'),pre:ids.length>8?'<div class="srp-pin"><input class="srp-in" placeholder="Find a folder" aria-label="Find a folder"></div>':''});
 const fi=el.querySelector('.srp-pin input');if(fi)fi.addEventListener('input',()=>{const v=fi.value.toLowerCase();el.querySelectorAll('[data-i]').forEach(b=>{const it=items[+b.dataset.i];if(it.id)b.hidden=!!v&&!it.t.toLowerCase().includes(v);});});
}
function addTo(f,line,fresh){
 const g=parseGames(line.uci.join(' '),{fen:f.start}).games[0];if(!g)return;const s0=snap(f);if(!fresh)pushU(f);
 const st=mergeTree(f,f.root,g.root);saveF(f);IDX.ui.last=f.id;saveIdx();
 let n=f.root;for(const u of line.uci){const c=kids(n).find(x=>x.m===u);if(!c)break;n=c;}const key=n._key;
 if(D&&D.open){if(f===fo){cn=n;}else setFolder(f,key);S.lay=-1;renderAll();}
 const acts=[{t:'Open',f:()=>{if(D&&D.open){setFolder(FO.get(f.id),key);renderAll();}else open({folder:f.id,path:key});}}];
 if(st.added)acts.push({t:'Undo',f:()=>{if(fresh){dropFolder(f);if(fo===f)setFolder(FO.get(IDX.cur)||null);}else{applySnap(f,s0);U(f).u.pop();if(fo===f)cn=f._by.get(cn&&cn._key)||f.root;}if(D&&D.open){S.lay=-1;renderAll();}}});
 toast(st.added?'Added to '+f.name+': '+pl(st.added,'new move')+'.':'Already in '+f.name+'.',acts,6000);
}
// ---------- keys (only while the window is open; fields keep their own keys except Esc)
function onKey(e){
 e.stopPropagation();   // nothing typed here reaches the site underneath
 const k=e.key,t=e.target,field=t.closest&&t.closest('input,textarea,select,[contenteditable=true]');
 if(k==='Escape'){if(t.classList&&t.classList.contains('srp-fin'))return;e.preventDefault();S.escAt=performance.now();escRoute();return;}
 if(field||S.view==='home')return;
 const mod=e.ctrlKey||e.metaKey;
 if(mod){const l=k.toLowerCase();
  if(l==='z'&&!PR){e.preventDefault();undo(e.shiftKey);return;}if(l==='y'&&!PR){e.preventDefault();undo(true);return;}return;}
 if(e.altKey||!fo)return;
 let done=true;
 if(PR){if(k==='h'||k==='H')prHint();else if(k===' '){if(PR.between)prLine();}else if(k==='r'||k==='R'){if(PR.between)prRedo();}else if(k==='ArrowLeft')prNav('prev');else if(k==='ArrowRight')prNav('next');else if(k==='Home')prNav('first');else if(k==='End')prNav('last');else if(k==='b'||k==='B')bmToggle();else done=false;if(done)e.preventDefault();return;}
 if(k==='ArrowLeft'){if(cn._p)go(cn._p);}
 else if(k==='ArrowRight'){if(kids(cn).length)go(cn.k[0],[[nSq(cn.k[0].m.slice(0,2)),nSq(cn.k[0].m.slice(2,4))]]);}
 else if(k==='ArrowUp'||k==='ArrowDown'){if(cn._p){const a=cn._p.k,i=a.indexOf(cn)+(k==='ArrowUp'?-1:1);if(a[i])go(a[i]);}}
 else if(k==='Home')go(fo.root);
 else if(k==='End'){let n=cn;while(n.k&&n.k.length)n=n.k[0];go(n);}
 else if(k==='Delete'||k==='Backspace'){if(cn._p)delFrom(cn);}
 else if(k==='f'||k==='F'){S.flip=!S.flip;showCur();}
 else if(k==='b'||k==='B')bmToggle();
 else if(k==='a'||k==='A')setArrows(!IDX.ui.arrows);
 else if(k==='n'||k==='N'){e.preventDefault();if(isPhone()){IDX.ui.tab='moves';D.dataset.tab='moves';}q('.srp-ta').focus();}
 else if(k==='/'){e.preventDefault();if(isPhone()){IDX.ui.tab='moves';D.dataset.tab='moves';}q('.srp-type').focus();}
 else if(k==='p'||k==='P')prBar();
 else done=false;
 if(done)e.preventDefault();
}
function escRoute(){
 if(BD.promo){promoClose();return;}
 if(POP){popClose();return;}
 if(S.view==='home'&&S.newSt){S.newSt=false;renderHome();return;}
 if(S.newRow){S.newRow=false;renderLeft();return;}
 if(PR){prStop();return;}
 if(S.bar||S.sum){S.bar=false;S.sum=null;S.from=null;renderAll();return;}
 const L=q('.srp-left');if(isTab()&&L.classList.contains('drawer')){L.classList.remove('drawer');return;}
 close();
}
// ---------- the Database box: how often each move is played here, and how it scores. Masters: the site's own copy of the
// Lichess masters database (over-the-board games, players rated 2200+; H.masters). Lichess: what Lichess players play,
// live, for a signed-in visitor (lichess.js). Only moves and numbers; a click plays the move into the folder.
const DBR=[['','All ratings'],['1600','1600+'],['1800','1800+'],['2000','2000+'],['2200','2200+'],['2500','2500+']];
const BUCKETS=[0,1000,1200,1400,1600,1800,2000,2200,2500];   // Lichess's rating groups (its explorer's "ratings")
const DB={seq:0,key:'',data:null};
const LI=()=>typeof SITE_LICHESS!=='undefined'?SITE_LICHESS:null;
const nfmt=n=>(n>=1e9?(n/1e9).toFixed(n<1e10?1:0)+'B':n>=1e6?(n/1e6).toFixed(n<1e7?1:0)+'M':n>=1e3?(n/1e3).toFixed(n<1e4?1:0)+'k':String(n)).replace(/\.0(?=[kMB])/,'');
const wdbTot=x=>(x.white||0)+(x.draws||0)+(x.black||0);
function wdbBar(x){const t=wdbTot(x)||1,seg=(c,v)=>{const p=v*100/t;return p>0?'<i class="'+c+'" style="width:'+p.toFixed(2)+'%">'+(p>=13?Math.round(p)+'%':'')+'</i>':'';};
 return '<span class="srp-wdb" title="White wins '+Math.round((x.white||0)*100/t)+'% · draws '+Math.round((x.draws||0)*100/t)+'% · Black wins '+Math.round((x.black||0)*100/t)+'%">'+seg('w',x.white||0)+seg('d',x.draws||0)+seg('b',x.black||0)+'</span>';}
function renderDb(){
 const box=D&&q('.srp-db');if(!box)return;const li=LI();
 if(!fo||!cn||(!H.masters&&!li)){box.hidden=true;return;}
 box.hidden=false;
 let tab=IDX.ui.db||'m';if(tab==='m'&&!H.masters)tab='l';if(tab==='l'&&!li)tab='m';
 q('.srp-dbs').innerHTML=(H.masters?'<button type="button" data-dbt="m" aria-pressed="'+(tab==='m')+'">Masters</button>':'')+(li?'<button type="button" data-dbt="l" aria-pressed="'+(tab==='l')+'">Lichess</button>':'');
 const r=IDX.ui.dbr==null?'1600':IDX.ui.dbr,sel=q('.srp-dbsel'),on=tab==='l'&&li.signedIn();sel.hidden=!on;sel.value=r;
 q('.srp-dbf').innerHTML=tab==='m'?'<span>Masters: over-the-board games, players 2200+</span>':on?'<span>Lichess players · blitz, rapid and classical</span><button type="button" data-dba="out">Sign out</button>':'';
 const pos=posOf(cn),fen=pos.toFEN(),key=tab+'|'+(tab==='l'?r:'')+'|'+fen;
 if(DB.key===key&&DB.data){dbPaint(pos,tab,DB.data);return;}
 DB.key=key;DB.data=null;const seq=++DB.seq,t=q('.srp-dbt'),msg=h=>{box.classList.remove('busy');t.innerHTML='<div class="srp-dbm">'+h+'</div>';};
 if(tab==='l'&&!li.signedIn()){
  if(li.signing()){msg('Signing in with Lichess…');li.ready().then(()=>{if(seq===DB.seq){DB.key='';renderDb();}});return;}
  msg(li.can()?'Lichess shows its players\' moves to signed-in members. You say yes on lichess.org and come straight back here; nothing is posted.<br><button type="button" class="srp-b" data-dba="in">Sign in with Lichess</button>'
   :'Lichess shows its players\' moves to signed-in members. Open this site in a browser tab online to sign in.');return;}
 if(t.querySelector('.srp-dbr'))box.classList.add('busy');else msg('Loading…');
 const p=tab==='m'?Promise.resolve(H.masters(fen)):li.explorer(fen,{ratings:r?BUCKETS.filter(b=>b>=+r):null});
 p.then(j=>{if(seq!==DB.seq)return;
   if(j&&j.error){DB.key='';const again=' <button type="button" class="srp-b" data-dba="retry">Try again</button>';
    if(j.error==='signin'){renderDb();return;}
    msg(j.error==='busy'?'Lichess asked for a short pause. Try again in a minute.'+again:j.error==='offline'?'Could not reach Lichess. Are you online?'+again:'Lichess did not answer this time.'+again);return;}
   DB.data=j||{white:0,draws:0,black:0,moves:[]};dbPaint(pos,tab,DB.data);},
  ()=>{if(seq===DB.seq){DB.key='';msg('The games could not be read.');}});
}
function dbPaint(pos,tab,j){
 const box=q('.srp-db'),t=q('.srp-dbt');box.classList.remove('busy');
 const mine=new Set(kids(cn).map(c=>c.m)),tot=wdbTot(j);
 const rows=(j.moves||[]).map(m=>{let u=m.uci;if(/^O-O/.test(m.san||'')&&/^e[18][ah][18]$/.test(u))u=u.slice(0,2)+(u[2]==='h'?'g':'c')+u[3];return {u,san:m.san,n:wdbTot(m),m};})
  .filter(x=>x.n>0&&Chess.findMove(pos,x.u)).sort((a,b)=>b.n-a.n);
 if(!rows.length){t.innerHTML='<div class="srp-dbm">'+(tab==='m'?'No master games reach this position.':'No Lichess games reach this position'+(IDX.ui.dbr===''?'.':' at these ratings.'))+'</div>';return;}
 const all=Math.max(j.total||0,tot,rows.reduce((a,x)=>a+x.n,0));   // total: every game here, when the source lists only the main moves
 t.innerHTML=rows.map(x=>'<button type="button" class="srp-dbr'+(mine.has(x.u)?' in':'')+'" data-dbm="'+x.u+'" title="'+(mine.has(x.u)?'In this folder · ':'Add to this folder · ')+x.n.toLocaleString()+' games"><b>'+esc(x.san)+'</b><span>'+(x.n*100/all<1?'<1':Math.round(x.n*100/all))+'%</span><span>'+nfmt(x.n)+'</span>'+wdbBar(x.m)+'</button>').join('')+
  '<div class="srp-dbr tot"><b>Σ</b><span>100%</span><span>'+nfmt(all)+'</span>'+wdbBar(j)+'</div>';
}
// ---------- the window
function useCss(){if(!document.getElementById('srp-css')){const s=document.createElement('style');s.id='srp-css';s.textContent=CSS;document.head.appendChild(s);}}
function build(){
 useCss();
 D=document.createElement('dialog');D.className='srp';D.setAttribute('aria-label','My studies');
 D.innerHTML='<div class="srp-top"><button type="button" class="srp-back" data-a="home" title="All your studies">'+ICON.back+'<span>My studies</span></button><span class="srp-crumb"></span><span class="srp-sl">/</span><button type="button" class="srp-fname" data-a="rename"></button>'+
  '<span class="srp-seg srp-side" role="group" aria-label="Your side"><button type="button" data-side="w">White</button><button type="button" data-side="b">Black</button></span><span class="srp-sp"></span>'+
  '<button type="button" class="srp-b q dsk" data-a="io">Import</button><button type="button" class="srp-b q dsk" data-a="io">Export</button>'+
  '<button type="button" class="srp-b pri" data-a="prac">Practice</button><button type="button" class="srp-b dsk" data-a="open">Open on board</button>'+
  '<button type="button" class="srp-b ic srp-more" data-a="more" aria-label="More">'+ICON.dots+'</button><button type="button" class="srp-b ic q srp-x" data-a="close" aria-label="Close" title="Close (Esc)">'+ICON.x+'</button></div>'+
  '<div class="srp-mem" hidden><span>This browser is not saving your folders. Export a backup so nothing is lost.</span><button type="button" class="srp-b" data-a="backup">Export backup</button></div>'+
  '<section class="srp-home" aria-label="My studies"></section><div class="srp-body"><aside class="srp-left" aria-label="Folders"></aside>'+
  '<section class="srp-mid"><div class="srp-op"></div><div class="srp-bd" data-fen=""><div class="srp-sqs"></div><div class="srp-pcs"></div><svg class="srp-svg" viewBox="0 0 8 8" aria-hidden="true"></svg></div>'+
  '<div class="srp-pcap" role="status" aria-live="polite" hidden></div><div class="srp-nav" role="toolbar" aria-label="Moves"></div><div class="srp-tr"></div><div class="srp-pnote"></div><div class="srp-emptyc" hidden></div></section>'+
  '<div class="srp-tabs" role="tablist"><button type="button" role="tab" data-tab="moves">Moves</button><button type="button" role="tab" data-tab="lines">Lines</button><button type="button" role="tab" data-tab="tree">Tree</button><button type="button" role="tab" data-tab="folders">Folders</button></div>'+
  '<section class="srp-right" aria-label="Moves and notes"><div class="srp-ed" style="display:flex;flex-direction:column;flex:1;min-height:0"><div class="srp-ml"></div>'+
  '<div class="srp-db" hidden><div class="srp-dbh"><b>Database</b><span class="srp-seg srp-dbs" role="group" aria-label="Which games"></span><select class="srp-dbsel" aria-label="Lichess players\' ratings" hidden>'+DBR.map(([v,t])=>'<option value="'+v+'">'+t+'</option>').join('')+'</select></div><div class="srp-dbt" aria-live="polite"></div><div class="srp-dbf"></div></div>'+
  '<div class="srp-notes"><div class="srp-nh"><span class="srp-nl"></span><span class="srp-syms">'+SYM.map(g=>'<button type="button" data-g="'+g+'" aria-pressed="false" title="'+({'!':'Good move','?':'Mistake','!!':'Brilliant move','??':'Blunder','!?':'Interesting move','?!':'Dubious move'})[g]+'">'+g+'</button>').join('')+'</span></div>'+
  '<textarea class="srp-ta" rows="1" maxlength="2000" aria-label="Note"></textarea>'+
  '<input class="srp-in srp-type" placeholder="Type or paste moves: e4 e5 Nf3, or a whole PGN" spellcheck="false" autocomplete="off" aria-label="Type or paste moves">'+
  '<div class="srp-cap" aria-live="polite"></div><div class="srp-st" role="status" aria-live="polite"></div></div></div><div class="srp-pp" hidden></div></section>'+
  '<div class="srp-lines" aria-label="Lines"></div>'+
  '<div class="srp-graph"><div class="srp-gh" title="Drag to resize"></div><canvas class="srp-cv" tabindex="0" role="group" aria-label="Move tree"></canvas><div class="srp-gempty"></div><div class="srp-gtop"><span class="srp-gn"></span><button type="button" class="srp-b" data-a="fit">Fit</button></div></div></div>';
 document.body.appendChild(D);
 // phone order: board, tabs, then the chosen pane
 const ph=document.createElement('style');ph.textContent='@media(max-width:759px){.srp-mid{order:1}.srp-tabs{order:2}.srp-left,.srp-right,.srp-lines,.srp-graph{order:3}}';document.head.appendChild(ph);
 G.cv=q('.srp-cv');G.ctx=G.cv.getContext('2d');gEvents();
 D.addEventListener('keydown',onKey);
 D.addEventListener('keyup',e=>e.stopPropagation());
 // the Database move under the mouse (or keyboard focus) shows as an arrow on the board
 const dbHov=(e,on)=>{const r=e.target.closest&&e.target.closest('[data-dbm]'),u=on&&r?r.dataset.dbm:null;if(!on&&r&&e.relatedTarget&&r.contains(e.relatedTarget))return;if(r&&BD.pos&&BD.hov!==u){BD.hov=u;bdMarks();}};
 D.addEventListener('pointerover',e=>{if(e.pointerType!=='touch')dbHov(e,true);});D.addEventListener('pointerout',e=>dbHov(e,false));
 D.addEventListener('focusin',e=>dbHov(e,true));D.addEventListener('focusout',e=>dbHov(e,false));
 // a clicked button that a repaint replaces takes focus with it to the page underneath, whose keys then run (the
 // site's own arrow keys). Keep focus in the window instead.
 D.tabIndex=-1;D.addEventListener('focusout',e=>{if(!e.relatedTarget)requestAnimationFrame(()=>{if(D.open&&!D.contains(document.activeElement))D.focus({preventScroll:true});});});
 D.addEventListener('cancel',e=>{e.preventDefault();if(performance.now()-(S.escAt||0)>80)escRoute();});
 D.addEventListener('click',onClick);
 D.addEventListener('dblclick',e=>{if(S.view==='home')return;const r=e.target.closest('.srp-f[data-f]');if(r&&!e.target.closest('[data-fm],[data-fx]')){const f=FO.get(r.dataset.f);if(f!==fo){setFolder(f);renderAll();}startRename();}});
 D.addEventListener('contextmenu',e=>{const m=e.target.closest('[data-p]');if(m&&fo){e.preventDefault();nodeMenu(fo._by.get(m.dataset.p),{x:e.clientX,y:e.clientY});}
  else if(e.target.closest('.srp-bd'))e.preventDefault();});
 let lpT=0;D.addEventListener('pointerdown',e=>{const m=e.target.closest('[data-p]');if(!m||e.pointerType!=='touch')return;const x=e.clientX,y=e.clientY;clearTimeout(lpT);
  lpT=setTimeout(()=>{if(fo)nodeMenu(fo._by.get(m.dataset.p),{x,y});},450);});
 for(const ev of ['pointerup','pointercancel','pointermove'])D.addEventListener(ev,e=>{if(ev!=='pointermove'||e.pointerType==='touch')clearTimeout(lpT);});
 const bd=q('.srp-bd');bd.addEventListener('pointerdown',bdDown);bd.addEventListener('pointermove',bdMove);bd.addEventListener('pointerup',bdUp);
 bd.addEventListener('pointercancel',()=>{BD.drag=null;BD.mk=null;clearTimeout(BD.lp);showCur2();});
 const ta=q('.srp-ta');ta.addEventListener('focus',()=>{S.noteU=false;});ta.addEventListener('input',()=>{setNote(ta.value);fitTa();});
 const ty=q('.srp-type');ty.addEventListener('input',typeCaption);ty.addEventListener('keydown',e=>{if(e.key==='Enter'){e.preventDefault();typeCommit();}});
 D.addEventListener('keydown',e=>{if(e.key==='Enter'&&e.target.classList.contains('srp-nfn')){e.preventDefault();createFolder();}
  else if(e.key==='Enter'&&e.target.classList.contains('srp-nsn')){e.preventDefault();createStudy();}
  else if((e.key==='Enter'||e.key===' ')&&e.target.matches('.srp-f[data-f],.srp-ln[data-l],.srp-sc[data-st],.srp-bmc[data-bmo]')){e.preventDefault();e.target.click();}});
 D.addEventListener('change',e=>{if(e.target.classList.contains('srp-dbsel')){IDX.ui.dbr=e.target.value;saveIdx();renderDb();return;}const p=e.target.closest('[data-pr]');if(p&&p.type==='checkbox')prClick(p.dataset.pr,p);});
 D.addEventListener('paste',e=>{e.stopPropagation();if(e.target.closest&&e.target.closest('input,textarea'))return;const t=(e.clipboardData||window.clipboardData).getData('text');if(t&&t.trim()){e.preventDefault();importText(t);}});
 D.addEventListener('dragover',e=>{e.preventDefault();e.stopPropagation();});
 D.addEventListener('drop',e=>{e.preventDefault();e.stopPropagation();const fs=[...(e.dataTransfer&&e.dataTransfer.files||[])].filter(f=>/\.(pgn|txt|json)$/i.test(f.name)||/text|json/.test(f.type));
  if(fs.length)readFiles(fs,!fo);else{const t=e.dataTransfer&&e.dataTransfer.getData('text');if(t&&t.trim())importText(t);}});
 addEventListener('resize',()=>{if(D.open){renderLeft();gPaint();}});
}
function showCur2(){if(PR)prShow();else showCur();}
function onClick(e){
 const t=e.target;let b;
 if((b=t.closest('[data-a]'))){const a=b.dataset.a;
  if(a==='close')close();else if(a==='rename'){if(isPhone()||fo)startRename();}
  else if(a==='newf'){S.newRow='focus';if(isPhone()){IDX.ui.tab='folders';D.dataset.tab='folders';}if(isTab())q('.srp-left').classList.add('drawer');renderLeft();}
  else if(a==='create')createFolder();else if(a==='prac')prBar();else if(a==='open')openOnBoard();
  else if(a==='io')ioMenu(b);else if(a==='more')moreMenu(b);else if(a==='backup')download('opening-folders-'+isoDay()+'.json',exportAll(),'application/json');
  else if(a==='drawer')q('.srp-left').classList.toggle('drawer');else if(a==='fit')gFit();
  else if(a==='bm'){S.bm=true;renderAll();}else if(a==='bmback'){S.bm=false;renderAll();}
  else if(a==='home')goHome();else if(a==='newst'){S.newSt='focus';renderHome();}else if(a==='mkst')createStudy();else if(a==='nost'){S.newSt=false;renderHome();}
  return;}
 if((b=t.closest('[data-side]'))){setSide(b.dataset.side);return;}
 if((b=t.closest('[data-ns]'))){S.newSide=b.dataset.ns;for(const x of D.querySelectorAll('[data-ns]'))x.setAttribute('aria-pressed',String(x===b));return;}
 if((b=t.closest('[data-fm]'))){e.stopPropagation();folderMenu(FO.get(b.dataset.fm),b);return;}
 if((b=t.closest('[data-lm]'))){e.stopPropagation();lineMenu(b.dataset.lm,b);return;}
 if((b=t.closest('[data-bmx]'))){e.stopPropagation();const v=b.dataset.bmx,i=IDX.bm.findIndex(x=>x.f+'|'+x.k===v);if(i>=0){const old=IDX.bm.splice(i,1)[0];saveIdx();renderAll();toast('Bookmark removed.',[{t:'Undo',f:()=>{IDX.bm.splice(i,0,old);saveIdx();renderAll();}}],4000);}return;}
 if((b=t.closest('[data-bmo]'))){bmOpen(b.dataset.bmo);return;}
 if((b=t.closest('[data-stm]'))){e.stopPropagation();stMenu(stById(b.dataset.stm),b);return;}
 if(t.closest('.srp-rin'))return;
 if((b=t.closest('[data-st]'))){openStudy(stById(b.dataset.st));return;}
 if((b=t.closest('[data-fx]'))){e.stopPropagation();const f=FO.get(b.dataset.fx);if(f){S.fx.set(f.id,!fOpen(f));renderLeft();}return;}
 if((b=t.closest('[data-f]'))){const f=FO.get(b.dataset.f);if(f)S.fx.delete(f.id);if(f&&f!==fo){setFolder(f);renderAll();}else if(f)renderLeft();q('.srp-left').classList.remove('drawer');if(b.closest('.srp-rail')&&f)q('.srp-left').classList.remove('drawer');return;}
 if((b=t.closest('[data-l]'))){if(b.dataset.lf){if(PR){status('Stop the drill first to open another chapter.',false,3000);return;}const f=FO.get(b.dataset.lf);if(f&&f._by.get(b.dataset.l)){setFolder(f,b.dataset.l);renderAll();}return;}const n=fo&&fo._by.get(b.dataset.l);if(n){go(n);renderLeft();}return;}
 if((b=t.closest('[data-restore]'))){const g=restoreFolder(b.dataset.restore);if(g){setFolder(g);renderAll();status('Restored ‘'+g.name+'’.',false,3000);}return;}
 if((b=t.closest('[data-x]'))){S.exp.add(b.dataset.x);renderMoves();return;}
 if((b=t.closest('[data-p]'))){const n=fo&&fo._by.get(b.dataset.p);if(n&&!PR)go(n);else if(n&&PR&&(n===PR.node||isAnc(n,PR.node))){PR.view=n===PR.node?null:n;prShow();renderMoves();}return;}
 if((b=t.closest('[data-go]'))){const n=fo&&fo._by.get(b.dataset.go);if(n)go(n);return;}
 if((b=t.closest('[data-mk]'))){const E=ent(b.dataset.mk),n=E.f&&E.f._by.get(E.key);S.sum=null;if(n){if(E.f!==fo)setFolder(E.f,E.key);cn=n;renderAll();}return;}
 if((b=t.closest('[data-nv]'))){const a=b.dataset.nv;if(!fo||b.disabled)return;
  if(a==='bm'){bmToggle();return;}
  if(PR&&(a==='first'||a==='prev'||a==='next'||a==='last')){prNav(a);return;}
  if(a==='first')go(fo.root);else if(a==='prev'){if(cn._p)go(cn._p);}else if(a==='next'){if(kids(cn).length)go(cn.k[0],[[nSq(cn.k[0].m.slice(0,2)),nSq(cn.k[0].m.slice(2,4))]]);}
  else if(a==='last'){let n=cn;while(n.k&&n.k.length)n=n.k[0];go(n);}else if(a==='flip'){S.flip=!S.flip;showCur2();}else if(a==='hints')setArrows(!IDX.ui.arrows);else if(a==='board')fromBoard();else if(a==='undo')undo();return;}
 if((b=t.closest('[data-g]'))){setSym(b.dataset.g);return;}
 if((b=t.closest('[data-dbt]'))){IDX.ui.db=b.dataset.dbt;saveIdx();renderDb();return;}
 if((b=t.closest('[data-dbm]'))){userMove(b.dataset.dbm,true);return;}
 if((b=t.closest('[data-dba]'))){const a=b.dataset.dba;if(a==='in')SITE_LICHESS.signIn(location.hash);else if(a==='out'){SITE_LICHESS.signOut();DB.key='';renderDb();}else{DB.key='';renderDb();}return;}
 if((b=t.closest('.srp-tabs [data-tab]'))){IDX.ui.tab=b.dataset.tab;saveIdx();D.dataset.tab=IDX.ui.tab;for(const x of D.querySelectorAll('.srp-tabs [data-tab]'))x.setAttribute('aria-selected',String(x===b));if(IDX.ui.tab==='tree'){gPaint();gFollow(true);}return;}
 if((b=t.closest('[data-pr]'))){if(b.type!=='checkbox')prClick(b.dataset.pr,b);return;}
}
function ensure(){if(!loaded){probe();loadAll();if(!fo){fo=FO.get(IDX.cur)||FO.get(IDX.order[0])||null;cn=fo?(fo._by.get(fo.last)||fo.root):null;}}}
function memShow(){if(D)q('.srp-mem').hidden=false;}
function open(o){
 ensure();o=o||{};
 if(D&&D.open){if(o.folder&&FO.get(o.folder)){S.view='study';setFolder(FO.get(o.folder),o.path);renderAll();}else if(o.home)goHome();else if(o.link){const st=stByLink(o.link);if(st)openStudy(st);}return;}
 if(!D)build();
 S.view=o.folder||o.study===false?'study':'home';S.hq='';S.newSt=false;
 if(o.folder&&FO.get(o.folder))setFolder(FO.get(o.folder),o.path);
 else if(!fo||!FO.has(fo.id))setFolder(FO.get(IDX.cur)||FO.get(IDX.order[0])||null);
 else if(o.path!=null&&fo._by.get(o.path))cn=fo._by.get(o.path);
 S.opener=document.activeElement;D.style.setProperty('--gh',(IDX.ui.graphH||170)+'px');
 for(const x of D.querySelectorAll('.srp-tabs [data-tab]'))x.setAttribute('aria-selected',String(x.dataset.tab===(IDX.ui.tab||'moves')));
 D.showModal();S.ovf=[document.documentElement.style.overflow,document.body.style.overflow];document.documentElement.style.overflow=document.body.style.overflow='hidden';
 S.base=H.homeUrl||location.pathname+location.search;
 if(o.link)try{history.replaceState(history.state,'',location.pathname+location.search);}catch(e){}   // Back leaves the study for the page, not for the same link
 try{history.pushState({srp:1},'',S.base);S.pushed=true;}catch(e){S.pushed=false;}
 if(o.link){const st=stByLink(o.link);if(st){openStudy(st);return;}S.view='home';renderAll();toast('That study is not on this device. Studies are kept in this browser; use Export · Import to move them.',[],7000);return;}
 renderAll();G.v='';gLayout();G.sx=G.sy=0;gFollow(true);
 if(BROKEN){BROKEN=false;status('One folder could not be read; a copy was kept.',true,8000);}
 if(S.view==='home')setTimeout(()=>{const c=q('.srp-sc[data-st="'+(IDX.study||'')+'"]')||q('.srp-sc')||q('.srp-home [data-a=newst]');if(c)c.focus({preventScroll:true});},0);
 else if(!fo){setTimeout(()=>{const b=q('.srp-emptyc [data-a=newf]');if(b)b.focus();},0);}
}
function doClose(){
 if(!D||!D.open)return;S.bm=false;S.closedAt=performance.now();flush();if(PR)prStop(true);popClose();if(G.tip)G.tip.hidden=true;if(S.renaming&&S.finRename)S.finRename(true);
 q('.srp-left').classList.remove('drawer');S.bar=false;S.sum=null;
 D.close();document.documentElement.style.overflow=(S.ovf||[])[0]||'';document.body.style.overflow=(S.ovf||[])[1]||'';const o=S.opener;S.opener=null;if(o&&o.focus&&document.contains(o))try{o.focus({preventScroll:true});}catch(e){}
}
function close(){
 if(!D||!D.open)return;
 if(S.pushed&&history.state&&history.state.srp){S.pushed=false;doClose();history.back();return;}
 S.pushed=false;doClose();stripLink();
}
const stripLink=()=>{if(linkOf())try{history.replaceState(history.state,'',location.pathname+location.search);}catch(e){}};
addEventListener('popstate',()=>{if(D&&D.open&&S.pushed){
  // a study link typed into the address is a new page step, not Back: open that study and keep the window
  const l=linkOf();if(l&&!(history.state&&history.state.srp)){try{history.replaceState({srp:1},'',location.href);}catch(e){}const st=stByLink(l);if(st)openStudy(st);return;}
  S.pushed=false;doClose();}if(!(D&&D.open)&&performance.now()-(S.closedAt||-1e9)<1000)stripLink();});
// ---------- api
// while the window is open the address shows where you are: My studies, or a study's own link
function syncUrl(){if(!S.pushed||!D||!D.open)return;const st=S.view==='study'&&curSt(),u=st?stUrl(st):S.base;
 if(location.pathname+location.search+location.hash!==u)try{history.replaceState(history.state,'',u);}catch(e){}}
function linkOf(h){const m=/^#\/([a-z0-9-]{3,80})$/i.exec(h==null?location.hash:h);return m?m[1]:null;}
const LINK0=linkOf();   // read before the host page starts using the address for its own things
let linked=false;
addEventListener('hashchange',()=>{const l=linkOf();if(!l||!loaded||performance.now()-(S.closedAt||-1e9)<1000)return;if(D&&D.open){try{history.replaceState({srp:1},'',location.href);}catch(e){}S.pushed=true;}open({link:l});});
function init(h){Object.assign(H,h||{});if(D&&D.open)renderAll();
 // opened with a study's link: open it once the page has started (and any start-up cover is gone)
 if(!linked&&(linkOf()||LINK0)){linked=true;const t0=Date.now(),go=()=>{const l=linkOf()||LINK0;if(!l)return;if(typeof SITE_START!=='undefined'&&SITE_START.isOpen()&&Date.now()-t0<30000){setTimeout(go,200);return;}open({link:l});};setTimeout(go,0);}}
function addLine(uci,o){
 ensure();o=o||{};const line={start:o.start&&o.start!==Chess.START?normFen(o.start):null,uci:(uci||[]).slice()};
 if(!line.uci.length){toast('Pick a line first.');return;}
 if(o.from){chooser(o.from,line);return;}
 open({study:false});chooser(q('.srp-fname'),line);
}
document.addEventListener('click',e=>{
 const t=e.target;if(!t.closest)return;
 if(t.closest('[data-rep-open]')){e.preventDefault();open();return;}
 const a=t.closest('[data-rep-add]');if(a){e.preventDefault();const bl=hostLine();if(!bl||!bl.uci.length){toast('Pick a line first.');return;}addLine(bl.uci,{start:bl.start,from:a});}
});
const _t={
 state:()=>{ensure();return{view:S.view,study:IDX.study,studies:IDX.studies.map(x=>({id:x.id,name:x.name,folders:stFolders(x).map(f=>f.name)})),open:!!(D&&D.open),mem:MEM,cur:fo&&fo.id,tab:IDX.ui.tab,trash:IDX.trash.map(t=>t.name),folders:IDX.order.map(id=>{const f=FO.get(id);return{id,name:f.name,side:f.side,start:f.start,n:f._n,lines:linesOf(f).length,due:dueCount(f)};})};},
 cur:()=>cn?uciOf(cn):null,
 tree:()=>fo?canon(fo.root):null,
 play:u=>userMove(u,false),
 go:p=>{const k=Array.isArray(p)?p.join('.'):String(p);const n=fo&&fo._by.get(k);if(n)go(n);return !!n;},
 nodeXY:p=>{if(!fo)return null;gLayout();const k=Array.isArray(p)?p.join('.'):String(p),n=fo._by.get(k),e=n&&G.pos.get(n);if(!e)return null;gSize();const r=G.cv.getBoundingClientRect();return{x:r.left+gx(e.ply),y:r.top+gy(e.lane)};},
 prac:()=>fo?{on:!!PR,i:PR&&PR.i,n:PR&&PR.queue.length,queue:PR&&PR.queue.slice(),target:PR&&PR.target&&PR.target._key,node:PR&&PR.node._key,view:PR&&PR.view?PR.view._key:null,miss:PR&&PR.miss,here:PR&&PR.here,slips:PR&&PR.slips,between:PR&&PR.between,arrow:PR&&PR.arrow,res:PR&&PR.res.slice(),sum:S.sum&&S.sum.text,rec:JSON.parse(JSON.stringify(fo.prac))}:null,
 lines:()=>fo?linesOf(fo).map(l=>({key:l.key,t:l.t,mine:l.mine,state:lstate(fo,l.key).s})):[],
 pgn:()=>fo?pgnOf(fo):'',
 parse:(t,o)=>{const r=parseGames(t,o||{});return{games:r.games.map(g=>({tags:g.tags,start:g.start,root:canon(g.root)})),skipped:r.skipped,bad:r.bad};},
 flush,
 view:()=>({drawn:G.drawn,z:G.z,sx:G.sx,sy:G.sy,W:G.W,H:G.H,maxPly:G.maxPly,lanes:G.lanes,v:G.v}),
 get now(){return T.now;},set now(f){T.now=typeof f==='function'?f:()=>Date.now();for(const f2 of FO.values())def(f2,'_lines',null);if(D&&D.open)renderAll();}
};
return{init,open,close,addLine,importText,exportAll,_t};
})();

if(typeof window!=="undefined")window.SITE_REP=SITE_REP;

;
/* Chess Atlas: every named opening line as one tree you can pan, zoom and inspect.
   Two ways to read the same 3,865 lines, as on the classic opening posters (left to right, curved links, each parent
   centred on its children; a branch's name sits left of its dot, an end of a line right of it):
     By name:  first move > opening > each level of its name
               ("Sicilian Defense: Najdorf Variation, English Attack" -> Sicilian Defense > Najdorf Variation > English Attack)
     By moves: the actual move tree, one column per move, with each named position labelled.
   Click a name to inspect it (board, moves, branches, other move orders), click a dot to fold or unfold. */
(function(){
'use strict';
const $=id=>document.getElementById(id);
const DATA=window.ATLAS_OPENINGS,PIECES=window.ATLAS_PIECES;
// Where each line goes after its name runs out: Stockfish's best move for both sides until the game really ends
// (tools/bestlines.mjs; key = the line's moves, t = the moves after it, end/r = how it finished, m = Great/Brilliant marks).
const TAILS=window.ATLAS_TAILS||{};
const FIRST_NAMES={e4:"King's Pawn",d4:"Queen's Pawn",c4:'English',Nf3:'Réti',f4:"Bird's",b3:'Nimzo-Larsen',g3:'Hungarian',b4:'Polish',e3:"Van 't Kruijs",d3:'Mieses',Nc3:'Van Geet',c3:'Saragossa',a3:"Anderssen's",h3:'Clemenz',a4:'Ware',g4:'Grob',h4:'Kádas',f3:'Barnes',Na3:'Durkin',Nh3:'Amar'};
const FF='system-ui,"Segoe UI",sans-serif',ROW=20;
const esc=s=>String(s).replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));
const norm=t=>t.toLowerCase().normalize('NFD').replace(/[̀-ͯ]/g,'').replace(/[’']/g,"'");
const plyLabel=(i,san)=>i%2===0?(i/2+1)+'. '+san:((i-1)/2+1)+'… '+san;
const numbered=(san,from=0)=>san.map((s,i)=>{const k=i+from;return (k%2===0?(k/2+1)+'. ':(i===0?Math.floor(k/2)+1+'… ':''))+s;}).join(' ');
const family=name=>name.split(':')[0].trim();
const DY_START=location.hash==='#daily';
const MY={src:'chesscom',user:'',side:'all',on:false,max:300,when:0,games:[],total:0,score:0};   // your games on the map   // read before the tree writes its own hash
const store={get(k,d){try{const v=localStorage.getItem(k);return v==null?d:JSON.parse(v);}catch(e){return d;}},set(k,v){try{localStorage.setItem(k,JSON.stringify(v));}catch(e){}}};

// ================= data: lines, the move tree, the name tree =================
const NODES=[];
function mk(tree,name,parent,kind){const n={id:NODES.length,tree,name,parent,kind,kids:[],lines:[],open:false,depth:parent?parent.depth+1:0,x:0,y:0,dx:0,dy:0,sx:0,sy:0,count:0,hue:6};NODES.push(n);if(parent)parent.kids.push(n);return n;}

// the move tree: one node per move; every named line ends on one of them
const MROOT=mk('m','Start position',null,'root');
const KEYS=new Map();   // position -> move-tree nodes that reach it
// a position's key: board, side to move, castling, and the en passant square only when a pawn can take there (chess.js
// writes it only then), Lichess's rule for naming positions: real transpositions still meet, different positions do not
const posKey=f=>{const s=f.split(' ');return s.slice(0,s[3]!=='-'?4:3).join(' ');};
const LINES=DATA.map(([eco,name,u],i)=>{const uci=u.split(' '),p=Chess.Pos.fromFEN(Chess.START),san=[];let cur=MROOT;
 for(let k=0;k<uci.length;k++){const m=Chess.findMove(p,uci[k]);if(!m)break;const s=Chess.san(p,m);p.make(m);san.push(s);
  cur.km=cur.km||new Map();let c=cur.km.get(uci[k]);
  if(!c){c=mk('m',plyLabel(k,s),cur,'ply');cur.km.set(uci[k],c);c.u=uci[k];c.san=s;c.ply=k;c.key=posKey(p.toFEN());
  const a=KEYS.get(c.key);a?a.push(c):KEYS.set(c.key,[c]);}
  cur=c;}
 const L={i,eco,name,uci:uci.slice(0,san.length),san,mnode:cur};cur.lines.push(L);return L;});
for(const n of NODES)delete n.km;
// names go with the position, as on Lichess: a move order that reaches a named position by another way carries its name
const NAMEDKEY=new Map();for(const L of LINES)if(!NAMEDKEY.has(L.mnode.key))NAMEDKEY.set(L.mnode.key,L);
function lineAt(n){return n.lines[0]||(n.key&&NAMEDKEY.get(n.key))||null;}
/* Past the names: what masters played (tools/masters.mjs, from Lichess's masters database). Extra move-tree nodes with
   ext={w,d,b,g} (white wins, draws, black wins, games), drawn dashed and muted so the named theory stays apart. */
// They come in a file of their own (ChessAtlas.masters.js), loaded once the page is up, so the page opens as fast however
// many there are; until then the tree is the named lines. EXT_N is their number, known from the start for the counts.
let EXT=0,MLOADED=false;const EXT_N=window.ATLAS_MASTERS_N||0;
// for every move-tree node: how many master moves lie below it (a named move can have them beside its named branches)
function mcount(n){let k=0;for(const x of n.allKids||n.kids)k+=mcount(x)+(x.ext?1:0);n.mN=k;return k;}
mcount(MROOT);
/* One tree, the moves; a tick in the toolbar narrows it to the named positions (on by default) or opens it up to every
   master move as well. The master moves are taken out of each named move's kids, not hidden in drawing, so layout,
   folding, the board and its arrows all see the same tree. */
let NAMED=true;   // the tree shows the named moves; master moves come in where you are (no switch: the move you are on shows them all)
for(const n of NODES)if(n.tree==='m')n.allKids=n.kids;
/* Your own moves: a move played on the board that no named line or master game has grows a branch of its own, off the
   exact position it was played from. They are kept on this device (OWNK: one path of moves from the start per move) and
   drawn in their own colour; a master move found later at the same place takes the branch over. */
const OWNK='atlas_own_v1';let OWN=new Set(store.get(OWNK,[]));
function ownMake(parent,u,kind){const pu=uciOf(parent),p=posAfter(pu,pu.length).p,m=Chess.findMove(p,u);if(!m)return null;const san=Chess.san(p,m);p.make(m);
 const c=mk('m',plyLabel(pu.length,san),parent,'ply');c.allKids=c.kids;if(parent.allKids!==parent.kids)parent.allKids.push(c);
 c.u=u;c.san=san;c.ply=pu.length;c.own=kind!=='sf';c.sf=kind==='sf';c.hue=parent.hue;c.key=posKey(p.toFEN());const a=KEYS.get(c.key);a?a.push(c):KEYS.set(c.key,[c]);return c;}
// One past a master move has nowhere to go until the masters file is in: it waits (OWN_WAIT) and stays saved meanwhile.
const OWN_WAIT=[];
function ownRestore(keys){let gone=false;for(const k of keys.sort((a,b)=>a.split(' ').length-b.split(' ').length)){const u=k.split(' '),par=mnodeAll(u.slice(0,-1));
  if(!par&&!MLOADED){OWN_WAIT.push(k);continue;}
  if(!par||par.allKids.some(x=>x.u===u[u.length-1])||!ownMake(par,u[u.length-1])){OWN.delete(k);gone=true;}}
 if(gone)store.set(OWNK,[...OWN]);}
ownRestore([...OWN]);
/* With Named only on, a game played on the board past the names still pulls the tree along: the master moves on the
   board's line (and what grows from where you are) come into the tree, and leave it again as soon as the board goes back
   (undo, start, a new game). REVEAL holds the master moves on the board's line. */
let REVEAL=new Set();
/* Multiverse view: moves played on the board show as one line (ROUTE: root to where you are)
   with only its tip fanned out into the possible next moves (ROUTE.open), and a move you click in the tree fans out the same way.
   Behind you is one line, ahead are the branches. Unfold all or Fold all brings back the whole tree. */
let ROUTE=null;
function baseKids(n){return n.tree!=='m'?(n.base||(n.base=n.kids)):n.ext||!NAMED?n.allKids:n.allKids.filter(k=>!k.ext||REVEAL.has(k));}
// where you are, every possibility ahead shows: the named moves, then what masters played (dashed), Named only or not
function applyNamed(){for(const n of NODES)if(n.tree==='m'||ROUTE||n.base){const k=baseKids(n),R=ROUTE&&ROUTE.tree===n.tree;n.kids=R&&n!==ROUTE.open?k.filter(c=>ROUTE.has(c)):R&&n.allKids?n.allKids:k;}}
function setRoute(t,fan){const R=t?new Set():null;if(R){R.tree=t.tree;R.open=fan?t:null;R.add(t);if(fan)t.open=true;for(let m=t.parent;m;m=m.parent){R.add(m);m.open=true;}}
 if(!R&&!ROUTE)return false;ROUTE=R;applyNamed();return true;}
// a master move is in the tree when its first master ancestor (the one hanging off a named move) is on the board's line
function inView(t){let m=t;while((m.own||m.sf)&&m.parent)m=m.parent;while(m.ext&&m.parent&&m.parent.ext)m=m.parent;return !NAMED||!m.ext||REVEAL.has(m);}
/* Attach the master moves: shortest paths first, so each one's parent is already there. Done in slices of a few
   milliseconds, so the page stays responsive while tens of thousands of moves come in. */
// shortest first by one pass into buckets by length (a sort that splits every key on every comparison took seconds on
// a phone, in one piece, before the slices begin); within a length the keys keep their order, as the stable sort did
function attachMasters(M,done){const by=[];for(const k in M){if(!Object.prototype.hasOwnProperty.call(M,k))continue;let d=0;if(k){d=1;for(let j=k.indexOf(' ');j>=0;j=k.indexOf(' ',j+1))d++;}(by[d]||(by[d]=[])).push(k);}
 const paths=[].concat(...by.filter(Boolean));let i=0;
 (function slice(){const t0=performance.now();
  while(i<paths.length&&performance.now()-t0<14){const pth=paths[i++],pu=pth?pth.split(' '):[],parent=mnodeAll(pu);if(!parent)continue;const base=parent.fen||(parent.fen=posAfter(pu,pu.length).p.toFEN());   // each new move keeps its position, so its own moves don't replay the line
   parent.mb=M[pth].map(([u,,w,d,b])=>[u,w+d+b]);   // every master move here with its games, for the Book rule (gradecore.js masterBookOf)
   for(const [u,san,w,d,b,mr] of M[pth]){const was=kidOf(parent,u);if(was){if(was.own){was.own=false;was.ext={w,d,b,g:w+d+b};EXT++;}if(mr)was.mr=mr;continue;}const q=Chess.Pos.fromFEN(base),m=Chess.findMove(q,u);if(!m)continue;q.make(m);
    const c=mk('m',plyLabel(pu.length,san),null,'ply');c.parent=parent;c.depth=parent.depth+1;c.allKids=c.kids;parent.allKids.push(c);
    c.fen=q.toFEN();c.u=u;c.san=san;c.ply=pu.length;c.key=posKey(c.fen);c.ext={w,d,b,g:w+d+b};EXT++;if(mr)c.mr=mr;
    const a=KEYS.get(c.key);a?a.push(c):KEYS.set(c.key,[c]);}}
  if(i<paths.length)YIELD(slice);else{for(const n of NODES)if(n.fen)n.fen=undefined;done();}})();}
// hand the page back between slices without setTimeout's 4 ms floor
const YIELD=(()=>{const ch=new MessageChannel(),q=[];ch.port1.onmessage=()=>q.shift()();return f=>{q.push(f);ch.port2.postMessage(0);};})();
function mastersReady(){
 for(const n of NODES)if(n.tree==='m'&&!n.ext&&!n.mr){const r=MRARE[n.kind==='root'?'':uciOf(n).join(' ')];if(r)n.mr=r;}MRARE=null;
 for(const n of NODES)if(n.tree==='m'&&n.allKids&&n.allKids.some(k=>k.ext))n.allKids.sort((a,b)=>b.count-a.count||gamesOf(b)-gamesOf(a)||a.san.localeCompare(b.san));
 MLOADED=true;ownRestore(OWN_WAIT.splice(0));mcount(MROOT);REVEAL=new Set();revealPath();applyNamed();miniDirty=true;relayout();nmReady();if(BL)drawBoard();
 // opened with a link to a master move: go there now, unless you have moved on since
 const h=HASH0.startsWith('#m=')?fromHash(HASH0):null;if(h&&h.ext&&tr.sel===START_SEL){if(NAMED)setNamed(false,true);goTo(h);}
 else{if(BL&&BK){joinSync();follow();}if(tr.sel)select(tr.sel,true);}
 if(UF_PEND){const f=UF_PEND;UF_PEND=false;loadMasters.wait=false;f();}
 if(loadMasters.wait){loadMasters.wait=false;toast('Every move: '+EXT.toLocaleString()+' master moves added to the named lines.');}
 draw();if(mastersReady.hold){mastersReady.hold();mastersReady.hold=null;}for(const f of MX_WAIT.splice(0))f();}
// the master games at a position, for My studies' Database box (from mfacts): {white,draws,black,total,moves:[{uci,san,white,draws,black}]}, or null.
// Asking loads the master games if they are not in yet.
const MX_WAIT=[];
function mastersAt(fen){const key=posKey(fen);
 const X=key===posKey(Chess.START)?MROOT:(KEYS.get(key)||[]).find(x=>x.mr);
 const f=X&&mfacts(X);if(!f||!f.list.length)return null;const p=Chess.Pos.fromFEN(fen),o={white:0,draws:0,black:0,total:f.tot,moves:[]};
 for(const [uci,,w,d,b] of f.list){const m=Chess.findMove(p,uci);if(!m)continue;o.moves.push({uci,san:Chess.san(p,m),white:w,draws:d,black:b});o.white+=w;o.draws+=d;o.black+=b;}
 return o.moves.length?o:null;}
function mastersFor(fen){if(MLOADED||!window.ATLAS_MASTERS_SRC||!EXT_N)return Promise.resolve(mastersAt(fen));
 return new Promise(ok=>{const t=setTimeout(()=>ok(null),20000);MX_WAIT.push(()=>{clearTimeout(t);ok(mastersAt(fen));});loadMasters();});}
function loadMasters(){if(MLOADED||loadMasters.busy)return;if(!window.ATLAS_MASTERS_SRC||!EXT_N){nmSettle();return;}loadMasters.busy=true;
 const sc=document.createElement('script');sc.src=window.ATLAS_MASTERS_SRC;
 sc.onload=()=>{const M=window.ATLAS_MASTERS||{};window.ATLAS_MASTERS=null;MNAMED=window.ATLAS_MNAMED||null;window.ATLAS_MNAMED=null;TOPG=window.ATLAS_TOPG||null;window.ATLAS_TOPG=null;MRARE=window.ATLAS_MRARE||{};window.ATLAS_MRARE=null;attachMasters(M,mastersReady);};
 sc.onerror=()=>{loadMasters.busy=false;nmSettle();toast('The master moves could not be loaded (ChessAtlas.masters.js missing next to the page?). The named lines all work.');};
 document.head.appendChild(sc);}
function revealPath(){const R=new Set();if(NAMED&&typeof BL!=='undefined'&&BL){let n=MROOT;for(const u of BL.slice(0,BK)){n=n.allKids&&kidOf(n,u);if(!n)break;if(n.ext)R.add(n);}
  // reached by another move order: the master moves that lead to that position come into view instead
  if(!n&&BK){const P=placeOf(BL,BK);if(P.trans&&P.out==null)for(let m=P.n;m;m=m.parent)if(m.ext)R.add(m);}}   // past your own or Stockfish's moves at the tip too
 if(R.size===REVEAL.size&&[...R].every(x=>REVEAL.has(x)))return false;
 for(const x of REVEAL)if(!R.has(x))x.open=false;   // what grew from it folds with it
 REVEAL=R;applyNamed();return true;}
applyNamed();
function mnodeAll(uci){let n=MROOT;for(const u of uci){n=kidOf(n,u);if(!n)return null;}return n;}
// a move's own branch from n, not a branch that joins a line elsewhere by another move order
function kidOf(n,u){return n.allKids.find(k=>k.u===u&&!k.join);}
const gamesOf=n=>n.ext?n.ext.g:0,pct=(x,g)=>Math.round(x/g*100)+'%';
// master games for a named move (the same file brings them): how often masters played the move that reaches n
let MNAMED=null,MRARE=null,TOPG=null;   // TOPG: the top master games by position (tools/topgames.mjs): {games, at}
// the top master games of a position: the highest-rated games in Lichess's masters database that reached it, each
// opening on Lichess (the link its own explorer uses), with the move played here
function renderGames(n){const el=$('pGames'),k=n.kind==='root'?posKey(Chess.START):n.key,a=TOPG&&k&&TOPG.at[k];
 if(!a||!a.length||n.tree!=='m'){el.innerHTML='';return;}const p=posAfter(uciOf(n),uciOf(n).length).p,col=k.split(' ')[1]==='w'?'white':'black',ply=uciOf(n).length;
 const MON=['Jan','Feb','Mar','Apr','May','Jun','Jul','Aug','Sep','Oct','Nov','Dec'],when=s=>s.length>4?MON[+s.slice(5,7)-1]+' '+s.slice(0,4):s,res={'1':'1–0','0':'0–1','½':'½–½'};
 let li='';for(let i=0;i<a.length;i+=2){const g=TOPG.games[a[i]],m=Chess.findMove(p,a[i+1]);if(!m)continue;
  li+='<li><a href="https://lichess.org/import/master/'+g[0]+'/'+col+'" target="_blank" rel="noopener"><span><b>'+esc(g[1])+'</b> '+g[2]+' – <b>'+esc(g[3])+'</b> '+g[4]+'</span><i>'+esc(numbered([Chess.san(p,m)],ply))+' · '+when(g[6])+'</i></a><small>'+res[g[5]]+'</small></li>';}
 el.innerHTML=li?'<h3>Top master games</h3><ul>'+li+'</ul><p class="src">The highest-rated games in Lichess’s masters database that reached this position. Each opens on Lichess.</p>':'';}   // MRARE: what masters played at the named positions that the tree leaves out (n.mr: [games, uci, w, d, b, ...])
function mstat(n){if(n.ext)return n.ext;if(!MNAMED||n.kind==='root')return null;const u=lineOf(n);const x=u.length&&MNAMED[u.join(' ')];return x?{w:x[0],d:x[1],b:x[2],g:x[0]+x[1]+x[2]}:null;}
const wdl=e=>'White won '+pct(e.w,e.g)+', drawn '+pct(e.d,e.g)+', Black won '+pct(e.b,e.g);

// the name tree: each opening hangs under the first move of its shortest line
const NROOT=mk('n','Chess openings',null,'root');
const firsts=new Map(),HK=new Map();
{const fam=new Map();for(const L of LINES){const f=family(L.name),o=fam.get(f);if(!o||L.uci.length<o.length)fam.set(f,L.uci);}
 const byPath=new Map();
 const firstNode=u=>{let n=firsts.get(u);if(n)return n;const san=MROOT.kids.find(k=>k.u===u).san;n=mk('n','1. '+san,NROOT,'move');n.sub=FIRST_NAMES[san]||'';n.shared=[u];firsts.set(u,n);return n;};
 for(const L of LINES){const f=family(L.name),rest=L.name.includes(':')?L.name.slice(L.name.indexOf(':')+1).split(',').map(s=>s.trim()).filter(Boolean):[];
  const path=[f].concat(rest);let parent=firstNode(fam.get(f)[0]),key=String(parent.id);
  path.forEach((part,i)=>{key+='\u0001'+part;let n=byPath.get(key);if(!n){n=mk('n',part,parent,i===0?'family':'var');n.full=path.slice(0,i+1);byPath.set(key,n);}parent=n;});
  parent.lines.push(L);L.nnode=parent;}}

// counts and ECO ranges, then order: theory-heavy first moves first, names alphabetically (like the posters), moves by how much theory follows
function tally(n){let c=n.lines.length,lo=null,hi=null;for(const L of n.lines){if(!lo||L.eco<lo)lo=L.eco;if(!hi||L.eco>hi)hi=L.eco;}
 for(const k of n.kids){tally(k);c+=k.count;if(k.lo&&(!lo||k.lo<lo))lo=k.lo;if(k.hi&&(!hi||k.hi>hi))hi=k.hi;}n.count=c;n.lo=lo;n.hi=hi;}
tally(NROOT);tally(MROOT);
NROOT.kids.sort((a,b)=>b.count-a.count);
for(const n of NODES){if(n===NROOT)continue;if(n.tree==='n')n.kids.sort((a,b)=>a.name.localeCompare(b.name));else n.kids.sort((a,b)=>b.count-a.count||gamesOf(b)-gamesOf(a)||a.san.localeCompare(b.san));
 n.lines.sort((a,b)=>a.uci.length-b.uci.length||a.name.localeCompare(b.name));}
// a name node with no line of its own: the moves its whole branch shares
for(const n of NODES){if(n.tree!=='n'||n.lines.length||!n.kids.length||n.shared)continue;const ls=[];(function walk(m){for(const l of m.lines)ls.push(l.uci);m.kids.forEach(walk);})(n);
 let k=0;while(ls.every(l=>l.length>k&&l[k]===ls[0][k]))k++;n.shared=ls[0].slice(0,k);}
// colours follow the first move (the six with the most theory get their own)
NROOT.kids.forEach((k,i)=>{const h=i<6?i:6;(function paintHue(n){n.hue=h;n.kids.forEach(paintHue);})(k);const mk1=MROOT.kids.find(m=>m.u===k.shared[0]);if(mk1)(function paintHue(n){n.hue=h;n.kids.forEach(paintHue);})(mk1);});
// stable addresses for links (#n=… / #m=…)
for(const n of NODES)if(n.tree==='n'&&n!==NROOT)HK.set(n.kind==='move'?'@'+n.shared[0]:n.full.join('|'),n);
const FAMS=NROOT.kids.reduce((s,k)=>s+k.kids.length,0);

function uciOf(n){const u=[];for(let m=n;m&&m.u;m=m.parent)u.unshift(m.u);return u;}
function sanOf(n){const s=[];for(let m=n;m&&m.san;m=m.parent)s.unshift(m.san);return s;}
function mnodeAt(uci){let n=MROOT;for(const u of uci){n=n.kids.find(k=>k.u===u&&!k.join);if(!n)return null;}return n;}
function lineOf(n){if(n.tree==='m')return uciOf(n);return n.lines[0]?n.lines[0].uci:n.shared||[];}
function namedAbove(n){for(let m=n.parent;m;m=m.parent)if(lineAt(m))return m;return null;}
// what a move-tree node is called: its line's name, without the opening's name when a named position above already says it
function mName(n,L){L=L||lineAt(n);if(!L)return '';const a=namedAbove(n);if(a&&family(lineAt(a).name)===family(L.name)&&L.name.includes(':'))return L.name.slice(L.name.indexOf(':')+1).trim();return L.name;}
function titleOf(n){if(n.tree==='n'){if(n.kind==='root')return 'Chess openings';if(n.kind==='move')return n.name+(n.sub?' · '+n.sub:'');return n.full.length>1?n.full[0]+': '+n.full.slice(1).join(', '):n.full[0];}
 if(n.kind==='root')return 'Start position';if(lineAt(n))return lineAt(n).name;
 if(n.ext){const a=namedAbove(n);return (a?lineAt(a).name+' · ':'')+plyLabel(n.ply,n.san)+(a?' ('+(n.ply-a.ply)+' master move'+(n.ply-a.ply>1?'s':'')+' on)':'');}
 return numbered(sanOf(n));}
// the panel's heading: a long path past the names shows the last name and only its last few moves (the crumbs above keep the whole path)
function panelTitle(n){const s=n.tree==='m'&&n.kind!=='root'&&!lineAt(n)&&!n.ext?sanOf(n):null;if(!s||s.length<=6)return titleOf(n);
 const a=namedAbove(n),k0=a?a.ply+1:0;let k=s.length-4;k-=k&1;k=Math.max(k0,k);   // the last 4 or 5 moves, from a White move
 let d=0,o=0,f=0;for(let m=n;m&&m!==a&&m.san;m=m.parent){d++;if(m.own)o++;else if(m.sf)f++;}
 return (a?lineAt(a).name+' · ':'')+(k>k0?'… ':'')+numbered(s.slice(k),k)+(a?' ('+d+(o===d?' own':f===d?' Stockfish':'')+' move'+(d>1?'s':'')+' on)':'');}
// the same place in the other tree
function nodeFor(n,mode){if(!n||n.tree===mode)return n;
 if(mode==='m'){if(n.kind==='root')return MROOT;return mnodeAt(lineOf(n))||MROOT;}
 for(let m=n;m;m=m.parent){if(m.lines.length)return m.lines[0].nnode;if(m.depth===1)return firsts.get(m.u)||NROOT;}return NROOT;}

// ================= trees, layout, view =================
const TREES={n:{root:NROOT,vis:[],V:{x:40,y:40,s:1},sel:null,colw:[0,170,250,250,230,230,220,220,220],dflt:220,ready:false},
             m:{root:MROOT,vis:[],V:{x:40,y:40,s:1},sel:null,colw:[0,130],dflt:112,ready:false}};
let mode='n',tr=TREES.n,V=tr.V;
NROOT.open=true;MROOT.open=true;
function layout(t){const xs=[0];for(let d=1;d<64;d++)xs[d]=xs[d-1]+(t.colw[d]||t.dflt);let y=0;
 (function place(n){n.x=xs[n.depth];if(!n.open||!n.kids.length){n.y=y*ROW;y++;return;}for(const k of n.kids)place(k);n.y=(n.kids[0].y+n.kids[n.kids.length-1].y)/2;})(t.root);
 t.vis=[];(function walk(n){t.vis.push(n);if(n.open)n.kids.forEach(walk);})(t.root);
 let x1=0,y0=Infinity,y1=-Infinity;for(const n of t.vis){if(n.x>x1)x1=n.x;if(n.y<y0)y0=n.y;if(n.y>y1)y1=n.y;}t.box={x0:t.root.x,x1,y0,y1};}

const cv=$('map'),ctx=cv.getContext('2d');let W=0,H=0,DPR=1;
const panelOn=()=>$('panel').classList.contains('on')&&W>900;
const viewW=()=>W-(panelOn()?390:0);
const boardRoomW=()=>W-(W>900?390:0);   // the board's size leaves room for the panel whether it is open or not, so opening or closing it never resizes the board under the pointer
function resize(){const r=cv.getBoundingClientRect();DPR=window.devicePixelRatio||1;W=r.width;H=r.height;cv.width=Math.round(W*DPR);cv.height=Math.round(H*DPR);miniDirty=true;draw();}

// ---- motion: the camera glides, branches slide open from their parent ----
const ease=t=>t<.5?4*t*t*t:1-Math.pow(-2*t+2,3)/2;
let anim=null,flight=null,raf=0,CAMU=false,EXIT=null;   // EXIT: where the selected line left the master games (exitOf)
//   // CAMU: you zoomed or panned the tree yourself, so a move only slides into view, at your zoom
function draw(){if(!raf)raf=requestAnimationFrame(frame);}
/* The tree never leaves sight: zooming out stops once the open tree fills about half the view (a small tree can't
   shrink to a dot), and panning or zooming in on empty space stops with part of the tree still on screen. */
function minS(){const b=tr.box;if(!b)return 0.02;const w=b.x1-b.x0+300,h=b.y1-b.y0+ROW*2;return Math.max(0.02,Math.min(0.35,0.5*Math.min(viewW()/w,H/h)));}
function keepInView(){const vis=tr.vis;if(!vis||!vis.length)return;const s=V.s,M=90,AW=viewW(),bx=liveShown()?LVEL.getBoundingClientRect().right-cv.getBoundingClientRect().left:0,x0=STACK()?M:Math.max(M,Math.min(bx+40,AW*0.6)),x1=AW-M,y0=STACK()?Math.max(M,stackBox().y0+20):M,y1=H-M;   // right of the board: what is under it is out of sight
 let best=null,bd=Infinity;
 for(const n of vis){const x=n.x*s+V.x,y=n.y*s+V.y;if(x>=x0&&x<=x1&&y>=y0&&y<=y1)return;   // a move is in view: nothing to do
  const dx=x<x0?x0-x:x>x1?x-x1:0,dy=y<y0?y0-y:y>y1?y-y1:0,d=dx*dx+dy*dy;if(d<bd){bd=d;best=[x,y];}}
 // nothing in view: slide the nearest move back to the edge of the view
 if(best){V.x+=best[0]<x0?x0-best[0]:best[0]>x1?x1-best[0]:0;V.y+=best[1]<y0?y0-best[1]:best[1]>y1?y1-best[1]:0;}}
// what you can see of the tree: right of the board (where it waits at the left edge), left of the side panel
function seeBox(){const M=28,c=cv.getBoundingClientRect();if(STACK()){const sb=stackBox();return {x0:M,x1:viewW()-M,y0:sb.y0+M,y1:sb.y1-M};}const x1=viewW()-M,bx=liveShown()?LVX+LVW*liveK()-c.left:0,pn=$('panel'),bot=W<=900&&pn.classList.contains('on')?innerHeight-14-pn.offsetHeight-c.top:H;   // above the panel where it is a sheet at the bottom
 return {x0:Math.min(x1-160,Math.max(M,bx+M)),x1,y0:M+20,y1:Math.max(M+80,Math.min(H,bot)-M-50)};}
// the move you are on slides into view by the least it takes, at your zoom (an open move's name is left of its dot, a leaf's right of it)
function camKeep(n,now){const b=seeBox(),L=lab(n,V.s);ctx.font=L.font;const w=L.show?ctx.measureText(n.name).width:0,leafy=!n.open||!n.kids.length,lw=(leafy?0:w)+16,rw=leafy?w+90:70,x=n.x*V.s+V.x,y=n.y*V.s+V.y,
 dx=x-lw<b.x0?b.x0-(x-lw):x+rw>b.x1?b.x1-(x+rw):0,dy=y<b.y0?b.y0-y:y>b.y1?b.y1-y:0;if(Math.abs(dx)<1&&Math.abs(dy)<1)return;
 const far=Math.abs(dx)>b.x1-b.x0||Math.abs(dy)>b.y1-b.y0;if(now){flight=null;if(far){V.x=b.x0+(b.x1-b.x0)*0.4-n.x*V.s;V.y=(b.y0+b.y1)/2-n.y*V.s;}else{V.x+=dx;V.y+=dy;}draw();return;}   // now: at once (the wheel), no glide to cut short
 if(far){flyTo(n.x,n.y,V.s,b.x0+(b.x1-b.x0)*0.4,(b.y0+b.y1)/2,420);return;}
 const sx=viewW()/2,sy=H/2;flyTo((sx-V.x-dx)/V.s,(sy-V.y-dy)/V.s,V.s,sx,sy,360);}
function frame(now){raf=0;
 if(flight){const f=flight,e=ease(Math.min(1,(now-f.t0)/f.dur));let s=Math.exp(Math.log(f.s0)+(Math.log(f.s1)-Math.log(f.s0))*e);s*=1-f.bump*Math.sin(Math.PI*e);
  const wx=f.wx0+(f.wx1-f.wx0)*e,wy=f.wy0+(f.wy1-f.wy0)*e;V.s=s;V.x=f.sx-wx*s;V.y=f.sy-wy*s;if(e>=1)flight=null;}
 if(!flight)keepInView();
 if(anim){const e=ease(Math.min(1,(now-anim.t0)/anim.dur));for(const n of tr.vis){n.dx=n.sx+(n.x-n.sx)*e;n.dy=n.sy+(n.y-n.sy)*e;}if(e>=1){anim=null;miniDirty=true;}}
 ctx.setTransform(DPR,0,0,DPR,0,0);paint(ctx,V,W,H,null);paintMini();placeLive();
 $('zoomPct').textContent=Math.round(V.s*100)+'%';
 if(flight||anim||performance.now()<OWNT)draw();}
// put world point (wx,wy) at screen point (sx,sy) with zoom s; long trips zoom out a little on the way
function flyTo(wx,wy,s,sx,sy,dur){sx=sx==null?viewW()/2:sx;sy=sy==null?H/2:sy;s=Math.max(0.02,Math.min(4,s));
 const wx0=(sx-V.x)/V.s,wy0=(sy-V.y)/V.s,dist=Math.hypot(wx-wx0,wy-wy0)*Math.min(V.s,s);
 if(matchMedia('(prefers-reduced-motion: reduce)').matches)dur=1;
 flight={t0:performance.now(),dur:dur||Math.min(900,380+dist*0.12),s0:V.s,s1:s,sx,sy,wx0,wy0,wx1:wx,wy1:wy,bump:dist>H*1.5?Math.min(.6,dist/(dist+H*3)):0};draw();}
function relayout(anchor){const s=V.s,old=new Map();for(const n of tr.vis)old.set(n,[n.dx*s+V.x,n.dy*s+V.y]);
 const before=anchor&&old.get(anchor);layout(tr);
 if(anchor&&before){V.x=before[0]-anchor.x*s;V.y=before[1]-anchor.y*s;if(flight){flight=null;}}
 for(const n of tr.vis){let o=old.get(n);if(!o){let p=n.parent;while(p&&!old.has(p))p=p.parent;o=p?old.get(p):[n.x*s+V.x,n.y*s+V.y];}n.sx=(o[0]-V.x)/s;n.sy=(o[1]-V.y)/s;n.dx=n.sx;n.dy=n.sy;}
 anim={t0:performance.now(),dur:matchMedia('(prefers-reduced-motion: reduce)').matches?1:300};miniDirty=true;draw();}
function snap(){for(const n of tr.vis){n.dx=n.x;n.dy=n.y;}anim=null;}
function bounds(n,useDisplay){let y0=Infinity,y1=-Infinity,x1=-Infinity;(function walk(m){const y=useDisplay?m.dy:m.y;y0=Math.min(y0,y);y1=Math.max(y1,y);x1=Math.max(x1,m.x);if(m.open)m.kids.forEach(walk);})(n);return {x0:n.x,x1,y0,y1};}
// the whole branch on screen; one too tall to read is fitted by width from its top instead, to scroll down through
function fitV(n){n=n||tr.root;const b=bounds(n),RES=n.kind==='root'&&liveShown()?LVW*liveK()+200:0,AW=viewW()-RES,w=b.x1-b.x0+(n.kind==='root'?260:330),h=b.y1-b.y0+ROW*2;
 let s=Math.max(0.02,Math.min(2.2,Math.min((AW-60)/w,(H-60)/h)));
 if(ROW*s<9){s=Math.min(1,Math.max(0.5,(AW-80)/w));return {x:RES+40-b.x0*s+(n.kind==='root'?0:120*s),y:H/2-n.y*s,s};}   // too tall to read whole: the branch's own row, centred
 return {x:RES+Math.max(30,(AW-w*s)/2)-b.x0*s+(n.kind==='root'?0:120*s),y:(H-(b.y1+b.y0)*s)/2,s};}
function fit(n,instant){CAMU=false;const t=fitV(n);if(instant){V.x=t.x;V.y=t.y;V.s=t.s;draw();return;}const sx=viewW()/2,sy=H/2;flyTo((sx-t.x)/t.s,(sy-t.y)/t.s,t.s,sx,sy);}
function zoomAt(f,sx,sy){flight=null;CAMU=true;const s=Math.max(Math.min(minS(),V.s),Math.min(4,V.s*f)),k=s/V.s;V.x=sx-(sx-V.x)*k;V.y=sy-(sy-V.y)*k;V.s=s;draw();}
function zoomBy(f){CAMU=true;const sx=viewW()/2,sy=H/2,wx=(sx-V.x)/V.s,wy=(sy-V.y)/V.s;flyTo(wx,wy,Math.max(Math.min(minS(),V.s),V.s*f),sx,sy,260);}
// bring a node into view (and readable) without throwing away where the user is
function focusNode(n,minS){const s=Math.max(V.s,minS||0.9),b=seeBox(),x=n.x*V.s+V.x,y=n.y*V.s+V.y;   // clear of the board and the panel
 if(V.s>=s*0.99&&x>b.x0+60&&x<b.x1-120&&y>b.y0&&y<b.y1)return;flyTo(n.x,n.y,s,b.x0+(b.x1-b.x0)*0.4,(b.y0+b.y1)/2);}

// ================= drawing =================
const THEMES={light:{bg:'#ffffff',link:'#cfcfcf',dot:'#3a3a3a',hole:'#ffffff',text:'#222',sub:'#8a8a8a',sel:'#c97f10',hover:'#2b6cb0',mini:'#9aa0a6',miniBox:'rgba(201,127,16,.9)',own:'#b8459f',sf:'#2a7fa8'},
 dark:{bg:'#0b0c0e',link:'#262a30',dot:'#c9ccd1',hole:'#0b0c0e',text:'#eceef1',sub:'#8b929c',sel:'#9fb8d0',hover:'#6aa8ff',mini:'#5c6570',miniBox:'rgba(232,179,74,.9)',own:'#e58ccf',sf:'#7cc6e8'}};
const PAL=['#d9822b','#3b7dd8','#2f9e6e','#a35bd6','#d6496b','#1aa3b3',null];
let TH=THEMES.light,COLOUR=store.get('atlas_colour',true),HOV=null;
function hueOf(n){return COLOUR?PAL[n.hue]:null;}
function FONT(n){if(n.kind==='root')return n.tree==='n'?17:15;if(n.kind==='move')return 15;if(n.tree==='m')return n.depth===1?14:n.depth===2?12.5:11.5;return n.kind==='family'?13:11.5;}
function big(n){return n.kind==='root'||n.kind==='move'||(n.tree==='m'&&n.depth===1);}
// one rule for paint and hit test: a name shows once its row has room; the font follows the zoom but never outgrows the row
function lab(n,s){const F=FONT(n),rowPx=ROW*s,B=big(n);
 const fs=B?Math.max(11,Math.min(F*1.25,F*s)):Math.min(F*1.25,Math.max(F*s,Math.min(F,rowPx*.78)));
 const span=(n.open&&n.kids.length?(n.kids[n.kids.length-1].y-n.kids[0].y+ROW):ROW)*s;
 const show=B?span>9||F*s>6:fs>=7.5&&rowPx>=7.5;
 const wt=B?700:(n.kind==='family'||(n.tree==='m'&&lineAt(n)))?600:400;
 return {fs,show,font:wt+' '+fs+'px '+FF};}
// next to a master move, only who the masters' results favour: White's score (a draw counts half) from 55%, Black's from 55%
function favoured(e){const sc=(e.w+e.d/2)/e.g;return sc>=0.55?'White favoured':sc<=0.45?'Black favoured':'Even';}
// Names on moves (button and N): off leaves the move tree as bare moves, without the opening names and position notes
let MOVENAMES=store.get('atlas_movenames',true);
function extraOf(n){const leafy=!n.open||!n.kids.length;let e='';if(n.join)return (MOVENAMES?'  → '+joinName(n.join):'  →')+(n.pick?' · Stockfish’s pick':'');if(n.sf)return n.ev?'  '+sfTag(n):leafy&&!n.kids.length?'  Stockfish':'';if(n.ext)return MOVENAMES?'  '+favoured(n.ext):'';
 if(MOVENAMES&&leafy&&n.tree==='m'&&lineAt(n))e+='  '+mName(n);if(!n.open&&n.kids.length&&n.kids.every(k=>k.own)){let k=0;(function walk(m){for(const x of m.kids){k++;walk(x);}})(n);e+='  +'+k;}
 else if(!n.open&&n.kids.length)e+=n.kids.some(k=>!k.ext)?'  +'+n.count+(n.mN&&!NAMED?' · '+n.mN.toLocaleString()+' master moves':''):'  +'+n.mN.toLocaleString()+' master moves';
 const st=MOVENAMES&&n.tree==='m'&&n.lines.length&&!n.kids.some(k=>!k.ext)&&stateOf(n);if(st)e+='  ('+st+')';return e;}
/* Next to the end of a named line, only what is true of that position: checkmate or a draw on the board; otherwise
   Stockfish's verdict on it (tails.json keeps it from the side to move's view; turned to White's here), and only when
   one side is at least 0.3 of a pawn ahead. Worked out once per node. */
function stateOf(n){if(n.st!==undefined)return n.st;const L=lineOf(n),S=Chess.status(posAfter(L,L.length).p);let st='';
 if(S.over)st=S.type==='mate'?'Checkmate':'Draw';
 else{const T=tailOf(L),v=T&&T.ev,wtm=L.length%2===0;
  if(typeof v==='string'){const m=+v.replace('-','').replace('M',''),us=v[0]!=='-';st=((us===wtm)?'White':'Black')+' mates in '+m;}
  else if(typeof v==='number'){const w=wtm?v:-v;if(Math.abs(w)>=30)st=(w>0?'White':'Black')+' +'+(Math.abs(w)/100).toFixed(1);}}
 return n.st=st;}
function tailOf(uci){return uci&&uci.length?TAILS[uci.join(' ')]||null:null;}
function fitText(g,t,max){if(g.measureText(t).width<=max)return t;let a=0,b=t.length;while(a<b){const m=(a+b+1)>>1;if(g.measureText(t.slice(0,m)+'…').width<=max)a=m;else b=m-1;}return a?t.slice(0,a)+'…':'';}
function pathSet(n){const s=new Set();for(let m=n;m;m=m.parent)s.add(m);return s;}
// a move that is not Stockfish's best (its 2nd or 3rd choice, or yours outside its three): its line drawn 60% see-through
const NOT_BEST=.4,notBest=k=>(k.alt||k.rank||1)>1||!!k.off;
function paint(g,v,w,h,o){const ex=!!o,s=v.s,only=o&&o.only;const X=n=>(ex?n.x:n.dx)*s+v.x,Y=n=>(ex?n.y:n.dy)*s+v.y;
 if(!ex&&document.documentElement.classList.contains('aurora'))g.clearRect(0,0,w,h);else{g.fillStyle=TH.bg;g.fillRect(0,0,w,h);}   // on screen the aurora shows through; a poster keeps its solid ground
 const SEL=tr.sel,selP=SEL?pathSet(SEL):null,hovP=HOV&&!ex?pathSet(HOV):null;
 const lw=Math.max(.6,Math.min(1.4,s*1.1)),hiLinks=[],extLinks=[],ownLinks=[],XN=!ex&&EXIT&&EXIT.node;let gate=null;const NOW=performance.now(),grown=n=>n.born==null||ex?1:Math.max(0,Math.min(1,(NOW-n.born)/450));
 g.lineWidth=lw;g.lineCap='round';
 let curCol=null;
 for(const n of tr.vis){if(!n.open||!n.kids.length||(only&&!only.has(n)))continue;const px=X(n),py=Y(n);
  for(const k of n.kids){const cx=X(k),cy=Y(k);if((py<-40&&cy<-40)||(py>h+40&&cy>h+40)||cx<-40||px>w+40)continue;
   if(k===XN)gate=[px,py,cx,cy];
   if(selP&&selP.has(k)||hovP&&hovP.has(k)){hiLinks.push([px,py,cx,cy,selP&&selP.has(k)]);continue;}
   if(k.ext||k.join){extLinks.push([px,py,cx,cy,hueOf(k)||TH.link]);continue;}
   if(k.own||k.sf){ownLinks.push([px,py,cx,cy,grown(k)*(notBest(k)?NOT_BEST:1),k.sf]);continue;}
   const col=hueOf(k)||TH.link;if(col!==curCol){if(curCol)g.stroke();g.beginPath();g.strokeStyle=col;g.globalAlpha=hueOf(k)?.5:1;curCol=col;}
   const mx=px+(cx-px)*.55;g.moveTo(px,py);g.bezierCurveTo(mx,py,px+(cx-px)*.25,cy,cx,cy);}}
 if(curCol)g.stroke();g.globalAlpha=1;
 if(extLinks.length){g.save();g.setLineDash([Math.max(2,4*s),Math.max(2,3*s)]);g.globalAlpha=.45;for(const[px,py,cx,cy,col]of extLinks){g.strokeStyle=col;g.beginPath();g.moveTo(px,py);g.bezierCurveTo(px+(cx-px)*.55,py,px+(cx-px)*.25,cy,cx,cy);g.stroke();}g.restore();}
 // your own moves: a solid line in their own colour that draws itself out from the parent as the move grows in
 if(ownLinks.length){g.save();g.strokeStyle=TH.own;g.lineWidth=Math.max(1,lw*1.3);for(const[px,py,cx,cy,a,sf]of ownLinks){if(a<=0)continue;g.strokeStyle=sf?TH.sf:TH.own;g.setLineDash(sf?[1,Math.max(3,4*s)]:[]);g.globalAlpha=.85*a;g.beginPath();g.moveTo(px,py);g.bezierCurveTo(px+(cx-px)*.55,py,px+(cx-px)*.25,cy,cx,cy);g.stroke();}g.restore();}
 g.lineWidth=Math.max(1.4,lw*1.8);for(const[px,py,cx,cy,sel]of hiLinks){g.strokeStyle=sel?TH.sel:TH.hover;g.beginPath();g.moveTo(px,py);g.bezierCurveTo(px+(cx-px)*.55,py,px+(cx-px)*.25,cy,cx,cy);g.stroke();}
 if(gate){const[px,py,cx,cy]=gate,mx=px+(cx-px)*.425,my=(py+cy)/2,hh=Math.max(4,7*s);g.save();g.lineWidth=Math.max(1.6,lw*2);g.strokeStyle=XN.sf?TH.sf:TH.own;g.beginPath();g.moveTo(mx,my-hh);g.lineTo(mx,my+hh);g.stroke();g.restore();}   // where the line left the master games
 g.textBaseline='middle';
 for(const n of tr.vis){if(only&&!only.has(n))continue;const x=X(n),y=Y(n);if(y<-30||y>h+30||x<-400||x>w+30)continue;
  const B=big(n),r=Math.max(ROW*s<5?0.8:1.6,Math.min(4.5,3*s+(B?1.5:0))),folded=!n.open&&n.kids.length,hue=n.own?TH.own:n.sf?TH.sf:hueOf(n),isSel=n===SEL,ga=n.own||n.sf?grown(n):1;
  if(ga<=0)continue;g.globalAlpha=ga;
  if(ga<1){g.beginPath();g.arc(x,y,r+2+ga*9,0,6.283);g.strokeStyle=n.sf?TH.sf:TH.own;g.lineWidth=1.5;g.globalAlpha=(1-ga)*.8;g.stroke();g.globalAlpha=ga;}   // a ring opens out as it lands
  g.beginPath();g.arc(x,y,r+(folded?1:0),0,6.283);
  if(folded){g.fillStyle=TH.hole;g.fill();g.strokeStyle=isSel?TH.sel:hue||TH.dot;g.lineWidth=1.4;g.stroke();}
  else{g.fillStyle=isSel?TH.sel:hue||TH.dot;g.fill();}
  const my=MY.on&&n.my&&n.my.g?n.my:null;   // your games: a ring in your score's colour
  if(my){g.beginPath();g.arc(x,y,r+(folded?1:0)+2.4,0,6.283);g.strokeStyle=MY_SCORE(myPct(my));g.lineWidth=Math.max(1.5,Math.min(3,r*.65));g.stroke();}
  if(n===XN){g.beginPath();g.arc(x,y,r+(folded?1:0)+(my?5:2.8),0,6.283);g.strokeStyle=n.sf?TH.sf:TH.own;g.lineWidth=Math.max(1.2,r*.45);g.stroke();}
  const L=lab(n,s);if(!L.show)continue;g.font=L.font;
  const leafy=!n.open||!n.kids.length;g.fillStyle=isSel?TH.sel:n===HOV?TH.hover:n.ext?TH.sub:TH.text;
  // a halo in the background colour keeps names readable where links run behind them
  g.strokeStyle=TH.bg;g.lineWidth=Math.max(2,L.fs*.28);g.lineJoin='round';
  // a move in the move tree sits on a small rounded chip (black on dark, white on light), so links never run through it
  const chip=(x0,w)=>{const fc=g.fillStyle,px=L.fs*.32;g.fillStyle=TH===THEMES.dark?'#000':'#fff';g.beginPath();g.roundRect(x0-px,y-L.fs*.68,w+px*2,L.fs*1.36,L.fs*.36);g.fill();g.fillStyle=fc;};
  if(leafy){g.textAlign='left';if(n.tree==='m'&&!n.ext)chip(x+r+5,g.measureText(n.name).width);g.fillText(n.name,x+r+5,y);let ox=x+r+5+g.measureText(n.name).width;const e=extraOf(n);if(e){g.font=(n.tree==='m'?'400 ':'500 ')+L.fs*(n.tree==='m'?.92:1)+'px '+FF;g.fillStyle=TH.sub;g.fillText(e,ox,y);ox+=g.measureText(e).width;}
   if(my){g.font='600 '+L.fs*.9+'px '+FF;g.fillStyle=MY_SCORE(myPct(my));g.fillText('   '+myTag(n),ox,y);}}
  else{g.textAlign='right';const tw=g.measureText(n.name).width,fc=g.fillStyle;if(n.tree==='m')chip(x-r-5-tw,tw);else{g.fillStyle=TH.bg;g.globalAlpha=.85;g.fillRect(x-r-7-tw,y-L.fs*.62,tw+4,L.fs*1.24);g.globalAlpha=1;g.fillStyle=fc;}g.fillText(n.name,x-r-5,y);
   if(my){const t=myTag(n)+'   ';g.font='600 '+L.fs*.9+'px '+FF;const w2=g.measureText(t).width;g.fillStyle=TH.bg;g.globalAlpha=.85;g.fillRect(x-r-7-tw-w2,y-L.fs*.62,w2+2,L.fs*1.24);g.globalAlpha=1;g.fillStyle=MY_SCORE(myPct(my));g.fillText(t,x-r-5-tw,y);}}
  // second line: the first move's nickname, or the name of a position inside the move tree
  const span=(leafy?ROW:(n.kids[n.kids.length-1].y-n.kids[0].y+ROW))*s;let sub='';
  if(n.kind==='move'&&n.sub)sub=n.sub;else if(MOVENAMES&&n.tree==='m'&&!leafy&&lineAt(n))sub=mName(n);
  if(sub&&L.fs>=9&&span>L.fs*2.3){const fs2=Math.max(8,L.fs*.74);g.font='500 '+fs2+'px '+FF;g.fillStyle=TH.sub;g.textAlign=leafy?'left':'right';g.lineWidth=Math.max(2,fs2*.3);
   const t=leafy?sub:fitText(g,sub,n.tree==='m'?(tr.colw[n.depth]||tr.dflt)*s-14:400);if(!leafy)g.strokeText(t,x-r-5,y+L.fs*.98);g.fillText(t,leafy?x+r+5:x-r-5,y+L.fs*.98);}}
 g.textAlign='left';g.globalAlpha=1;}

// ---- minimap: the whole open tree, with the part on screen boxed; click or drag it to travel ----
const mini=$('mini'),mg=mini.getContext('2d');let miniDirty=true,miniBase=null,MB=null;
function paintMini(){const MW=mini.clientWidth,MH=mini.clientHeight;if(!MW)return;const d=DPR;
 if(mini.width!==Math.round(MW*d)){mini.width=Math.round(MW*d);mini.height=Math.round(MH*d);miniDirty=true;}
 if(miniDirty&&!anim){miniDirty=false;let x0=0,x1=0,y0=Infinity,y1=-Infinity;for(const n of tr.vis){x1=Math.max(x1,n.x);y0=Math.min(y0,n.y);y1=Math.max(y1,n.y);}x1+=180;y0-=ROW;y1+=ROW;
  const ms=Math.min((MW-12)/(x1-x0),(MH-12)/(y1-y0));MB={x0,y0,ms,ox:(MW-(x1-x0)*ms)/2,oy:(MH-(y1-y0)*ms)/2};
  miniBase=document.createElement('canvas');miniBase.width=mini.width;miniBase.height=mini.height;const b=miniBase.getContext('2d');b.scale(d,d);b.lineWidth=.6;
  for(const n of tr.vis){if(!n.open)continue;for(const k of n.kids){b.strokeStyle=k.own?TH.own:k.sf?TH.sf:hueOf(k)||TH.mini;b.globalAlpha=.75*(notBest(k)?NOT_BEST:1);b.beginPath();b.moveTo(MB.ox+(n.x-x0)*ms,MB.oy+(n.y-y0)*ms);b.lineTo(MB.ox+(k.x-x0)*ms,MB.oy+(k.y-y0)*ms);b.stroke();}}
  const vis=tr.vis.length;$('miniWrap').classList.toggle('dim',vis<40);}
 mg.setTransform(1,0,0,1,0,0);mg.clearRect(0,0,mini.width,mini.height);if(miniBase)mg.drawImage(miniBase,0,0);if(!MB)return;
 mg.setTransform(d,0,0,d,0,0);const vx0=(-V.x)/V.s,vy0=(-V.y)/V.s,vx1=(viewW()-V.x)/V.s,vy1=(H-V.y)/V.s;
 const rx=MB.ox+(vx0-MB.x0)*MB.ms,ry=MB.oy+(vy0-MB.y0)*MB.ms,rw=Math.max(4,(vx1-vx0)*MB.ms),rh=Math.max(4,(vy1-vy0)*MB.ms);
 mg.strokeStyle=TH.miniBox;mg.lineWidth=1.5;mg.strokeRect(rx,ry,rw,rh);mg.fillStyle='rgba(201,127,16,.08)';mg.fillRect(rx,ry,rw,rh);}
function miniGo(e){if(!MB)return;const r=mini.getBoundingClientRect(),wx=(e.clientX-r.left-MB.ox)/MB.ms+MB.x0,wy=(e.clientY-r.top-MB.oy)/MB.ms+MB.y0;flight=null;CAMU=true;V.x=viewW()/2-wx*V.s;V.y=H/2-wy*V.s;hint(false);draw();}
mini.addEventListener('pointerdown',e=>{mini.setPointerCapture(e.pointerId);miniGo(e);mini.onpointermove=miniGo;});
mini.addEventListener('pointerup',()=>{mini.onpointermove=null;});

// ================= pointer, wheel, keys =================
function hit(sx,sy){const s=V.s;let best=null,bd=Infinity;
 for(const n of tr.vis){const x=n.dx*s+V.x,y=n.dy*s+V.y;if(Math.abs(y-sy)>Math.max(7,ROW*s/2))continue;
  const leafy=!n.open||!n.kids.length,L=lab(n,s);ctx.font=L.font;const w=(L.show?ctx.measureText(n.name).width+ctx.measureText(extraOf(n)).width:0);
  const x0=leafy?x-9:x-9-w,x1=leafy?x+9+w:x+9;if(sx<x0||sx>x1)continue;const d=Math.abs(y-sy);if(d<bd){bd=d;best={n,dot:Math.hypot(sx-x,sy-y)<11};}}
 return best||hitLink(sx,sy);}
// the strings: a link counts as its child's name, so it can be hovered and clicked the same way
function hitLink(sx,sy){const s=V.s,tol=6;let best=null,bd=tol;
 for(const n of tr.vis){if(!n.open||!n.kids.length)continue;const px=n.dx*s+V.x,py=n.dy*s+V.y;if(sx<px)continue;
  for(const k of n.kids){const cx=k.dx*s+V.x,cy=k.dy*s+V.y;if(sx>cx||sy<Math.min(py,cy)-tol||sy>Math.max(py,cy)+tol)continue;
   // the same curve paint() draws, sampled into short segments
   let ax=px,ay=py;for(let i=1;i<=16;i++){const t=i/16,u=1-t,bx=u*u*u*px+3*u*u*t*(px+(cx-px)*.55)+3*u*t*t*(px+(cx-px)*.25)+t*t*t*cx,by=u*u*u*py+3*u*u*t*py+3*u*t*t*cy+t*t*t*cy;
    const dx=bx-ax,dy=by-ay,l2=dx*dx+dy*dy||1,q=Math.max(0,Math.min(1,((sx-ax)*dx+(sy-ay)*dy)/l2)),d=Math.hypot(sx-(ax+q*dx),sy-(ay+q*dy));
    if(d<bd){bd=d;best={n:k,dot:false,link:true};}ax=bx;ay=by;}}}
 return best;}
const PTR=new Map();let drag=null,pinch=null,lastMouse=[0,0];
const rel=e=>{const r=cv.getBoundingClientRect();return [e.clientX-r.left,e.clientY-r.top];};
cv.addEventListener('pointerdown',e=>{cv.setPointerCapture(e.pointerId);const p=rel(e);PTR.set(e.pointerId,p);flight=null;peek(null);
 if(PTR.size===2){const[a,b]=[...PTR.values()];pinch={d:Math.hypot(a[0]-b[0],a[1]-b[1]),s0:V.s,wx:((a[0]+b[0])/2-V.x)/V.s,wy:((a[1]+b[1])/2-V.y)/V.s};drag=null;}
 else drag={x:p[0],y:p[1],vx:V.x,vy:V.y,moved:false};});
cv.addEventListener('pointermove',e=>{const p=rel(e);lastMouse=p;if(PTR.has(e.pointerId))PTR.set(e.pointerId,p);
 if(pinch&&PTR.size===2){const[a,b]=[...PTR.values()],d=Math.hypot(a[0]-b[0],a[1]-b[1]),mx=(a[0]+b[0])/2,my=(a[1]+b[1])/2;CAMU=true;V.s=Math.max(Math.min(minS(),pinch.s0),Math.min(4,pinch.s0*d/pinch.d));V.x=mx-pinch.wx*V.s;V.y=my-pinch.wy*V.s;hint(false);draw();return;}
 if(drag){const dx=p[0]-drag.x,dy=p[1]-drag.y;if(Math.abs(dx)+Math.abs(dy)>4)drag.moved=true;if(drag.moved){CAMU=true;V.x=drag.vx+dx;V.y=drag.vy+dy;cv.style.cursor='grabbing';hint(false);draw();}return;}
 const h=hit(p[0],p[1]),n=h&&h.n;if(n!==HOV){HOV=n;cv.style.cursor=n?'pointer':'grab';draw();peekSoon(n);}else if(n)movePeek();});
function endPtr(e){PTR.delete(e.pointerId);if(pinch){if(PTR.size<2)pinch=null;drag=null;return;}const d=drag;drag=null;cv.style.cursor=HOV?'pointer':'grab';
 if(!d||d.moved||e.type==='pointercancel')return;const h=hit(...rel(e));if(!h)return;const n=h.n;hint(false);
 // multiverse: the clicked move fans out into its next moves, everything behind it is one line (its dot folds it again)
 setRoute(n,!(h.dot&&ROUTE&&ROUTE.open===n));relayout(n);select(n);}
cv.addEventListener('pointerup',endPtr);cv.addEventListener('pointercancel',endPtr);
cv.addEventListener('pointerleave',()=>{if(HOV){HOV=null;draw();}peek(null);});
cv.addEventListener('dblclick',e=>{const[x,y]=rel(e);if(!hit(x,y))zoomAt(1.8,x,y);});
const wheelZoom=e=>e.ctrlKey||(!e.shiftKey&&Math.abs(e.deltaY)>=Math.abs(e.deltaX)),wheelF=e=>Math.exp(-e.deltaY*(e.deltaMode?0.05:(e.ctrlKey?0.01:0.0016)));
cv.addEventListener('wheel',e=>{e.preventDefault();peek(null);const[x,y]=rel(e);hint(false);
 if(wheelZoom(e)){zoomAt(wheelF(e),x,y);}
 else{flight=null;CAMU=true;V.x-=e.deltaX||e.deltaY;draw();}},{passive:false});
addEventListener('resize',resize);
let wasStack=null;addEventListener('resize',()=>{const s=STACK();if(wasStack!==null&&s!==wasStack)liveCam(tr.sel||tr.root);wasStack=s;});   // phone ↔ wide: the board moves, so the tree is framed again
addEventListener('keydown',e=>{if(e.target.closest('input,dialog[open]')||e.ctrlKey||e.metaKey||e.altKey)return;const S=tr.sel;
 const k=e.key;
 if(k==='+'||k==='=')zoomBy(1.3);else if(k==='-'||k==='_')zoomBy(1/1.3);else if(k==='0')fit();else if(k==='/'){e.preventDefault();$('q').focus();}
 else if(k==='?')openDlg('help');else if(k==='m'||k==='M')setMode(mode==='n'?'m':'n',true);else if(k==='r'||k==='R')randomLine();else if(k==='q'||k==='Q')quizOpen();else if(k==='d'||k==='D')dailyOpen();else if(k==='g'||k==='G')mineOpenDlg();else if((k==='f'||k==='F')&&window.SITE_REP)SITE_REP.open();
 else if(k==='c'||k==='C')$('tColour').click();
 else if(k==='n'||k==='N')$('tNames').click();
 else if(k==='['||k===',')stepBoard(-1);else if(k===']'||k==='.')stepBoard(1);
 else if(k==='b'||k==='B')liveSet(!document.body.classList.contains('lv'));
 else if(!S){if(/^Arrow|^Enter$/.test(k)){e.preventDefault();goTo(tr.root,true);}return;}   // nothing picked (after Esc): the keys start again from the root
 else if(k==='ArrowLeft'){e.preventDefault();if(S.parent)goTo(S.parent,true);}
 else if(k==='ArrowRight'){e.preventDefault();if(!S.kids.length)return;if(!S.open)toggle(S);goTo(S.kids[0],true);}
 else if(k==='ArrowUp'||k==='ArrowDown'){e.preventDefault();const list=tr.vis.filter(n=>n.depth===S.depth).sort((a,b)=>a.y-b.y),j=list.indexOf(S)+(k==='ArrowUp'?-1:1);if(list[j])goTo(list[j],true);}
 else if(k==='Enter'||k===' '){e.preventDefault();if(S.kids.length){toggle(S);select(S);}}
 else if(k==='Escape')select(null);});
function toggle(n){n.open=!n.open;relayout(n);
 // a branch that opens off the right edge slides into view
 if(n.open&&n.kids.length){const kx=n.kids[0].x*V.s+V.x;if(kx>viewW()-200){const sy=n.y*V.s+V.y;flyTo(n.x,n.y,V.s,Math.max(80,viewW()*0.28),Math.max(60,Math.min(H-60,sy)),420);}}}
function openPath(n){let ch=false;for(let m=n.parent;m;m=m.parent)if(!m.open){m.open=true;ch=true;}return ch;}
function goTo(n,soft){if(!n)return;if(n.tree!==mode)setMode(n.tree);const g=setRoute(n,true);if(openPath(n)||g)relayout();select(n);focusNode(n,soft?Math.min(V.s,1)||0.9:0.9);}

// ================= board drawing (panel, hover card, quiz) =================
// the board's look (skin.js, shared with TimeSkipChess): its pieces come in through PIECES, swapped in place when you pick another
const SKIN=window.TSC_SKIN.bind(PIECES);
const BIMG={};let pieceWait=0;function loadPieces(){for(const k in PIECES){const i=new Image();pieceWait++;i.onload=()=>{if(--pieceWait===0){drawBoard();}};i.src=PIECES[k];BIMG[k]=i;}}loadPieces();
SKIN.on(()=>{loadPieces();drawBoard();});$('tLook').onclick=()=>SKIN.open();
function posAfter(uci,k){const p=Chess.Pos.fromFEN(Chess.START);let last=null;for(let i=0;i<k&&i<uci.length;i++){const m=Chess.findMove(p,uci[i]);if(!m)break;last=uci[i];p.make(m);}return {p,last};}
/* fills: [[square,'brilliant'|...]] squares to colour under the pieces (TSC_GI.SQ, shared with TimeSkipChess). A checkmate
   gives the mated king's square the Brilliant treatment in red, with # on the loser and a crown on the winner;
   a draw (stalemate, repetition...) greys both kings' squares, with ½ on each. */
function drawPos(c,uci,k,coords,fills,flip){const x=c.getContext('2d'),S=c.width/8,{p,last}=posAfter(uci,k);
 // flip: Black at the bottom. X and Y turn a file and a row counted from the top (as White sees it) into the drawn place
 const X=f=>flip?7-f:f,Y=r=>flip?7-r:r,fsq=s=>flip?'abcdefgh'[7-(s.charCodeAt(0)-97)]+(9-+s[1]):s,sqFill=(s,col)=>{x.fillStyle=col;x.fillRect(X(s.charCodeAt(0)-97)*S,Y(8-+s[1])*S,S,S);};
 const L=SKIN.l,D=SKIN.d;SKIN.paint(x,0,0,c.width);
 if(last)for(const s of [last.slice(0,2),last.slice(2,4)])sqFill(s,'rgba(246,246,105,.55)');
 const st=Chess.status(p),mate=st.over&&st.type==='mate',draw=st.over&&!mate,KS=sq=>'abcdefgh'[sq&7]+((sq>>4)+1),loser=mate?KS(p.ksq[p.side>0?0:1]):null,kings=[KS(p.ksq[0]),KS(p.ksq[1])];
 // a fill is a square and a grade (its square colour) or a colour of its own
 for(const [s,g] of [...(fills||[]),...(mate?[[loser,'mated']]:[]),...(draw?kings.map(k=>[k,'draw']):[])]){const col=TSC_GI.SQ&&TSC_GI.SQ[g]||(/^(#|rgba?\()/.test(g)?g:null);if(col)sqFill(s,col);}
 for(let sq=0;sq<128;sq++){if(sq&0x88)continue;const v=p.b[sq];if(!v)continue;const im=BIMG[(v>0?'w':'b')+' PNBRQK'[Math.abs(v)]];if(im&&im.complete)x.drawImage(im,X(sq&7)*S,Y(7-(sq>>4))*S,S,S);}
 if(mate){badge(x,S,fsq(loser),'mated',false,false);badge(x,S,fsq(KS(p.ksq[p.side>0?1:0])),'win',false,false);}if(draw)for(const k of kings)badge(x,S,fsq(k),'draw',false,false);
 if(coords){x.font='600 '+Math.round(S*.2)+'px '+FF;x.textBaseline='alphabetic';for(let i=0;i<8;i++){x.fillStyle=i%2?L:D;x.fillText(String(flip?i+1:8-i),3,i*S+S*.24);x.fillStyle=i%2?D:L;x.fillText((flip?'hgfedcba':'abcdefgh')[i],i*S+S-S*.2,8*S-4);}}
 return p;}

// ---- hover card: hold the pointer on a name to see its position ----
let peekT=0;const pk=$('peek');
/* Hover a named move: a short quote from the person behind the name. Every name part (family and each variation) maps to
   a speaker in vendor/quotes.json: the namesake if it is a person's name, else whoever named it, else the player who
   brought the line in. Every quote is a real, sourced line of theirs (the file keeps the source); none is invented.
   The most specific name wins: in "Ruy Lopez: Closed, Breyer Defense" it is Breyer. */
const QD=window.ATLAS_QUOTES||{s:[],p:{}};
function quoteFor(name){const parts=[String(name).split(': ')[0],...String(name).split(/: |, | · /)];   // whole family first (some have a comma: "Queen's Pawn, Mengarini Attack")
 for(let i=parts.length-1;i>=0;i--){const t=parts[i].trim();for(const k of [t,t+' Opening',t+' Attack',t+' Defense',t+' Gambit']){const j=QD.p[k];if(j!=null&&QD.s[j])return [0,QD.s[j][0],QD.s[j][1]];}}
 return null;}
const qb=$('quote');
function showQuote(n){const q=n&&!n.ext&&n.kind!=='root'?quoteFor(titleOf(n)):null;if(!q){qb.classList.remove('on');return;}
 $('quoteT').textContent='“'+q[2]+'”';$('quoteW').textContent='— '+q[1];qb.classList.add('on');moveQuote();}
function moveQuote(){if(!qb.classList.contains('on'))return;const r=cv.getBoundingClientRect(),[x,y]=lastMouse,w=qb.offsetWidth,h=qb.offsetHeight;
 const px=Math.max(8,Math.min(innerWidth-w-8,x+r.left-w/2)),py=Math.max(8,y+r.top-h-18);qb.style.transform='translate('+px+'px,'+py+'px)';}
function peekSoon(n){clearTimeout(peekT);if(!n||drag){peek(null);return;}peekT=setTimeout(()=>peek(n),pk.classList.contains('on')?60:260);}
function peek(n){showQuote(n);if(!n){clearTimeout(peekT);pk.classList.remove('on');return;}const u=lineOf(n);if(!u.length&&n.kind!=='root'){pk.classList.remove('on');return;}
 drawPos($('peekB'),u,u.length,false);$('peekT').textContent=titleOf(n);
 $('peekM').textContent=u.length?numbered(n.tree==='m'?sanOf(n):(n.lines[0]?n.lines[0].san:posSan(u))):'';
 $('peekC').textContent=(n.lo?(n.lo===n.hi?n.lo:n.lo+'–'+n.hi)+' · ':'')+n.count.toLocaleString()+(n.count===1?' line':' lines');
 pk.classList.add('on');movePeek();}
function movePeek(){moveQuote();if(!pk.classList.contains('on'))return;const r=cv.getBoundingClientRect(),[x,y]=lastMouse,w=pk.offsetWidth,h=pk.offsetHeight;
 let px=x+r.left+18,py=y+r.top+16;if(px+w>innerWidth-8)px=x+r.left-w-18;if(py+h>innerHeight-8)py=innerHeight-h-8;pk.style.transform='translate('+px+'px,'+py+'px)';}
function posSan(u){const p=Chess.Pos.fromFEN(Chess.START),o=[];for(const x of u){const m=Chess.findMove(p,x);if(!m)break;o.push(Chess.san(p,m));p.make(m);}return o;}

// ================= inspect panel =================
let BL=null,BK=0;
function select(n,keep){if(n&&n.join){livePlay(n.u);return;}if(n&&n.alt&&n.choJ!=null){BK=n.choJ;livePlay(n.u);return;}/* Stockfish's other choice: played from where it branches */const was0=tr.sel;tr.sel=n;EXIT=exitOf(n);draw();const p=$('panel');if(!n){p.classList.remove('on');setHash(null);miniDirty=true;return;}const was=p.classList.contains('on');if(keep&&!was&&STACK()){setHash(n);return;}   // a phone, board on top: moves on the board leave the panel closed, so the tree keeps the room under the board; a tap on a name opens it
 p.classList.add('on');if(!was)miniDirty=true;
 const crumbs=[];for(let m=n;m;m=m.parent)crumbs.unshift(m);
 // a long path: the start, the last name on it and the last two moves (one line); … shows the rest
 const cn=crumbs.length,an=namedAbove(n),C=$('crumbs');if(n!==was0)C.classList.remove('all');
 C.innerHTML=crumbs.map((m,i)=>'<span class="c'+(cn>7&&i>0&&i<cn-2&&m!==an?' mid':'')+'">'+(i?'<i>›</i>':'')+'<button type="button" data-goto="'+m.id+'">'+esc(m.tree==='m'&&lineAt(m)&&m.kind!=='root'?mName(m):m.name)+'</button></span>'+(cn>7&&i===0?'<button type="button" class="more" title="Show the whole path">…</button>':'')).join('');
 $('pTitle').textContent=panelTitle(n);$('pTitle').title=n.tree==='m'&&n.kind!=='root'?numbered(sanOf(n)):'';
 {const q=!n.ext&&n.kind!=='root'?quoteFor(titleOf(n)):null,pq=$('pQuote');pq.hidden=!q;if(q){pq.firstChild.textContent='“'+q[2]+'”';pq.lastChild.textContent='— '+q[1];}}
 const sfPick=!!(n.sf&&TB),ecos=n.tree==='m'&&!n.lines.length&&lineAt(n)?lineAt(n).eco:n.lo?(n.lo===n.hi?n.lo:n.lo+'–'+n.hi):'';if(sfPick)BK=uciOf(n).length;else if(!keep||!BL){BL=lineOf(n);BK=BL.length;}
 let inside='';if(n.tree==='m'&&!lineAt(n)&&n.kind!=='root'){const a=namedAbove(n);inside=a?'<span>inside '+esc(family(lineAt(a).name))+'</span>':'';}
 $('pMeta').innerHTML=(ecos?'<span class="eco">'+esc(ecos)+'</span>':'')+(n.kind==='move'&&n.sub?'<span>'+esc(n.sub)+' Opening</span>':'')+inside+
  (n.ext?'<span>Masters: '+n.ext.g.toLocaleString()+' games':n.own?'<span class="own">Your move':n.sf?'<span class="sf">Stockfish':'<span>'+(n.count===1?'1 named line':n.count.toLocaleString()+' named lines'))+(n.kids.length?' · '+n.kids.length+' branch'+(n.kids.length>1?'es':''):'')+'</span>'+
  (BL.length?'<span>'+Math.ceil(BL.length/2)+(BL.length>2?' moves':' move')+'</span>':'')+
  (!n.ext&&mstat(n)?'<span>Masters: '+mstat(n).g.toLocaleString()+' games</span>':'');
 let mv='';
 if(n.lines.length){mv='<h3>'+(n.lines.length>1?n.lines.length+' lines with this name':'The line')+'</h3><ol class="lines">'+n.lines.map((x,i)=>'<li'+(i?'':' class="on"')+' data-line="'+i+'" tabindex="0"><b>'+esc(numbered(x.san))+'</b>'+(n.lines.length>1||n.tree==='m'?'<small>'+esc(x.eco+' · '+x.name)+'</small>':'')+'</li>').join('')+'</ol>';}
 else if(n.tree==='n'&&n.shared&&n.shared.length&&n.kind!=='move')mv='<p class="note">No line carries the name '+esc(n.name)+' on its own. Every line under '+esc(n.name)+' starts <b>'+esc(numbered(posSan(n.shared)))+'</b>.</p>';
 else if(n.kind==='root')mv='<p class="note">'+LINES.length.toLocaleString()+' named lines in '+FAMS+' openings'+(n.tree==='n'?', each opening under the first move of the opening’s main line (a few lines of an opening start another way and reach the opening by transposition).':', as one move tree'+(EXT_N?(NAMED?'. The move you are on also shows what masters played next (dashed), from '+EXT_N.toLocaleString()+' master moves.':', with '+EXT_N.toLocaleString()+' more moves from master games (dashed).'):'.'))+' Search above, click any name, or press <b>R</b> for a random line.</p>';
 else if(n.ext)mv='<p class="note">Past the named lines: masters reached the position after '+esc(n.name)+' in <b>'+n.ext.g.toLocaleString()+'</b> games. '+wdl(n.ext)+'. From Lichess’s masters database (over-the-board games between strong players); the dashed branches are the moves masters played most.</p>';
 else if(n.sf)mv='<p class="note">Stockfish’s line from the end of the named line: Stockfish’s best move for each side in turn. Stockfish’s line stays in the tree while you follow the line; play your own move on the board to branch off Stockfish’s line.</p>';
 else if(n.own)mv='<p class="note">Your own move: no named line or master game plays '+esc(n.name)+'. You played '+esc(n.name)+' on the board, so '+esc(n.name)+' stays in the tree on this device.</p><button type="button" class="pbtn" id="pOwnLog">New moves list</button> <button type="button" class="pbtn" id="pOwnDel">Remove '+(n.kids.length?'this move and what follows':'this move')+'</button>';
 else if(n.tree==='m')mv='<p class="note">No named line ends at '+esc(n.name)+': '+esc(n.name)+' is a move on the way to '+n.count+' named line'+(n.count>1?'s':'')+'.</p>';
 const st=n.tree==='m'&&n.kind!=='root'&&!!n.u;   // a move: its story (story.js) says where it came from, what it does and what comes next
 if(st){const bt=n.own?'<p class="note">Your own move: you played '+esc(n.name)+' on the board, so '+esc(n.name)+' stays in the tree on this device.</p>'+mv.slice(mv.indexOf('<button')):'';mv=(n.lines.length?mv:'')+'<div id="pStory"></div>'+bt;}
 if(st&&EXIT)mv=exitNote(n,EXIT)+mv;
 {const ms=!st&&!n.ext&&mstat(n),lu=lineOf(n);if(ms)mv+='<p class="note">Masters played '+esc(numbered(posSan(lu).slice(-1),lu.length-1))+' here in <b>'+ms.g.toLocaleString()+'</b> games: '+wdl(ms)+'.</p>';}
 $('pMoves').innerHTML=mv;if(st)storyRender(n);{const d=$('pOwnDel');if(d)d.onclick=()=>ownDrop(n);const g=$('pOwnLog');if(g)g.onclick=()=>TSC_NEWMOVES.open();}
 renderPuz(n);renderGames(n);
 $('pKids').innerHTML=n.kids.length?'<h3>'+(n.tree==='m'?'Next moves':'Branches')+'</h3><ul>'+n.kids.map(k=>'<li><button type="button" data-goto="'+k.id+'">'+esc(k.name)+(k.join?' <i>→ '+esc(joinName(k.join))+'</i>':k.tree==='m'&&lineAt(k)?' <i>'+esc(mName(k))+'</i>':'')+'</button><small>'+(k.join?(g=>g?g.toLocaleString()+' games · another order':'another order')(joinGames(k)):k.ext?k.ext.g.toLocaleString()+' games':k.own?'yours':k.sf?'Stockfish':k.count)+'</small></li>').join('')+'</ul>':'';
 $('pFold').hidden=!baseKids(n).length;$('pFold').textContent=n.open&&n.kids.length?'Fold branch':'Unfold branch';
 $('pSwap').textContent=n.tree==='n'?'Show in move tree':'Show in name tree';$('pSwap').hidden=n.kind==='root';
 $('pTsc').hidden=$('pCopy').hidden=$('pRep').hidden=!BL.length;
 if(!keep&&!sfPick)TB=null;renderTail(keep||sfPick?(TB||lineOf(n)):BL);renderTrans();drawBoard();setHash(n);mineRender(n);}
/* ---------- a move's story (TimeSkipChess's story.js, shared) ----------
   The facts it tells, all from data the page already has: the named lines, the master games at every position of the
   tree (the moves in it and, from ChessAtlas.masters.js, the ones it leaves out), and Stockfish before and after the move,
   searched here for the move you are looking at only. */
// master games at a tree position: {tot, capped, list:[[uci, games, w, d, b], ...]}; null with no data; undefined until the
// file is in. capped: Lichess listed its limit of 30 moves there, so tot is a lower bound
function mfacts(X){if(!X)return null;if(!MLOADED)return undefined;const r=X.mr;if(!r)return null;const list=[];
 for(const k of X.allKids){if(k.join)continue;
  if(k.ext)list.push([k.u,k.ext.g,k.ext.w,k.ext.d,k.ext.b]);
  else if(!k.own&&!k.sf&&MNAMED){const x=MNAMED[uciOf(k).join(' ')];if(x)list.push([k.u,x[0]+x[1]+x[2],x[0],x[1],x[2]]);}}
 for(let i=1;i+3<r.length;i+=4)list.push([r[i],r[i+1]+r[i+2]+r[i+3],r[i+1],r[i+2],r[i+3]]);
 return {tot:Math.abs(r[0]),capped:r[0]<0,list};}
// the nearest named lines ahead of a move on the way to them: up to two names, the shortest first
function storyNext(n){const o=[];let lv=[n];for(let d=0;d<30&&lv.length&&o.length<2;d++){const nx=[];for(const m of lv)for(const k of m.allKids||[]){if(k.join||k.ext||k.own||k.sf)continue;if(k.lines.length){for(const L of k.lines)if(o.length<2&&!o.includes(L.name))o.push(L.name);}else nx.push(k);}lv=nx;}return o;}
const STORY={q:new Set(),none:new Set(),want:new Set(),ask:false,same:false};   // same: you opened the 'Same as the move before' fold (it stays open as you play)   // ask: you asked for Stockfish inside the named lines   // q: searches asked for; none: positions Stockfish had nothing for; want: the ones the move on show needs
// what a move's story is told from (story.js): its moves, the last named line on the way, the master games along the road
function roadOf(nodes,k){const road=[];for(let i=0;i<k;i++){const F=mfacts(nodes[i]),x=F&&F.list.find(y=>y[0]===nodes[i+1].u);
  road.push(F?{tot:F.tot,capped:F.capped,g:x?x[1]:0,book:!!x&&TSC_GRADE.masterBookOf(F.list.map(y=>[y[0],y[1]]),x[0])>0,list:F.list}:null);}return road;}
function storyFacts(m){const nodes=[];for(let x=m;x;x=x.parent)nodes.unshift(x);const u=nodes.slice(1).map(x=>x.u),k=u.length-1,road=roadOf(nodes,k);
 let at=0,name='';for(let i=nodes.length-1;i>0;i--)if(lineAt(nodes[i])){at=i;name=lineAt(nodes[i]).name;break;}
 return {uci:u,named:{name,at,ahead:Math.max(0,m.count-m.lines.length),next:m.lines.length?[]:storyNext(m)},road,here:mfacts(m.parent),next:mfacts(m)};}
/* Where your line left theory: the first move, from your first own (or Stockfish) move on, that no master game played or
   that has no master data before it (the same walk as the story's). One of your own copies of a rare master move is
   still in the master games, so it is not the exit. Marked on the tree and named at the top of the panel. */
function exitOf(n){if(!MLOADED||!n||!(n.own||n.sf))return null;const nodes=[];for(let m=n;m;m=m.parent)nodes.unshift(m);const K=nodes.length-1,road=roadOf(nodes,K);
 let j=nodes.findIndex(m=>m.own||m.sf)-1;if(j<0)return null;while(j<K&&road[j]&&road[j].g>0)j++;if(j>=K)return null;   // every move so far is still in some master games
 return {node:nodes[j+1],r:road[j],u:uciOf(nodes[j])};}
function exitNote(n,E){if(!E)return '';const mvS=u=>esc(numbered(posSan(E.u.concat(u)).slice(-1),E.u.length)),at='<button type="button" class="lk" data-goto="'+E.node.id+'">'+mvS(E.node.u)+'</button>',r=E.r;
 if(E.node!==n)return '<p class="note left">Past the master games since '+at+'.</p>';   // further on: one line back to it
 const who=E.node.own?'You':'Stockfish’s line';
 if(r&&r.tot){const L=r.list.slice().sort((a,b)=>b[1]-a[1]).slice(0,3);
  return '<p class="note left"><b class="t">'+who+' left the master games here.</b> '+(r.capped?mvS(E.node.u)+' is not among the 30 moves that masters played most here (at least '+r.tot.toLocaleString()+' games)':'None of the '+r.tot.toLocaleString()+' master games that reached the position played '+mvS(E.node.u))+'. Masters played '+L.map(x=>'<b>'+mvS(x[0])+'</b> ('+x[1].toLocaleString()+')').join(', ')+'.</p>';}
 return '<p class="note left"><b class="t">'+who+' left the master games here.</b> Chess Atlas has no master games past the move before, so Chess Atlas can’t say what masters played instead.</p>';}
function storyRender(n){const el=$('pStory');if(!el||tr.sel!==n)return;
 const f=storyFacts(n),u=f.uci,k=u.length-1;
 // Stockfish before and after the move: from its cache, else asked for while this move is still the one shown
 // a search waiting in line runs only if the move on show still needs it when its turn comes; when one ends, the move on
 // show is told again (it may need the same position: one move's after is the next move's before)
 // Inside the named lines the engine is not loaded unless asked for (the page stays light while you browse them);
 // past them, or once it is in, it is asked straight away.
 const over=Chess.status(posAfter(u,u.length).p).over,eng=!!window.ATLAS_ENGINE_SRC&&!SFL.fail&&(!!window.ATLAS_SF_SRC||!!SFL.load||STORY.ask||n.ext||n.own||n.sf),again=()=>{if(tr.sel&&$('pStory'))storyRender(tr.sel);};
 STORY.want=new Set();
 const look=(line,need,quick)=>{const key=line.join(' '),r=SFL.cache.get(key),pt=quick?SFL.part.get(key):null;if(r||!need||!eng||STORY.none.has(key))return {r:r||null,wait:false};
   STORY.want.add(key);
   if(!STORY.q.has(key)){STORY.q.add(key);sfSearch(line,()=>STORY.want.has(key)).then(x=>{STORY.q.delete(key);if(!x&&STORY.want.has(key)&&!SFL.cut.has(key))STORY.none.add(key);again();if(BL)choFetch(choSpan());},()=>{STORY.q.delete(key);again();});}
   return {r:pt||null,wait:true};},
  B=look(u.slice(0,k),true,false),A=look(u,!over,true);
 sfNudge();
 // the move before's story, to fold what it already said: from the cache only (no searches), and with Stockfish only where this one has it, like with like
 const p=n.parent,pf=p&&p.parent&&p.u?storyFacts(p):null;if(pf){const c=x=>SFL.cache.get(x.join(' '))||null;pf.before=B.r?c(pf.uci.slice(0,-1)):null;pf.after=A.r?c(pf.uci):null;}
 let html='';try{html=TSC_STORY.tell(Object.assign(f,{before:B.r,after:A.r,pendingBefore:B.wait,pendingAfter:A.wait,engine:'Stockfish 19 lite, '+(SF_MS/1000)+' s a position',prev:pf}));}catch(e){html='';}
 const offer=!eng&&!!window.ATLAS_ENGINE_SRC&&!SFL.fail&&!B.r;
 el.innerHTML=html+(offer?'<button type="button" class="pbtn" id="pStorySF">Ask Stockfish about this move</button>':'');
 if(offer)$('pStorySF').onclick=()=>{STORY.ask=true;storyRender(n);};
 {const d=el.querySelector('details.same');if(d){d.open=STORY.same;d.ontoggle=()=>{STORY.same=d.open;};}}}
/* ---------- after the name runs out: Stockfish plays on to the end ---------- */
let TB=null;   // the named line whose continuation is on the board (BL then runs on into the continuation)
const ENDS={mate:'checkmate',stalemate:'stalemate, a draw',repetition:'a draw by threefold repetition',fifty:'a draw by the 50-move rule',insufficient:'a draw, with too little material left to mate',cap:'no end in sight (stopped)',engine:'stopped'};
function evText(v,ply){if(v==null)return '';if(typeof v==='string'){const n=v.replace('-M','').replace('M','');return (v[0]==='-'?'Black':'White')+' mates in '+n;}return (v>0?'+':v<0?'−':'')+Math.abs(v/100).toFixed(2);}
/* Where Lichess's own deeper analysis (its cloud evaluations, depth 25+) grades a move of this line lower than Stockfish
   did here, both verdicts show: the move, and under it Lichess's grade and the move it prefers. Where they agree, only
   the move's own grade shows. alt[i]: [Lichess's move, its grade for ours, its score for its move, for ours or null, depth] */
const GRADE={excellent:'Excellent',good:'Good',inaccuracy:'Inaccuracy',mistake:'Mistake',blunder:'Blunder'};
function altOf(T,i){const a=T.alt&&T.alt[i];if(!a)return '';const [san,cls,sb,so,d]=a;
 const tip='Lichess’s cloud analysis (depth '+d+') prefers '+san+' ('+sb+'). This move: '+(so?so:'not among its top lines')+', so Lichess calls it '+GRADE[cls]+'. Stockfish here chose it as best.';
 return '<span class="lalt" title="'+esc(tip)+'">'+TSC_GI.svg(cls)+'Lichess: '+GRADE[cls]+' · '+esc(san)+'</span>';}
// Puzzles from this opening: the Lichess puzzle database tags each puzzle with its game's opening, by family and first
// variation; TimeSkipChess plays them (#puzzles=<name>).
const PUZN=window.ATLAS_PUZN||{};
function puzTags(name){const t=x=>x.normalize('NFKD').replace(/[̀-ͯ]/g,'').replace(/[:,]/g,'').replace(/[^A-Za-z0-9 -]/g,'').trim().replace(/ +/g,'_');
 const fam=name.split(':')[0].trim(),v=name.includes(':')?fam+': '+name.split(':')[1].split(',')[0].trim():null;return (v?[[t(v),v]]:[]).concat([[t(fam),fam]]);}
function renderPuz(n){const el=$('pPuz'),f=n.full,a=!lineAt(n)&&n.tree==='m'?namedAbove(n):null,
  name=n.kind==='root'||n.ext?'':lineAt(n)?lineAt(n).name:a?lineAt(a).name:f&&f.length?f[0]+(f.length>1?': '+f.slice(1).join(', '):''):'';
 const hit=name&&(puzTags(name).find(([t])=>PUZN[t]&&PUZN[t][0]>=6)||puzTags(name).find(([t])=>PUZN[t]));
 if(!hit){el.innerHTML='';return;}const [k,tot]=PUZN[hit[0]];
 el.innerHTML='<p class="note"><span><b>'+k+' puzzles</b> from Lichess games that began with the '+esc(hit[1])+(tot>k?' (the best of '+tot.toLocaleString()+')':'')+', easy to hard.</span><a class="pbtn" href="https://timeskipchess.github.io/#puzzles='+encodeURIComponent(name)+'" target="_blank" rel="noopener">Solve them in TimeSkipChess</a></p>';}
function renderTail(line){const T=tailOf(line),el=$('pTail');if(!T){el.innerHTML='';return;}
 const tail=T.t?T.t.split(' '):[],san=posSan(line.concat(tail)).slice(line.length),last=line.length+tail.length,moveNo=Math.ceil(last/2);
 const nb=Object.values(T.m).filter(x=>x==='b').length,ng=Object.values(T.m).filter(x=>x==='g').length;
 const how=T.end==='mate'?'checkmate: '+(T.r==='1-0'?'White':'Black')+' wins':ENDS[T.end]||T.end;
 let h='<h3>Stockfish plays on</h3>';
 if(!tail.length){el.innerHTML=h+'<p class="note">The line already ends the game: <b>'+esc(how)+'</b>.</p>';return;}
 h+='<p class="tsum">Best play for both sides from the end of the line: <b>'+Math.ceil(tail.length/2)+' more moves</b>. The game ends on move '+moveNo+' in <b>'+esc(how)+'</b>.'+(T.ev!=null?' Where the line ends, Stockfish rates the position <b>'+esc(evText(T.ev))+'</b>.':'')+'</p>';
 if(T.tb!=null){const k=line.length+T.tb;h+='<p class="tbn"><b>Perfect from move '+(Math.floor(k/2)+1)+(k%2?'…':'')+'.</b> Once 7 pieces or fewer are left, every move comes from the endgame tablebases, which have solved those positions completely.</p>';}
 const na=T.alt?Object.keys(T.alt).length:0;
 if(nb||ng||na)h+='<p class="tkeys">'+(nb?'<span><i class="gb b">!!</i>'+nb+' Brilliant</span>':'')+(ng?'<span><i class="gb g">!</i>'+ng+' Great</span>':'')+(na?'<span title="Lichess’s deeper cloud analysis grades '+(na===1?'this move':'these moves')+' lower and prefers another; both verdicts are shown under the move">'+TSC_GI.svg('inaccuracy')+na+' Lichess differs</span>':'')+'</p>';
 h+='<button type="button" class="pbtn" id="tPlay">Play it on the board</button><ol class="tmoves">'+san.map((s,i)=>{const k=line.length+i,mk=T.m[i];return (k%2===0||i===0?'<li class="tn">'+(Math.floor(k/2)+1)+(k%2?'…':'.')+'</li>':'')+'<li'+(i===0&&k%2||i===T.tb?' class="'+[i===0&&k%2?'c3':'',i===T.tb?'tbs':''].join(' ').trim()+'"':'')+(i===T.tb?' title="Tablebase play from here"':'')+'><button type="button" data-tk="'+(k+1)+'"'+(mk?' class="m'+mk+'" title="'+(mk==='b'?'Brilliant: a sacrifice that holds up':'Great: the only strong move')+'"':'')+'>'+esc(s)+(mk?'<i class="gb '+mk+'">'+(mk==='b'?'!!':'!')+'</i>':'')+'</button>'+altOf(T,i)+'</li>';}).join('')+'</ol>';
 h+='<p class="note">Stockfish’s best move for each side in turn (the same search for every move), until the game ends by the rules. Brilliant and Great are graded as on TimeSkipChess.</p>';
 el.innerHTML=h;el.dataset.line=line.join(' ');}
function tailPlay(k){SFL.skip=null;const line=$('pTail').dataset.line.split(' '),T=tailOf(line);if(!T)return;TB=line;BL=line.concat(T.t.split(' '));BK=k==null?line.length:k;drawBoard();follow(true);}
function tailMark(){const el=$('pTail');if(!el)return;el.querySelectorAll('[data-tk]').forEach(b=>b.classList.toggle('on',!!TB&&+b.dataset.tk===BK));const on=el.querySelector('[data-tk].on');if(on){const ol=on.closest('ol'),r=on.getBoundingClientRect(),o=ol.getBoundingClientRect();if(r.top<o.top||r.bottom>o.bottom)ol.scrollTop+=r.top-o.top-o.height/2;}const pl=$('tPlay');if(pl)pl.textContent=!TB?'Play it on the board':BK>TB.length?'Back to the named line':'Hide Stockfish’s line';}

// other move orders that reach the same position
function renderTrans(){const n=tr.sel;let html='';const end=BL&&BL.length?mnodeAt(BL):null;
 if(end&&end.key){const others=(KEYS.get(end.key)||[]).filter(m=>m!==end&&(!NAMED||!m.ext));
  if(others.length)html='<h3>Same position, other move order'+(others.length>1?'s':'')+'</h3><ul>'+others.slice(0,8).map(m=>'<li><button type="button" data-goto="'+m.id+'" data-keep="1"><b>'+esc(numbered(sanOf(m)))+'</b>'+(m.lines.length?'<i>'+esc(m.lines[0].name)+'</i>':'')+'</button></li>').join('')+'</ul>'+(others.length>8?'<p class="note">and '+(others.length-8)+' more</p>':'');}
 $('pTrans').innerHTML=html;}
/* Grades on the board: the move just played and the opponent's move before it, each with its badge on the square it
   went to (as TimeSkipChess and Chess.com show them). A named line's moves are Book; in Stockfish's continuation every move
   is its best (Brilliant or Great where marked), and where Lichess's deeper analysis grades it lower, a second, smaller
   badge shows Lichess's grade beside it. Master moves past the named lines are Book too; a move off the tree has no grade. */
const GB={win:'Checkmate',book:'Book',brilliant:'Brilliant',great:'Great',best:'Best',excellent:'Excellent',good:'Good',inaccuracy:'Inaccuracy',mistake:'Mistake',blunder:'Blunder'};
function gradeAt(j){if(j<0||!BL||j>=BL.length)return null;
 // a move that checkmates is graded Checkmate, above Book (its crown and # are on the kings already)
 const book=()=>{const st=Chess.status(posAfter(BL,j+1).p);return st.over&&st.type==='mate'?{g:'win'}:{g:'book'};};
 if(TB&&(j>=TB.length||!sfIsLive())){if(j<TB.length)return book();if(sfIsLive())return {g:'best'};const T=tailOf(TB),i=j-TB.length;if(!T)return null;const mk=T.m[i],a=T.alt&&T.alt[i];
  return {g:mk==='b'?'brilliant':mk==='g'?'great':'best',l:a?a[1]:null,ls:a?a[0]:null};}
 const P=placeOf(BL,j+1);if(P.out!=null||P.n.own)return null;
 if(P.n.ext&&P.n.parent&&P.n.parent.mb&&!TSC_GRADE.masterBookOf(P.n.parent.mb,P.n.u))return null;
 return book();}   // named lines are Book, and master moves by the shared rule (20+ games and 5%+ of the position's, as TimeSkipChess grades); your own moves, rare master moves and a move off the tree have no grade
function badge(x,S,sq,g,left,small){const f=sq.charCodeAt(0)-97,r=8-+sq[1],R=S*(small?.15:.2);
 const cx=left?f*S+R+S*.02:f*S+S-R-S*.02-(small?S*.42:0),cy=r*S+R+S*.02;
 x.beginPath();x.arc(cx,cy,R+S*.02,0,7);x.fillStyle='#fff';x.fill();TSC_GI.draw(x,g,cx,cy,R);}
function boardGrades(c){const x=c.getContext('2d'),S=c.width/8,out=[];
 for(const j of [BK-2,BK-1]){const G=gradeAt(j);if(!G)continue;if(G.g==='win'){out.push([j,G]);continue;}const to=BL[j].slice(2,4),mine=j===BK-1,clash=!mine&&BK>0&&BL[BK-1].slice(2,4)===to;
  x.globalAlpha=mine?1:.8;badge(x,S,to,G.g,clash,false);if(G.l)badge(x,S,to,G.l,clash,true);x.globalAlpha=1;out.push([j,G]);}
 return out;}
function gradeText(j,G){const san=posSan(BL.slice(0,j+1))[j];return numbered([san],j)+' '+GB[G.g]+(G.l?' (Lichess: '+GB[G.l]+', prefers '+G.ls+')':'');}
/* Move sounds, the same soft tones as TimeSkipChess: a move, a capture lower, a check higher, a finished game a chord.
   One step on or back along the board's line plays the move stepped over; a jump (a new line, Start, End) is quiet. */
const SND={on:store.get('atlas_sound',true),ac:null,at:null};
function tone(freqs,dur){if(!SND.on)return;try{const ac=SND.ac||(SND.ac=new (window.AudioContext||window.webkitAudioContext)());let t=ac.currentTime;
 for(const f of freqs){const o=ac.createOscillator(),g=ac.createGain();o.type='sine';o.frequency.value=f;g.gain.setValueAtTime(.05,t);g.gain.exponentialRampToValueAtTime(.0001,t+dur);o.connect(g).connect(ac.destination);o.start(t);o.stop(t+dur);t+=dur*.9;}}catch(e){}}
function moveSound(){const was=SND.at,now=BL?{u:BL.slice(0,BK).join(' '),k:BK}:null;SND.at=now;if(!was||!now||Math.abs(now.k-was.k)!==1)return;
 const long=now.k>was.k?now:was;if(!long.u.startsWith(now.k>was.k?was.u:now.u))return;   // one step along the same line
 const line=long.u.split(' '),u=line[line.length-1],{p}=posAfter(line,line.length-1),m=Chess.findMove(p,u);if(!m)return;   // the move stepped over, from the longer of the two places (the board's line may have changed)
 const cap=!!p.b[(m>>7)&127]||(Math.abs(p.b[m&127])===1&&(u[0]!==u[2]));
 p.make(m);const st=Chess.status(p);if(now.k>was.k&&st.over)tone([523,659,784,1047],.12);else if(now.k>was.k&&p.inCheck())tone([880,1175],.07);else tone([cap?220:440],.06);}
function soundShow(){$('lvSnd').setAttribute('aria-pressed',String(SND.on));$('lvSnd').title=SND.on?'Move sounds: on (click to mute)':'Move sounds: off (click to turn on)';}
$('lvSnd').onclick=()=>{SND.on=!SND.on;store.set('atlas_sound',SND.on);soundShow();tone([660],.06);};soundShow();
function drawBoard(){moveSound();sfSync();choSync();joinSync();setTimeout(sfPredict);const c=$('board');if(!BL){c.getContext('2d').clearRect(0,0,c.width,c.height);return;}drawPos(c,BL,BK,true,[BK-2,BK-1].map(j=>[j,gradeAt(j)]).filter(([j,G])=>G&&G.g==='brilliant').map(([j])=>[BL[j].slice(2,4),'brilliant']));tailMark();
 liveOverlay(c);const gs=boardGrades(c);liveInfo();$('bGrades').innerHTML=gs.slice().reverse().map(([j,G],n)=>'<span'+(n?' class="prev"':'')+'>'+TSC_GI.svg(G.g)+esc(gradeText(j,G))+'</span>').join('');
 const san=posSan(BL);$('bStep').textContent=BK?numbered(san.slice(BK-1,BK),BK-1):'Start';$('bPrev').disabled=$('bStart').disabled=BK<=0;$('bNext').disabled=$('bEnd').disabled=BK>=BL.length;
 $('pTsc').href='https://timeskipchess.github.io/#line='+(BK?BL.slice(0,BK):BL).join('.');}   // the line up to the move shown (all of it at the start)
function stepBoard(d){if(!BL)return;BK=Math.max(0,Math.min(BL.length,BK+d));LV.sel=null;drawBoard();follow(true);}
$('bPrev').onclick=()=>stepBoard(-1);$('bNext').onclick=()=>stepBoard(1);$('bStart').onclick=()=>stepBoard(-1e9);$('bEnd').onclick=()=>stepBoard(1e9);
$('panel').addEventListener('click',e=>{const tk=e.target.closest('[data-tk]');if(tk){tailPlay(+tk.dataset.tk);return;}
 if(e.target.id==='tPlay'){if(TB){BL=TB;TB=null;BK=BL.length;SFL.skip=BL.join(' ');drawBoard();follow(true);}else tailPlay();return;}
 if(e.target.closest('#crumbs .more')){$('crumbs').classList.add('all');return;}
 const g=e.target.closest('[data-goto]');if(g){const t=NODES[+g.dataset.goto];goTo(g.dataset.keep&&mode==='n'&&t.lines.length?t.lines[0].nnode:t);return;}
 const li=e.target.closest('[data-line]');if(li&&tr.sel){BL=tr.sel.lines[+li.dataset.line].uci;BK=BL.length;TB=null;renderTail(BL);$('pMoves').querySelectorAll('li').forEach(x=>x.classList.toggle('on',x===li));renderTrans();drawBoard();}});
$('panel').addEventListener('keydown',e=>{if(e.key==='Enter'&&e.target.matches('[data-line]'))e.target.click();});
$('pFold').onclick=()=>{const S=tr.sel;if(!S||!baseKids(S).length)return;if(ROUTE){setRoute(S,ROUTE.open!==S);relayout(S);select(S,true);return;}toggle(S);select(S);};
$('pSwap').onclick=()=>{if(tr.sel)setMode(mode==='n'?'m':'n',true);};
$('pCopy').onclick=()=>{if(!BL||!BL.length)return;const t=numbered(posSan(BL));copyText(t).then(ok=>toast(ok?'Moves copied: '+t:'Copy is blocked here. The moves: '+t));};
$('pPoster').onclick=()=>poster(tr.sel&&tr.sel.kids.length&&tr.sel.open?tr.sel:null);
$('pClose').onclick=()=>select(null);
// ================= the live board =================
/* The board sits left of the tree and can be played on: click or drag a piece. Every move (and every step back or
   forward) moves the tree to that position: the same move order, else another one that reaches it (a transposition),
   else the last place that was still on the named lines. Arrows and the list under the board are the named moves from
   the position shown. A named line has no promotions, so a pawn reaching the last rank becomes a queen. */
const LV={sel:null,drag:null};
function liveSet(on){document.body.classList.toggle('lv',on);store.set('atlas_live',on);draw();}
document.body.classList.toggle('lv',store.get('atlas_live',true));
// the board is part of the tree: it sits left of the root and moves with it, at a size set by the window (see liveK)
const LVW0=330,LVX=14,LVWK='atlas_board_w';let LVW=LVW0,LVU=store.get(LVWK,null);   // LVW: the panel's width now (its board fills it); LVU: the width you dragged it to
const liveShown=()=>document.body.classList.contains('lv'),LVEL=$('live');
const liveH=()=>LVEL.offsetHeight||520,LVUL=()=>$('lvNext').querySelector('ul');
/* The board's size follows the window, not the zoom: the same size at any zoom (no tiny board over a big tree). It sits
   just left of the root's name, so it moves with the tree when you pan sideways (and waits at the left edge once the
   root is off to the left); up and down it stays on screen (the
   tree can be far taller than the window), clear of the toolbar and the minimap. The move list under it scrolls. */
// a narrow phone has no room for the board beside the tree: the board sits on top, the tree gets the full width under it
const STACK=()=>innerWidth<=600&&liveShown();
function stackBox(){const c=cv.getBoundingClientRect(),b=LVEL.getBoundingClientRect(),pn=$('panel'),bot=(pn.classList.contains('on')?innerHeight-14-pn.offsetHeight:innerHeight)-c.top-8;return {y0:b.bottom-c.top+10,y1:Math.max(b.bottom-c.top+60,bot)};}
const liveK=()=>STACK()?stackK():Math.max(0.55,Math.min(1.25,(H*0.44)/LVW0,(boardRoomW()*0.28)/LVW0));
// a phone, board on top: as wide as the screen allows, as long as the tree keeps a strip under it and the panel its sheet
const STACK_TREE=96,STACK_SHEET=.26;
function stackTop(){const c=cv.getBoundingClientRect(),ss=$('siteStats'),sr=ss&&ss.offsetWidth?ss.getBoundingClientRect():null;return Math.max(c.top,document.querySelector('header').getBoundingClientRect().bottom,sr?sr.bottom:0)+8;}
function stackK(){const h=LVEL.offsetHeight||520,room=innerHeight-stackTop()-innerHeight*STACK_SHEET-STACK_TREE;return Math.max(.55,Math.min((innerWidth-2*LVX)/LVW0,room/h));}
/* The board is twice its old size unless you drag its corner to another size (kept on this device). It never grows past
   what fits: under the header with a few moves of its list showing, and no wider than 60% of the view. Text keeps its
   size; only the board grows. The canvas gets the pixels for the size on screen, so a big board stays sharp. */
// the lowest the board's panel may reach, at screen x bx and width bw: clear of the minimap, the hint and a phone's details sheet
function liveBot(bx,bw){const mini=$('miniWrap'),mr=mini.offsetWidth&&!mini.classList.contains('dim')?mini.getBoundingClientRect():null,hn=$('hint'),hr=hn&&hn.offsetWidth&&!hn.classList.contains('off')?hn.getBoundingClientRect():null,
 pn=$('panel'),pt=W<=900&&pn.classList.contains('on')?innerHeight-14-pn.offsetHeight:innerHeight;
 return Math.min(mr&&bx<mr.right+8?mr.top:innerHeight,hr&&bx<hr.right&&bx+bw>hr.left?hr.top:innerHeight,pt)-10;}
let LVSK='';   // what the size was worked out for: the window, your drag and the room below it; never what the text under it says
function liveSize(){const bd=$('board'),k=liveK(),pad=LVW-bd.clientWidth,key=[innerWidth,innerHeight,boardRoomW(),LVU,STACK(),liveBot(LVX,(LVU||2*LVW0)*k)].join();let w=LVW;
 if(key!==LVSK){LVSK=key;w=LVW0;}else if(bd.width>=640)return;
 // room kept under the board for its text whatever it says: three lines of status, two of grades (the move list folds away when there is no room for it)
 if(!STACK()){const fixed0=liveH()-$('lvNext').offsetHeight-bd.clientWidth-$('lvStatus').offsetHeight-$('bGrades').offsetHeight+64+40,ss=$('siteStats'),
   top=Math.max(document.querySelector('header').getBoundingClientRect().bottom,ss&&ss.offsetWidth?ss.getBoundingClientRect().bottom:0)+10,
   want=LVU||2*(LVW0-pad)+pad,fits=x=>(liveBot(LVX,x*k)-top)/k-fixed0+pad;   // the widest panel whose board still fits above what is below it
  let wmax=Math.min(fits(want),boardRoomW()*0.6/k);if(wmax<want)wmax=Math.min(wmax,fits(wmax));
  w=Math.round(Math.max(LVW0,Math.min(wmax,want)));}
 if(w!==LVW){LVW=w;LVEL.style.width=w+'px';}
 // measured, not trusted: if the panel at this width still reaches past the room below (text wraps differently when wider), take the overhang off
 if(!STACK())for(let i=0;i<3&&LVW>LVW0;i++){const ss=$('siteStats'),top=Math.max(document.querySelector('header').getBoundingClientRect().bottom,ss&&ss.offsetWidth?ss.getBoundingClientRect().bottom:0)+10,
  over=top+(liveH()-$('lvNext').offsetHeight-$('lvStatus').offsetHeight-$('bGrades').offsetHeight+104)*k-liveBot(LVX,LVW*k);
  if(over<=1)break;LVW=Math.max(LVW0,Math.floor(LVW-over/k));LVEL.style.width=LVW+'px';}
 const px=Math.max(640,Math.ceil(bd.clientWidth*k*(window.devicePixelRatio||1)/8)*8);if(bd.width!==px){bd.width=bd.height=px;drawBoard();}}
function liveGap(sc){const r=tr.root,L=lab(r,sc==null?V.s:sc);ctx.font=L.font;return (L.show?ctx.measureText(r.name).width:0)+36;}
function placeLive(){const back=$('lvBack');if(!liveShown()){back.hidden=true;return;}liveSize();const r=tr.root,c=cv.getBoundingClientRect(),k=liveK(),bw=LVW*k;
 if(STACK()){const top=stackTop();
  LVEL.style.transform='translate('+Math.max(LVX,(innerWidth-bw)/2)+'px,'+top+'px) scale('+k+')';back.hidden=true;return;}
 const sx=Math.max(LVX-c.left,r.dx*V.s+V.x-liveGap()-bw);   // left of the root: it moves with the tree when you pan, and waits at the edge once the root is off to the left
 const ss=$('siteStats'),sr=ss&&ss.offsetWidth?ss.getBoundingClientRect():null,top=Math.max(c.top,document.querySelector('header').getBoundingClientRect().bottom,sr&&sr.right>c.left+sx?sr.bottom:0)+10,bx=c.left+sx,bot=liveBot(bx,bw);
 // the board itself is placed (it must not jump when the move list under it changes length); the list fills what is left
 const ul=LVUL(),nx=$('lvNext'),fixed=liveH()-nx.offsetHeight,y=top;   // pinned under the header: it never moves while you play
 // the list under it gets what is left; too little room and it folds away, heading and all (measured without it, so it can't flip back and forth)
 if(ul){const room=Math.floor((bot-y)/k-fixed-34-4),mh=Math.max(0,room)+'px';if(ul.style.maxHeight!==mh)ul.style.maxHeight=mh;nx.hidden=room<48;}
 LVEL.style.transform='translate('+(c.left+sx)+'px,'+y+'px) scale('+k+')';
 // the board panned off screen sideways: a button brings it back
 back.hidden=!(sx+bw*0.5<0||sx+bw*0.5>W);}
$('lvBack').onclick=()=>liveCam(tr.sel||tr.root);
// drag the board's corner to size it; a double-click puts it back to the default
{const h=$('lvSize');let d=null;
 h.addEventListener('pointerdown',e=>{e.preventDefault();e.stopPropagation();h.setPointerCapture(e.pointerId);d={x:e.clientX,y:e.clientY,w:LVW,k:liveK()};LVEL.classList.add('sizing');});
 h.addEventListener('pointermove',e=>{if(!d)return;LVU=d.w+Math.max(e.clientX-d.x,e.clientY-d.y)/d.k;placeLive();draw();});
 const end=()=>{if(!d)return;d=null;LVEL.classList.remove('sizing');LVU=LVW;store.set(LVWK,LVU);liveCam(tr.sel||tr.root);};
 h.addEventListener('pointerup',end);h.addEventListener('pointercancel',end);
 h.addEventListener('dblclick',()=>{LVU=null;store.set(LVWK,null);placeLive();liveCam(tr.sel||tr.root);});}
// the wheel over the board itself steps through the moves (down = on, up = back), as on TimeSkipChess; Ctrl + wheel
// there, and the wheel anywhere else on the panel, zooms the map, as anywhere else in the tree
let wheelStepT=0;const WHEEL_STEP_MS=90;
$('board').addEventListener('wheel',e=>{if(e.ctrlKey||!BL)return;e.preventDefault();e.stopPropagation();const now=performance.now();if(now-wheelStepT<WHEEL_STEP_MS)return;wheelStepT=now;stepBoard(e.deltaY>0?1:-1);},{passive:false});
LVEL.addEventListener('wheel',e=>{const ul=LVUL();if(ul&&ul.contains(e.target)&&ul.scrollHeight>ul.clientHeight+1)return;e.preventDefault();const t=tr.sel&&tr.vis.includes(tr.sel)?tr.sel:null;   // a zoom here is around the move you are on (when it is not folded away), and it stays in view (the board is not the tree)
 if(t&&wheelZoom(e)){peek(null);hint(false);zoomAt(wheelF(e),t.x*V.s+V.x,t.y*V.s+V.y);camKeep(t,true);}else cv.dispatchEvent(new WheelEvent('wheel',e));},{passive:false});
$('lvHide').onclick=()=>liveSet(false);$('lvShow').onclick=()=>liveSet(true);
const k3=posKey;
// where the board's position sits in the move tree: {n, exact} | {n, trans} | {n, out: index of the move that left the named lines}
function placeOf(uci,k){const u=uci.slice(0,k);if(!u.length)return {n:MROOT,exact:true};
 const ex=mnodeAt(u);if(ex)return {n:ex,exact:true};
 const same=KEYS.get(k3(posAfter(u,u.length).p.toFEN()))||[];   // master positions count too (revealPath brings them into view)
 const rank=c=>c.lines.length?0:c.own||c.sf?3:c.ext?2:1;   // named, then on the way to named, then masters, then moves made here
 if(same.length)return {n:same.slice().sort((a,b)=>rank(a)-rank(b)||b.count-a.count||gamesOf(b)-gamesOf(a))[0],trans:true};
 for(let j=u.length-1;j>=0;j--){const r=placeOf(u,j);if(r.out==null)return {n:r.n,trans:r.trans,out:j};}
 return {n:MROOT,out:0};}
/* The tree grows from the move you play: the replies to it open up (one move deep, master moves included), so each
   move sprouts only its next branches. What grew from the moves before closes again unless it is on your path, so the
   tree stays readable around where you are instead of piling up. */
const GROW_D=1,GROW_MAX=260;let GROWN=new Set();
function grow(t){let ch=false;const keep=new Set();for(let m=t;m;m=m.parent)keep.add(m);
 for(const m of GROWN)if(!keep.has(m)&&m.open){m.open=false;ch=true;}GROWN=new Set();
 let level=[t],n=0;for(let d=0;d<GROW_D&&level.length;d++){const nx=[];
  for(const m of level){if(!m.kids.length)continue;if(n+m.kids.length>GROW_MAX&&d>0)continue;if(!m.open){m.open=true;GROWN.add(m);ch=true;}n+=m.kids.length;nx.push(...m.kids);}
  level=nx;}
 return ch;}
function follow(play){if(!BL)return;const r=revealPath(),P=placeOf(BL,BK),t=mode==='m'?P.n:nodeFor(P.n,'n');
 if(t&&(t!==tr.sel||r||play)){const g=play||ROUTE?setRoute(t,P.out==null):grow(t),a=openPath(t);if(a||g||r)relayout();select(t,true);if(liveShown()){if(CAMU&&V.s>=0.35)camKeep(t);else liveCam(t);}else focusNode(t,Math.min(V.s,1)||0.9);}}
/* After a move on the board, the board stays on screen (it is what you are playing on) and the camera takes in the tree
   from the root up to the new place when it fits; deeper places sit off to the right along the highlighted path (the
   panel names them). The board keeps its size, so zooming out to fit the tree never shrinks it. */
function liveCam(t){CAMU=false;if(liveShown())liveSize();const r=tr.root,k=liveK(),bw=LVW*k,AW=viewW(),left0=bw+liveGap(1)+LVX,B=bounds(t),dx=Math.max(1,B.x1-r.x),dy=t.y-r.y,span=Math.max(Math.abs(dy),Math.abs(B.y0-r.y),Math.abs(B.y1-r.y));
 if(STACK()){placeLive();const sb=stackBox(),ah=sb.y1-sb.y0,lo=Math.min(0,B.y0-r.y),hi=Math.max(0,B.y1-r.y),f=Math.min(1.3,(AW-liveGap(1)-20)/(dx+300),ah/(span+1));
  if(f>=0.45){flyTo(r.x,r.y,f,liveGap(f)-20,sb.y0+ah/2-(lo+hi)/2*f,520);return;}
  const L=lab(t,0.8);ctx.font=L.font;const tw=(L.show?ctx.measureText(t.name).width:0)+48;   // the move itself in view, its name included
  flyTo(t.x,t.y,0.8,Math.max(tw,Math.min(AW-200,AW-200-(B.x1-t.x)*0.8)),sb.y0+ah/2,520);return;}
 // fit the root and the node in view; the board stays on screen by itself (placeLive), so only the tree is framed here
 const SB=seeBox(),sheet=SB.y1<H-79,CY=sheet?(SB.y0+SB.y1)/2:H/2,fit=Math.min(1.3,(AW-left0-20)/(dx+300),(sheet?SB.y1-SB.y0+20:H-160)/(span+1));   // CY: the middle of what you can see (above the panel where it is a sheet at the bottom)
 if(fit>=0.45&&lab(t,fit).show){const left=bw+liveGap(fit)+LVX-cv.getBoundingClientRect().left,lo=Math.min(0,B.y0-r.y),hi=Math.max(0,B.y1-r.y);flyTo(r.x,r.y,fit,left,CY-(lo+hi)/2*fit,520);return;}  // the gap at the zoom we fly to, so the board ends where it was
 // a line too long to fit (or so small its move names would vanish): a readable zoom on the latest moves, the root off to the left (the board waits at the edge)
 {const L=lab(t,0.8);ctx.font=L.font;const sb=seeBox(),lw=L.show&&(!t.open||!t.kids.length)?ctx.measureText(t.name).width+ctx.measureText(extraOf(t)||'').width+12:16;   // a leaf's name (right of its dot) stays left of the panel
  flyTo(t.x,(B.y0+B.y1)/2,0.8,Math.max(sb.x0+16,Math.min(sb.x1-lw,Math.max(bw+200,Math.min(AW-260,AW-200-(B.x1-t.x)*0.8)))),CY,520);}}
// the first k moves on the board: any of Stockfish's among them become yours (you played them, or branched off after them)
// the tree node of the position after these moves, by whatever move order they reach it (null past the known lines)
function placed(u){const P=placeOf(u,u.length);return P.out==null?P.n:null;}
function sfMine(k){for(let j=1;j<=k;j++){const m=placed(BL.slice(0,j));if(m&&m.sf){m.sf=false;m.own=true;OWN.add(uciOf(m).join(' '));nmOwn(m);}}store.set(OWNK,[...OWN]);}
function livePlay(u){SFL.skip=null;if(!BL)BL=[];
 {const c=CHO.nodes.find(x=>x.u===u&&x.choJ===BK);if(c){CHO.nodes.splice(CHO.nodes.indexOf(c),1);c.sf=false;c.own=true;delete c.alt;delete c.choJ;OWN.add(uciOf(c).join(' '));store.set(OWNK,[...OWN]);nmOwn(c);}}   // one of Stockfish's other choices, played: yours, like its best move
 if(BL[BK]===u&&TB&&BK>=TB.length){sfMine(BK+1);BL=BL.slice(0,BK+1);BK++;TB=null;}   // Stockfish's move, played by you: yours, and it thinks again from there
 else if(BL[BK]===u)BK++;else{BL=BL.slice(0,BK).concat(u);BK=BL.length;TB=null;}LV.sel=null;ownGrow();drawBoard();follow(true);}
// a move nothing in the tree has: it becomes a branch of its own, off the place the board was at
function ownGrow(){if(TB||!BL||!BK)return;const P=placeOf(BL,BK);if(P.out==null)return;
 // branching off Stockfish's line: the engine moves you came through stay, as yours
 sfMine(P.out);
 let at=placeOf(BL,P.out).n;if(at.tree!=='m')return;const t=performance.now();
 for(let j=P.out;j<BK;j++){const had=kidOf(at,BL[j]);if(had){at=had;continue;}   // a master move hidden by Named only: not yours
  const c=ownMake(at,BL[j]);if(!c)return;c.born=t+(j-P.out)*120;OWN.add(uciOf(c).join(' '));if(ROUTE)ROUTE.add(c);nmOwn(c);at=c;}
 store.set(OWNK,[...OWN]);applyNamed();OWNT=t+(BK-P.out)*120+800;}
let OWNT=0;
/* Stockfish's line in the tree: while its continuation is on the board (TB), its moves are a branch of their own off the
   end of the named line, drawn dotted, growing in one after another; the tree follows the board along it. They go again
   when you leave the line; play your own move on it and the moves up to there become yours. */
let SF=null;
function sfSync(){const want=TB&&BL?BL.join(' '):'';if((SF?SF.key:'')===want)return;
 const grew=SF&&want.startsWith(SF.key+' ')&&SF.nodes.length?SF.nodes:null;   // the line only ran on: keep its moves, grow the new ones
 if(SF&&!grew)for(const n of SF.nodes.slice().reverse())if(n.sf&&n.parent&&n.parent.allKids.includes(n))detach(n);SF=null;
 if(want){let at=placed(TB);const made=[],t=performance.now();
  for(let j=TB.length;at&&j<BL.length;j++){const had=kidOf(at,BL[j]);if(had){at=had;continue;}const c=ownMake(at,BL[j],'sf');if(!c)break;c.born=t+Math.min(made.length,40)*45;made.push(c);at=c;}
  if(grew)made.unshift(...grew);SF={key:want,nodes:made};OWNT=Math.max(OWNT,t+Math.min(made.length,40)*45+800);}
 applyNamed();if(tr===TREES.m)relayout();}   // own branches still growing in until then: the frame loop keeps drawing
// take your move and everything you played after it out of the tree
// take a move made here (yours or Stockfish's) and all below it out of the tree
function detach(n){const par=n.parent;(function walk(m){for(const k of m.allKids)walk(k);if(m.own)OWN.delete(uciOf(m).join(' '));const a=KEYS.get(m.key);if(a){const i=a.indexOf(m);if(i>=0)a.splice(i,1);}if(tr.sel===m)tr.sel=null;})(n);
 for(const arr of [par.allKids,par.kids,par.base]){const i=arr?arr.indexOf(n):-1;if(i>=0)arr.splice(i,1);}}
/* Stockfish on demand. Past the known lines (your own move, or a master move nothing follows) there is no stored
   continuation, so Stockfish works one out here: TimeSkipChess's Stockfish 19 lite, in a file of its own next to the page
   (ChessAtlas.engine.js), loaded the first time it is needed. Its best line goes on the board ahead of you like a stored
   one (TB), so the tree grows it dotted and ▶ steps along it; play another move and it thinks again from there. */
const SF_MS=1200,SF_PLIES=24,SF_LINES=3,SF_QUICK=10;   // how long it thinks per position, how far ahead its line is shown, how many of its choices it weighs, and the depth whose lines the story shows first while it thinks on
const SFL={load:null,on:null,q:Promise.resolve(),cache:new Map(),tb:null,wait:null,fail:false,skip:null,pickAt:null,pickU:null,
 part:new Map(),cut:new Set(),w:null,cur:null,n:0,onPart:k=>{if(STORY.want.has(k)&&tr.sel&&$('pStory'))storyRender(tr.sel);}};   // part: a first look (SF_QUICK deep) while a search runs on; cut: searches stopped or skipped, so asked again later (not 'nothing found'); cur: the search running   // skip: a line you sent Stockfish away from; pick: its move where that move joins a known line
function sfIsLive(){return !!TB&&TB===SFL.tb;}
function sfLoad(){return SFL.load||(SFL.load=new Promise((ok,no)=>{if(!window.ATLAS_ENGINE_SRC)return no();
 const go=()=>{let w;try{w=new Worker(URL.createObjectURL(new Blob([window.ATLAS_SF_SRC],{type:'text/javascript'})));}catch(e){return no();}
  w.onmessage=e=>String(e.data??'').split(/\r?\n/).forEach(l=>{if(!l)return;if(l==='uciok'){w.postMessage('setoption name MultiPV value '+SF_LINES);w.postMessage('isready');}else if(l==='readyok'){SFL.w=w;ok(w);}else if(SFL.on)SFL.on(l);});
  w.onerror=e=>{if(e&&e.preventDefault)e.preventDefault();SFL.load=null;SFL.w=null;if(SFL.on)SFL.on('bestmove (none)');no();};w.postMessage('uci');};
 if(window.ATLAS_SF_SRC)return go();
 const sc=document.createElement('script');sc.src=window.ATLAS_ENGINE_SRC;sc.onload=go;sc.onerror=()=>{SFL.load=null;no();};document.head.appendChild(sc);}));}
// Stockfish's best line from the position after these moves (uci moves); a search still waiting is skipped once the board has moved on
// Its top SF_LINES lines, best first: {lines:[{pv,cp,mate}]}, scores from White's side
// force: a search no board move cancels (the New moves log's), or a function asked when its turn comes (still wanted?)
function sfSearch(uci,force){const key=uci.join(' ');if(SFL.cache.has(key))return Promise.resolve(SFL.cache.get(key));
 return SFL.q=SFL.q.catch(()=>{}).then(()=>sfLoad()).then(w=>new Promise(res=>{if(SFL.cache.has(key))return res(SFL.cache.get(key));   // searched while this one waited in line
  if(!(typeof force==='function'?force():force)&&SFL.wait!==key){SFL.cut.add(key);return res(null);}SFL.cut.delete(key);const sgn=uci.length%2?-1:1;
  // reports by depth: a search its time stops mid-depth leaves lines from two depths, and the shared rule
  // (TSC_GRADE.mergeLines, TimeSkipChess's too) picks them without listing one move twice
  const j={multipv:SF_LINES,byD:{},bnd:[],lines:[]},fin=()=>TSC_GRADE.mergeLines(j).map(x=>({pv:x.pv.slice(0,SF_PLIES),cp:x.type==='cp'?sgn*x.val:null,mate:x.type==='mate'?sgn*x.val:null}));
  SFL.on=l=>{if(l.startsWith('info ')&&l.includes(' pv ')){const t=l.split(' '),at=k=>t.indexOf(k),mi=at('multipv'),sc=at('score'),pv=at('pv');if(sc<0||pv<0)return;
    const ln={depth:+t[at('depth')+1],type:t[sc+1],val:+t[sc+2],pv:t.slice(pv+1)};
    if(t[sc+3]==='lowerbound'||t[sc+3]==='upperbound'){j.bnd.push(ln);return;}
    const i=mi>=0?+t[mi+1]-1:0;j.lines[i]=ln;(j.byD[ln.depth]=j.byD[ln.depth]||[])[i]=ln;
    // its first line past SF_QUICK: that depth is done for all its lines, a first look the story can show while it thinks on
    if(i===0&&ln.depth>SF_QUICK&&!j.q){const p=SFL.part.get(key);if(!p||p.d<ln.depth){const L=fin();if(L.length){j.q=1;SFL.part.set(key,{lines:L,quick:true,d:ln.depth});SFL.onPart(key);}}}}   // once a search; never over a deeper one kept from before
   else if(l.startsWith('bestmove')){SFL.on=null;const c=SFL.cur,st=!!(c&&c.stop&&c.stopAt-c.t0<SF_MS);SFL.cur=null;const L=fin();   // st: stopped before its time was up (a stop after that left the answer whole)
    if(st){const d=j.lines[0]?j.lines[0].depth:0,p=SFL.part.get(key);if(L.length&&d>SF_QUICK&&(!p||p.d<d))SFL.part.set(key,{lines:L,quick:true,d});SFL.cut.add(key);return res(null);}   // stopped for the move on show: never kept as its answer
    const r=L.length?{lines:L}:null;if(r){SFL.cache.set(key,r);SFL.part.delete(key);SFL.cut.delete(key);}res(r);}};
  SFL.cur={key,need:typeof force==='function'?force:force?()=>true:()=>SFL.wait===key,stop:false,t0:performance.now()};SFL.n++;
  w.postMessage('position startpos'+(key?' moves '+key:''));w.postMessage('go movetime '+SF_MS);}));}
// the move on show goes first: a search nobody needs any more (the board moved on) is stopped, and asked again when it is
function sfNudge(){const c=SFL.cur;if(c&&SFL.w&&!c.stop&&!c.need()&&!STORY.want.has(c.key)){c.stop=true;c.stopAt=performance.now();SFL.w.postMessage('stop');}}
function sfLine(uci){return sfSearch(uci).then(r=>r?r.lines[0].pv:null);}
// an evaluation as the tree shows it: +0.4, −1.2, #3 (mate in 3 for White), #−2
const SF_ORD=['best','2nd','3rd','4th','5th'];
// a Stockfish move's label: Stockfish best · +0.3, Stockfish 2nd · −0.4
function sfTag(k){return 'Stockfish '+SF_ORD[(k.alt||k.rank||1)-1]+' · '+evalTxt(k.ev);}
function evalTxt(x){return x.mate!=null?'#'+(x.mate<0?'−':'')+Math.abs(x.mate):(x.cp<0?'−':'+')+Math.abs(x.cp/100).toFixed(1);}
// where the board stands at the end of what anyone knows, Stockfish shows the way on: its stored line where a named line ends, else one worked out here
function sfPredict(){if(TB&&BL&&BK===BL.length&&BK>TB.length&&liveShown())return sfOn();
 if(!BL||!BK||TB||BL.length!==BK||!liveShown())return;const P=placeOf(BL,BK);
 if(P.out!=null||liveKids().length||Chess.status(posAfter(BL,BK).p).over)return;
 if(BL.join(' ')===SFL.skip)return;
 if(SFL.pickAt===BL.join(' '))return;
 const T=tailOf(BL)||tailOf(uciOf(P.n));if(T){if(T.t&&!sfJoin(BL,T.t.split(' ')[0])){TB=BL.slice();BL=TB.concat(T.t.split(' '));drawBoard();follow(true);}return;}
 const line=BL.slice(),key=line.join(' ');if(SFL.wait===key)return;SFL.wait=key;SFL.fail=false;sfNudge();
 sfSearch(line).then(R=>{if(SFL.wait===key)SFL.wait=null;const r=R&&R.lines[0].pv;
   if(r&&r.length&&!TB&&BL.length===line.length&&BL.join(' ')===key&&!sfJoin(line,r[0])){TB=line;SFL.tb=line;BL=line.concat(r);drawBoard();follow(true);}else liveInfo();},
  ()=>{if(SFL.wait===key)SFL.wait=null;SFL.fail=true;liveInfo();});
 liveInfo();}
// the end of Stockfish's dotted line is not the end: it works out more from the last position and the line runs on
function sfOn(){const line=BL.slice(),key=line.join(' ');if(SFL.wait===key||Chess.status(posAfter(line,line.length).p).over)return;SFL.wait=key;SFL.fail=false;sfNudge();
 sfSearch(line).then(R=>{if(SFL.wait===key)SFL.wait=null;const r=R&&R.lines[0].pv;if(r&&r.length&&TB&&BL.join(' ')===key){BL=line.concat(r);drawBoard();follow(true);}else liveInfo();},
  ()=>{if(SFL.wait===key)SFL.wait=null;SFL.fail=true;liveInfo();});
 liveInfo();}
/* Stockfish's choices where the board stands. Past the known lines, the board's position gets Stockfish's top three:
   the move on the line ahead (yours, or its dotted one) carries its rank and evaluation, and the others hang beside it as
   one-move dotted branches. Step back and the position you are on shows them, beside the move you played from there.
   Only the board's position shows them; the rest of your line is searched quietly behind it (board first, then back
   along the line, one at a time), so stepping back finds them ready. Click one and it is played from there. */
const CHO={key:'',nodes:[],seen:new Set(),tried:new Set(),busy:false,ok:false};   // ok: no masters file is coming (else MLOADED says they are in)
const choKey=j=>BL.slice(0,j).join(' ');
// the positions (move counts on BL) Stockfish looks at: past the known lines, each with a move on the line ahead of it,
// up to where its dotted line starts (TB). The end of your line has none until that line is in: its search is
// sfPredict's, and a choice hung there first would stand where the dotted line grows. Its dotted moves get none: a move
// played off them is its own branch (ownGrow keeps the engine moves before it as yours).
function choSpan(){if(!BL)return [];const hi=TB?TB.length:BL.length-1,out=[];
 for(let j=0;j<=hi;j++){const P=placeOf(BL,j);if(P.out!=null)break;const n=P.n;
  if(n.own||n.sf){out.push(j);continue;}
  const Q=placeOf(BL,j+1);if(Q.out==null&&(Q.n.own||Q.n.sf))out.push(j);}
 return out;}
function choSync(){if(!MLOADED&&!CHO.ok)return;const span=choSpan(),ready=span.filter(j=>j===BK&&SFL.cache.has(choKey(j))),
  key=ready.map(j=>j+':'+choKey(j)).join('|')+'#'+(SF?SF.key:'')+'#'+(TB?TB.length:'');
 if(CHO.key===key){choFetch(span);return;}const had=CHO.nodes.length;
 for(const n of CHO.nodes)if(n.parent&&n.parent.allKids.includes(n))detach(n);CHO.nodes=[];CHO.key=key;
 const t=performance.now();
 for(const j of ready){const at=placeOf(BL,j).n,R=SFL.cache.get(choKey(j)),ks=choKey(j),fresh=!CHO.seen.has(ks);CHO.seen.add(ks);
  const top=new Set(R.lines.map(x=>x.pv[0]));
  for(const k of at.allKids)if((k.own||k.sf)&&!k.alt){delete k.rank;k.off=!top.has(k.u);}   // a move of yours outside its three: not the best
  R.lines.forEach((x,i)=>{const u=x.pv[0],had=kidOf(at,u);
   if(had){if(had.own||had.sf){had.rank=i+1;had.ev=x;had.off=false;}return;}   // on the line already: its rank and evaluation
   if(at.allKids.some(k=>k.u===u))return;
   const c=ownMake(at,u,'sf');if(!c)return;c.alt=i+1;c.ev=x;c.choJ=j;c.born=fresh?t+(i+1)*90:null;if(ROUTE)ROUTE.add(c);CHO.nodes.push(c);});}
 if(had||CHO.nodes.length){applyNamed();if(tr===TREES.m)relayout();}
 choFetch(span);}
// the next search: the board's position first, then back along the line; never while the board's own search waits
function choFetch(span){if(CHO.busy||SFL.wait||SFL.fail||!BL||STORY.q.size)return;   // after the story's own searches
 const order=span.includes(BK)?[BK].concat(span.filter(j=>j!==BK).reverse()):span.slice().reverse();
 const j=order.find(j=>{const k=choKey(j);return !SFL.cache.has(k)&&!CHO.tried.has(k)&&!Chess.status(posAfter(BL,j).p).over;});
 if(j==null)return;const line=BL.slice(0,j),k=line.join(' ');CHO.busy=true;
 sfSearch(line,()=>!STORY.q.size&&!SFL.wait).then(r=>{CHO.busy=false;if(!r&&!SFL.cut.has(k))CHO.tried.add(k);if(BL)drawBoard();},()=>{CHO.busy=false;});}
// Stockfish's move reaches a named or master position by another move order: that line is the way on, so its joining
// branch is marked as Stockfish's pick instead of growing a dotted line of its own
function sfJoin(line,u){const j=JN&&JN.nodes.find(c=>c.u===u);if(!j)return false;SFL.pickAt=line.join(' ');SFL.pickU=u;j.pick=true;draw();liveInfo();return true;}
/* New moves (newmoves.js, shared with TimeSkipChess): the first of your own moves off a named or master move is logged,
   with the line before it; your moves on from it extend it, and Stockfish's look at the positions before and after it
   grades it. Until the masters file is in, a move could still be a master's, so it waits (NM_PEND). Own moves kept from
   before the log existed are added once, quietly, when the masters are in. */
const NM_PEND=new Set(),NM_OLD='atlas_newmoves_old_v1';let NM_SETTLED=false;   // settled: no masters file is coming, so the named lines decide
function nmSettle(){NM_SETTLED=true;CHO.ok=true;nmReady();if(BL)drawBoard();}
function nmOwn(c,quiet){if(typeof TSC_NEWMOVES==='undefined'||!c||!c.own)return;if(!MLOADED&&!NM_SETTLED){NM_PEND.add(c);return;}
 let n0=c;while(n0.parent&&n0.parent.own)n0=n0.parent;const u=uciOf(c),u0=uciOf(n0),id=u0.join(' ');
 if(n0!==c){TSC_NEWMOVES.extend(id,u.slice(u0.length));return;}
 const par=n0.parent;let L=null;for(let m=par;m&&!L;m=m.parent)if(m.lines)L=lineAt(m);
 const e=TSC_NEWMOVES.log({site:'Chess Atlas',line:u0,by:'you',eco:L?L.eco:'',opening:L?L.name:'',games:par&&par.mb?par.mb.reduce((s,x)=>s+x[1],0):0});
 if(e&&!quiet){TSC_NEWMOVES.notify(e);nmEval(u0);}}
function nmEval(u0){const id=u0.join(' '),get=l=>SFL.cache.has(l.join(' '))?Promise.resolve(SFL.cache.get(l.join(' '))):sfSearch(l,true),
  top=r=>r&&r.lines&&r.lines[0]?{cp:r.lines[0].cp,mate:r.lines[0].mate}:null;
 get(u0.slice(0,-1)).then(b=>get(u0).then(a=>{const B=top(b),A=top(a);if(B&&A)TSC_NEWMOVES.note(id,{before:B,after:A});})).catch(()=>{});}
function nmReady(){if(typeof TSC_NEWMOVES==='undefined')return;const live=n=>n.own&&n.parent&&n.parent.allKids.includes(n);
 let old=false;if(TSC_NEWMOVES.enabled&&MLOADED)try{old=!localStorage.getItem(NM_OLD);localStorage.setItem(NM_OLD,'1');}catch(e){}
 if(old)for(const n of [...OWN].map(k=>mnodeAll(k.split(' '))).filter(n=>n&&live(n)).sort((a,b)=>a.ply-b.ply))if(!NM_PEND.has(n))nmOwn(n,true);   // your moves by their paths: no walk over every node
 for(const n of NM_PEND)if(live(n))nmOwn(n);NM_PEND.clear();}
// a line of moves from the start: the tree goes to as far as it knows it, the board has all of it
function showLine(uci){let k=uci.length;while(k>0&&!mnodeAll(uci.slice(0,k)))k--;
 if(mode!=='m')setMode('m');BL=uci.slice();BK=uci.length;TB=null;drawBoard();follow(true);
 if(k<uci.length)toast('Shown up to move '+k+'. The rest is past the tree, on the board.');return true;}
if(typeof TSC_NEWMOVES!=='undefined'){TSC_NEWMOVES.onOpen=showLine;$('tNewMoves').onclick=()=>TSC_NEWMOVES.open();}
function ownDrop(n){if(!n.own)return;const par=n.parent,path=uciOf(n);detach(n);
 // the board leaves it too: if its line goes through the move, it ends just before it (else ▶ would play it back in)
 if(BL&&path.every((u,i)=>BL[i]===u)){BL=BL.slice(0,path.length-1);BK=Math.min(BK,BL.length);TB=null;}
 store.set(OWNK,[...OWN]);applyNamed();if(BL&&BK){const P=placeOf(BL,BK);if(P.out!=null)BK=Math.min(BK,P.out);}relayout();select(par);toast('Removed your move '+n.name+(n.allKids.length?' and what came after it':'')+'.');}
const bc=$('board');
function sqAt(e){const r=bc.getBoundingClientRect(),f=Math.floor((e.clientX-r.left)/r.width*8),rk=7-Math.floor((e.clientY-r.top)/r.height*8);return f<0||f>7||rk<0||rk>7?-1:rk*16+f;}
const livePos=()=>posAfter(BL||[],BK).p;
function liveMove(p,from,to){const ms=p.legal().filter(m=>(m&127)===from&&((m>>7)&127)===to);if(!ms.length)return null;const q=ms.find(m=>Chess.moveUci(m).endsWith('q'));return Chess.moveUci(q||ms[0]);}
bc.addEventListener('pointerdown',e=>{if(e.button)return;const sq=sqAt(e);if(sq<0)return;const p=livePos();
 if(LV.sel!=null){const u=liveMove(p,LV.sel,sq);if(u){livePlay(u);return;}}
 const v=p.b[sq];if(v&&v*p.side>0){LV.sel=sq;LV.drag={sq,x:e.clientX,y:e.clientY,moved:false};bc.setPointerCapture(e.pointerId);}else LV.sel=null;drawBoard();});
bc.addEventListener('pointermove',e=>{const d=LV.drag;if(!d)return;if(!d.moved&&Math.hypot(e.clientX-d.x,e.clientY-d.y)>5)d.moved=true;if(d.moved){d.cx=e.clientX;d.cy=e.clientY;drawBoard();}});
function liveDrop(e){const d=LV.drag;LV.drag=null;if(!d)return;if(d.moved&&e.type!=='pointercancel'){const u=liveMove(livePos(),d.sq,sqAt(e));if(u){livePlay(u);return;}}drawBoard();}
bc.addEventListener('pointerup',liveDrop);bc.addEventListener('pointercancel',liveDrop);
// a move in the list plays it; the × beside one of your own moves takes it (and what you played after it) out of the tree
$('lvStatus').addEventListener('click',e=>{if(!e.target.closest('[data-lvrm]'))return;const P=placeOf(BL||[],BK);if(P.out==null&&P.n&&P.n.own){ownDrop(P.n);drawBoard();}});
$('lvNext').addEventListener('click',e=>{const d=e.target.closest('[data-lvdel]');if(d){const n=liveKids().find(k=>k.own&&k.u===d.dataset.lvdel);if(n){ownDrop(n);drawBoard();}return;}const b=e.target.closest('[data-lvu]');if(b)livePlay(b.dataset.lvu);});
// the named moves from the position on the board (none once it has left the named lines)
function liveKids(){const P=placeOf(BL||[],BK);return P.out==null?(P.n.allKids||baseKids(P.n)).filter(k=>!k.join).sort((a,b)=>b.count-a.count||gamesOf(b)-gamesOf(a)):[];}
/* Every known move from the board's position: the tree's own branches, and the moves that reach a named or master position
   by another move order (the tree keeps each position once, so those hang elsewhere). The latter are {u,san,ply,to}, to the
   place they join, with its count and games so they rank and draw like the rest. */
function liveNext(){const ks=liveKids(),P=placeOf(BL||[],BK);if(P.out!=null)return ks;const have=new Set(ks.map(k=>k.u)),p=livePos(),fen=p.toFEN(),out=[];
 for(const m of p.legal()){const u=Chess.moveUci(m);if(have.has(u))continue;const q=Chess.Pos.fromFEN(fen);q.make(m);
  const t=(KEYS.get(k3(q.toFEN()))||[]).filter(x=>!x.own&&!x.sf).sort((a,b)=>(b.lines.length>0)-(a.lines.length>0)||b.count-a.count||gamesOf(b)-gamesOf(a))[0];
  if(t)out.push({u,san:Chess.san(p,m),ply:BK,to:t,ext:t.ext,count:t.count,lines:[]});}
 return ks.concat(out).sort((a,b)=>b.count-a.count||gamesOf(b)-gamesOf(a));}
// master games for a join branch: the move's own count at its parent, from the master games there (0 if none)
function joinGames(k){const f=mfacts(k.parent),r=f&&f.list.find(x=>x[0]===k.u);return r?r[1]:0;}
// the named line a position leads into (its most played way on), else the opening it sits in
function joinName(t){let m=t;for(let ks;!lineAt(m)&&!m.ext&&(ks=(m.allKids||[]).filter(k=>!k.join)).length;)m=ks.reduce((x,y)=>y.count>x.count?y:x);
 if(lineAt(m))return mName(m);const a=namedAbove(t);return a?family(lineAt(a).name):'a known line';}
/* The tree keeps each position once, so a move that reaches a named or master position by another move order hangs
   elsewhere. From the board's position those moves are drawn as branches here too, dashed in the colour of the line they
   join and named after it, beside the named, master and Stockfish moves; clicking one plays it and the tree goes on to
   that line. They are rebuilt whenever the board moves on (or the master moves arrive). */
let JN=null;
function joinSync(){const P=BL?placeOf(BL,BK):null,at=P&&P.out==null?P.n:null,key=at?at.id+'|'+(SF?SF.key:'')+'|'+EXT:'';
 if((JN?JN.key:'')===key)return;const had=JN?JN.nodes.length:0;
 if(JN)for(const n of JN.nodes)if(n.parent.allKids.includes(n))detach(n);JN=null;
 const made=[];if(at){const ply=uciOf(at).length;
  for(const k of liveNext()){if(!k.to)continue;const c=mk('m',plyLabel(ply,k.san),at,'ply');c.allKids=c.kids;if(at.allKids!==at.kids)at.allKids.push(c);
   c.u=k.u;c.san=k.san;c.ply=ply;c.join=k.to;c.hue=k.to.hue;c.pick=SFL.pickAt===BL.slice(0,BK).join(' ')&&SFL.pickU===k.u;made.push(c);}
  JN={key,nodes:made};}
 if(had||made.length){applyNamed();if(tr===TREES.m)relayout();}}
function arrow(x,S,u,w,col){const c=s=>[(s.charCodeAt(0)-97+.5)*S,(8-+s[1]+.5)*S],[x0,y0]=c(u.slice(0,2)),[x1,y1]=c(u.slice(2,4)),a=Math.atan2(y1-y0,x1-x0),L=Math.hypot(x1-x0,y1-y0)-S*.18,hl=Math.min(S*.42,L*.5),hw=w*2.4;
 x.save();x.translate(x0,y0);x.rotate(a);x.fillStyle=col;x.beginPath();x.moveTo(S*.12,-w/2);x.lineTo(L-hl,-w/2);x.lineTo(L-hl,-hw/2);x.lineTo(L,0);x.lineTo(L-hl,hw/2);x.lineTo(L-hl,w/2);x.lineTo(S*.12,w/2);x.closePath();x.fill();x.restore();}
function liveOverlay(c){const x=c.getContext('2d'),S=c.width/8,p=livePos(),sqXY=sq=>[(sq&7)*S,(7-(sq>>4))*S];
 if(!LV.sel){const ks=liveNext().filter(k=>!k.own).slice(0,6),W=k=>k.alt?(k.alt===1?1.2:.3):k.ext?k.ext.g:k.count||1,tot=ks.reduce((a,k)=>a+W(k),0),top=ks.reduce((a,k)=>a&&W(a)>=W(k)?a:k,null);
  ks.slice().reverse().forEach((k,i)=>{const share=W(k)/tot;arrow(x,S,k.u,S*(.09+.13*Math.sqrt(share)),k===top?'rgba(232,150,30,.82)':'rgba(232,150,30,.5)');});}
 if(LV.sel!=null){const [sx,sy]=sqXY(LV.sel),d=LV.drag&&LV.drag.moved;
  if(d){SKIN.paintSq(x,LV.sel&7,7-(LV.sel>>4),sx,sy,S);}
  x.fillStyle='rgba(20,85,30,.35)';x.fillRect(sx,sy,S,S);
  for(const m of p.legal()){if((m&127)!==LV.sel)continue;const t=(m>>7)&127,[tx,ty]=sqXY(t);x.fillStyle='rgba(20,30,20,.28)';x.beginPath();
   if(p.b[t]){x.arc(tx+S/2,ty+S/2,S*.46,0,7);x.arc(tx+S/2,ty+S/2,S*.36,0,7,true);}else x.arc(tx+S/2,ty+S/2,S*.15,0,7);x.fill('evenodd');}
  if(d){const r=bc.getBoundingClientRect(),v=p.b[LV.sel],im=BIMG[(v>0?'w':'b')+' PNBRQK'[Math.abs(v)]],k=c.width/r.width;if(im)x.drawImage(im,(LV.drag.cx-r.left)*k-S/2,(LV.drag.cy-r.top)*k-S/2,S,S);}}}
function liveInfo(){const P=placeOf(BL||[],BK),n=P.n;let h;
 const named=m=>lineAt(m)?lineAt(m).eco+' · '+lineAt(m).name:null,inside=m=>{const a=namedAbove(m);return a?family(lineAt(a).name):null;};
 if(TB&&BK>TB.length)h='<b>Stockfish’s line</b>, move '+(BK-TB.length)+' of '+(BL.length-TB.length)+' after '+esc((placed(TB)&&named(placed(TB)))||numbered(posSan(TB).slice(-1),TB.length-1))+'. Stockfish’s line is in the tree, dotted. '+(BK<BL.length?'Step on with ▶, or play your own move to branch off.':SFL.wait===BL.join(' ')?'<span class="sfn">Stockfish is working out more…</span>':Chess.status(livePos()).over?'The game is over here.':SFL.fail?'Stockfish could not go on from here.':'Play your own move to branch off.');
 else if(P.out!=null)h='<b>Off the named lines</b> since '+esc(numbered(posSan(BL.slice(0,P.out+1)).slice(P.out),P.out))+'. The tree stays on the last named place'+(named(n)?', '+esc(named(n)):'')+'. Step back or play a named move to rejoin the named lines.';
 else if(!BK)h='<b>Start position.</b> Play a move: the tree follows.';
 else if(n.own)h='<b>Your move</b>, past the known lines'+(inside(n)?', inside '+esc(inside(n)):'')+'. Your move has a separate branch in the tree, kept on this device.'+(P.trans?' (By another move order.)':'')+' <button type="button" class="lvrm" data-lvrm="1">Remove it'+(n.kids.length?' and what follows':'')+'</button>';
 else if(n.ext)h='<b>Past the named lines</b>'+(inside(n)?', inside '+esc(inside(n)):'')+'. Masters reached the position on the board in <b>'+n.ext.g.toLocaleString()+'</b> games: '+wdl(n.ext)+'.'+(P.trans?' (By another move order.)':'');
 else h=(named(n)?'<b>'+esc(named(n))+'</b>'+(mstat(n)?' · '+mstat(n).g.toLocaleString()+' master games':''):'On the way to <b>'+n.count.toLocaleString()+'</b> named line'+(n.count>1?'s':'')+(inside(n)?', inside '+esc(inside(n)):''))+'.'+(P.trans?' Reached by another move order: the tree shows the position as '+esc(numbered(sanOf(n)))+'.':'');
 const ks=liveNext(),joins=joinName;
 // the end of what is known: nothing to fan out, so say so, and offer the engine's continuation where the line has one
 if(BK&&!ks.length&&P.out==null&&!TB&&!n.own&&Chess.status(livePos()).over)h+=' The game is over here.';
 if(BK&&P.out==null&&(!TB||BK===TB.length)){const k=BL.slice(0,BK).join(' ');if(TB&&BK===TB.length)h+=' <span class="sfn">Stockfish’s best move from here is dotted in the tree; ▶ follows Stockfish’s line.</span>';else if(SFL.pickAt===k)h+=' <span class="sfn">Stockfish’s best move here, '+esc(numbered(posSan(BL.slice(0,BK).concat(SFL.pickU)).slice(-1),BK))+', reaches a known line by another move order.</span>';else if(SFL.wait===k)h+=' <span class="sfn">Stockfish is thinking…</span>';else if(SFL.fail&&!ks.length&&!TB)h+=' <span class="sfn">Stockfish could not be loaded, so nothing is shown past here.</span>';}
 $('lvStatus').innerHTML=h;
 $('lvNext').innerHTML=ks.length?'<h3>'+(ks.every(k=>k.sf)?(ks.length>1?'Stockfish’s choices':'Stockfish plays next'):ks.every(k=>k.own)?'Your moves from here':ks.every(k=>k.own||k.sf)?'Your moves and Stockfish’s choices':ks.every(k=>k.ext)?'Masters played':ks.some(k=>k.ext)?'Moves from here':'Named moves from here')+'</h3><ul>'+ks.map(k=>'<li><button type="button" data-lvu="'+k.u+'" title="'+(k.to?'Reaches '+joins(k.to)+' by another move order':k.sf?(k.ev?'Stockfish’s '+SF_ORD[(k.alt||k.rank||1)-1]+' choice here, '+evalTxt(k.ev):'Stockfish’s line goes on with this move'):k.own?'Your own move, kept on this device':k.ext?k.ext.g.toLocaleString()+' master games: '+wdl(k.ext):k.count+' named line'+(k.count>1?'s go':' goes')+' this way')+'"><b>'+esc(numbered([k.san],k.ply))+'</b><i'+(k.own?' class="own"':k.sf?' class="sf"':'')+'>'+esc(k.to?'→ '+joins(k.to)+(SFL.pickAt===BL.slice(0,BK).join(' ')&&SFL.pickU===k.u?' · Stockfish’s pick':''):k.sf?(k.ev?sfTag(k):'Stockfish'):k.own?'Your move'+(k.ev&&k.rank?' · '+sfTag(k).replace('Stockfish ','Stockfish’s '):k.off?' · not in Stockfish’s top 3':''):k.ext?pct(k.ext.w,k.ext.g)+' / '+pct(k.ext.d,k.ext.g)+' / '+pct(k.ext.b,k.ext.g):lineAt(k)?mName(k):inside(k)||'')+'</i><small>'+(k.own||k.sf?'':k.ext?k.ext.g.toLocaleString():k.count)+'</small></button>'+(k.own?'<button type="button" class="lvdel" data-lvdel="'+k.u+'" title="Remove your move '+esc(k.san)+(k.kids&&k.kids.length?' and what follows':'')+'" aria-label="Remove your move '+esc(k.san)+'">×</button>':'')+'</li>').join('')+'</ul>':'';placeLive();}
function copyText(t){if(navigator.clipboard&&navigator.clipboard.writeText)return navigator.clipboard.writeText(t).then(()=>true,()=>false);return Promise.resolve(false);}

// ================= search: names, nicknames or moves =================
for(const n of NODES)if(n.tree==='n'){n.key=norm((n.full?n.full.join(' '):n.name)+' '+(n.sub||''));n.mkey=n.lines.map(l=>' '+l.san.join(' ').toLowerCase()+' ');}
const ALIAS={kid:"king's indian defense",qgd:"queen's gambit declined",qga:"queen's gambit accepted",qg:"queen's gambit",nimzo:'nimzo-indian',ruy:'ruy lopez',spanish:'ruy lopez',caro:'caro-kann',london:'london system',italian:'italian game',stafford:'stafford',fried:'fried liver',jobava:'jobava',bongcloud:'bongcloud',slav:'slav defense',dutch:'dutch defense',scandi:'scandinavian',kia:"king's indian attack",evans:'evans gambit',kings:"king's",queens:"queen's",giuoco:'giuoco',sveshnikov:'sveshnikov',berlin:'berlin',marshall:'marshall attack',hedgehog:'hedgehog',tromp:'trompowsky',trompowsky:'trompowsky',smith:'smith-morra',morra:'smith-morra'};
function parseSan(q){const toks=q.replace(/\d+\.+/g,' ').split(/\s+/).filter(Boolean);if(!toks.length)return null;const p=Chess.Pos.fromFEN(Chess.START),out=[];
 for(const t of toks){const want=t.replace(/[+#!?]/g,'').replace(/^0-0(-0)?$/,m=>m.replace(/0/g,'O'));let hitm=null;for(const m of p.legal()){if(Chess.san(p,m).replace(/[+#]/g,'')===want){hitm=m;break;}}if(!hitm)return null;out.push(Chess.moveUci(hitm));p.make(hitm);}return out;}
function search(q){q=q.trim();const box=$('results');if(!q){box.hidden=true;return;}const al=ALIAS[norm(q)];const qq=al||q,nq=norm(qq);
 const moveLike=/[a-h][1-8]|O-O/i.test(q)&&/^[\s\d.a-hNBRQKOx+#=1-8!?-]+$/.test(q);
 const mq=' '+q.replace(/\d+\.+\s*/g,'').replace(/\s+/g,' ').trim().toLowerCase()+' ';
 const words=nq.replace(/'/g,'').replace(/[:,›·;]/g,' ').split(/\s+/).filter(Boolean),nl=nq.split(/[:,›·;]/).pop().trim();let res=NODES.filter(n=>n.tree==='n'&&n!==NROOT&&(words.every(w=>n.key.includes(w)||n.key.replace(/'/g,'').includes(w))||(moveLike&&n.mkey.some(m=>m.startsWith(mq)||m.startsWith(mq.trimEnd())))));
 const mlen=n=>{let k=1e9;for(const m of n.mkey)if(m.startsWith(mq)||m.startsWith(mq.trimEnd()))k=Math.min(k,m.length);return k;};
 if(moveLike)res.sort((a,b)=>mlen(a)-mlen(b)||a.depth-b.depth);else res.sort((a,b)=>(norm(a.name)===nl?0:norm(a.name).startsWith(nl)?1:2)-(norm(b.name)===nl?0:norm(b.name).startsWith(nl)?1:2)||a.depth-b.depth||b.count-a.count);res.splice(40);
 let top='';if(moveLike){const u=parseSan(q),m=u&&mnodeAt(u);if(m)top='<button type="button" class="pos" data-goto="'+m.id+'" data-keep="1"><b>'+esc(numbered(sanOf(m)))+'</b><small>This position in the move tree'+(lineAt(m)?' · '+esc(lineAt(m).name):' · '+m.count+' named lines follow')+'</small></button>';
  else if(u)top='<p>The moves '+esc(numbered(posSan(u)))+' are legal, but no named opening line goes through '+esc(numbered(posSan(u)))+'.</p>';}
 box.hidden=false;box.innerHTML=top+(res.length?res.map(n=>'<button type="button" data-goto="'+n.id+'"><b>'+esc(n.name)+'</b><small>'+esc(n.full&&n.full.length>1?n.full.slice(0,-1).join(' › '):n.kind==='move'?(n.sub||'')+' · first move':n.parent?n.parent.name+(n.lo?' · '+(n.lo===n.hi?n.lo:n.lo+'–'+n.hi):''):'')+'</small></button>').join(''):top?'':'<p>No opening or line matches.</p>');}
$('q').addEventListener('input',e=>search(e.target.value));
$('q').addEventListener('keydown',e=>{const items=[...$('results').querySelectorAll('[data-goto]')];
 if(e.key==='ArrowDown'&&items.length){e.preventDefault();items[0].focus();}
 if(e.key==='Enter'&&items[0])items[0].click();if(e.key==='Escape'){e.target.value='';search('');e.target.blur();}});
$('results').addEventListener('keydown',e=>{const items=[...$('results').querySelectorAll('[data-goto]')],i=items.indexOf(document.activeElement);
 if(e.key==='ArrowDown'){e.preventDefault();(items[i+1]||items[i]).focus();}if(e.key==='ArrowUp'){e.preventDefault();(i>0?items[i-1]:$('q')).focus();}if(e.key==='Escape')$('q').focus();});
$('results').addEventListener('click',e=>{const b=e.target.closest('[data-goto]');if(!b)return;const n=NODES[+b.dataset.goto];$('results').hidden=true;hint(false);$('q').blur();
 const t=b.dataset.keep?n:nodeFor(n,mode);if(t.tree!==mode)setMode(t.tree);openPath(t);if(t.kids.length)t.open=true;relayout();select(t);flyTo(t.x,t.y,Math.max(V.s,0.95),viewW()*0.38,H/2);});
document.addEventListener('click',e=>{if(!e.target.closest('.search,#tEnd'))$('results').hidden=true;});
// How it ends: every named line whose game, played on by Stockfish from the end of the line (tails), finishes a given way
const END_KINDS=[['mateW','Checkmate: White wins',T=>T.end==='mate'&&T.r==='1-0','checkmate by White'],['mateB','Checkmate: Black wins',T=>T.end==='mate'&&T.r==='0-1','checkmate by Black'],
 ['stalemate','Stalemate',T=>T.end==='stalemate','stalemate'],['repetition','Draw by repetition',T=>T.end==='repetition','a draw by repetition'],
 ['insufficient','Too little material to mate',T=>T.end==='insufficient','a draw, too little material to mate'],['fifty','50-move rule',T=>T.end==='fifty','a draw by the 50-move rule']];
function linesEnding(k){const f=END_KINDS.find(x=>x[0]===k);if(!f)return [];const out=[];
 for(const L of LINES){const T=tailOf(L.uci);if(T&&f[2](T))out.push({L,T,n:T.t?T.t.split(' ').length:0});}
 return out.sort((a,b)=>a.n-b.n||a.L.uci.length-b.L.uci.length);}
{const sel=$('tEnd');sel.innerHTML='<option value="">How it ends…</option>'+END_KINDS.map(([k,t])=>{const n=linesEnding(k).length;return n?'<option value="'+k+'">'+t+' ('+n.toLocaleString()+')</option>':'';}).join('');
 const show=()=>{const k=sel.value,box=$('results');if(!k){box.hidden=true;return;}const r=linesEnding(k),ph=END_KINDS.find(x=>x[0]===k)[3];
  box.hidden=false;box.innerHTML='<p class="rh">'+r.length.toLocaleString()+' named line'+(r.length===1?'':'s')+' end in '+ph+' when Stockfish plays on. Shortest finish first.</p>'+
   r.map(({L,n})=>'<button type="button" data-goto="'+L.mnode.id+'" data-keep="1"><b>'+esc(L.name)+'</b><small>'+esc(L.eco)+' · '+(n?'ends on move '+Math.ceil((L.uci.length+n)/2)+', '+Math.ceil(n/2)+' move'+(Math.ceil(n/2)===1?'':'s')+' after the line':'the line itself ends the game')+'</small></button>').join('');};
 sel.addEventListener('change',()=>{sel.classList.toggle('on',!!sel.value);sel.title=sel.value?sel.selectedOptions[0].textContent+' (click to change)':'Find lines by how the game ends, when Stockfish plays on from the end of the line';show();});sel.addEventListener('click',()=>{if(sel.value&&$('results').hidden)show();});}

// ================= modes, links, toolbar =================
function setMode(m,carry){if(m===mode&&tr.ready)return;const from=tr.sel;tr.camu=CAMU;mode=m;tr=TREES[m];V=tr.V;CAMU=!!tr.camu;   // each tree keeps its own camera, and whether you moved it
 // the folding to your path belongs to one tree: switching trees moves it over, so the other tree is never left fully open
 if(ROUTE&&ROUTE.tree!==m)setRoute(carry&&from?nodeFor(from,m):tr.sel||tr.root,true);
 document.querySelectorAll('[data-mode]').forEach(b=>b.setAttribute('aria-pressed',String(b.dataset.mode===m)));
 if(!tr.ready){tr.ready=true;layout(tr);snap();fit(tr.root,true);}else{layout(tr);snap();}
 miniDirty=true;HOV=null;peek(null);
 if(carry&&from){const t=nodeFor(from,m);openPath(t);layout(tr);snap();select(t);focusNode(t,0.9);}
 else select(tr.sel||tr.root);draw();}
document.querySelectorAll('[data-mode]').forEach(b=>b.onclick=()=>setMode(b.dataset.mode,true));
function setNamed(on,keep){NAMED=on;REVEAL=new Set();revealPath();applyNamed();if(mode!=='m')setMode('m');
 let t=tr.sel||MROOT;if(on)while(!inView(t))t=t.parent;
 miniDirty=true;relayout();select(t,true);draw();
 if(!keep){if(!on&&!MLOADED){loadMasters.wait=true;loadMasters();toast('Loading '+EXT_N.toLocaleString()+' master moves…');}else toast(on?'Named positions only: '+LINES.length.toLocaleString()+' named lines.':'Every move: '+EXT.toLocaleString()+' master moves added to the named lines.');}}
function setHash(n){let h='';if(n&&n.kind!=='root'){if(n.tree==='n')h='#n='+encodeURIComponent(n.kind==='move'?'@'+n.shared[0]:n.full.join('|'));else h='#m='+uciOf(n).join('.');}
 try{history.replaceState(null,'',h||location.pathname+location.search);}catch(e){}
 if(setHash.t0==null)setHash.t0=document.title;document.title=h?panelTitle(n)+' · Chess Atlas':setHash.t0;}   // the tab and a bookmark name the position, like the link does
// #m=moves: a game from TimeSkipChess lands on its deepest named place (transpositions too)
const HASH0=location.hash;   // the link the page was opened with: a master move in it can only be found once they are loaded
function fromHash(raw){const h=decodeURIComponent((raw==null?location.hash:raw).slice(1));if(h.startsWith('n=')){return HK.get(h.slice(2))||null;}if(h.startsWith('m=')){const u=h.slice(2).split('.').filter(Boolean);return mnodeAll(u)||(u.length?myPlace({u}).node:null);}return null;}
function randomLine(){const L=LINES[Math.floor(Math.random()*LINES.length)],t=mode==='n'?L.nnode:L.mnode;hint(false);openPath(t);relayout();select(t);flyTo(t.x,t.y,Math.max(V.s,1),viewW()*0.4,H/2);}
$('tFit').onclick=()=>fit();$('tIn').onclick=()=>zoomBy(1.3);$('tOut').onclick=()=>zoomBy(1/1.3);
function unfoldAll(){setRoute(null);const n=NODES.filter(x=>x.tree===mode&&!(NAMED&&x.ext)).length;for(const x of NODES)if(x.tree===mode)x.open=true;relayout();fit();toast('Unfolded all '+n.toLocaleString()+' '+(mode==='n'?'names':'moves')+'. Scroll to zoom, drag to travel, or use the map in the corner.');}
/* Unfold all on the move tree asks how: every named line; the main line from the move you are on (at each step the move
   masters played most, else the first named one), as one line; or every move, named and master, as the 3D move web.
   Each with its size, so you are never kept to the named lines without knowing what else there is. The names tree just unfolds. */
let UF_PEND=false;
const ufFrom=()=>tr.sel&&tr.sel.tree==='m'&&!tr.sel.own&&!tr.sel.sf?tr.sel:tr.root;
$('tAll').onclick=()=>{if(mode!=='m')return unfoldAll();const named=NODES.filter(x=>x.tree==='m'&&!x.ext).length,f=ufFrom();
 $('ufNamed').textContent=LINES.length.toLocaleString()+' named lines, '+named.toLocaleString()+' moves';
 $('ufMain').textContent='From '+(f===tr.root?'the start':numbered(posSan(uciOf(f)))+'')+': the move masters played most, at every step'+(MLOADED?'':' (loads first)');
 $('ufWeb').textContent='All '+(named+EXT_N).toLocaleString()+' moves, named and master, as one web of positions';
 const d=$('unfoldDlg');d.querySelectorAll('[data-uf]').forEach(x=>x.classList.toggle('on',x.dataset.uf==='named'&&NAMED&&!ROUTE));d.showModal();};
// the 3D move web (web3dview.js): its file loads the first time; the line you are on shows in it, and a position clicked
// there opens in the tree
function openWeb3d(){const go=()=>window.ATLAS_WEB3D_OPEN({path:tr.sel&&tr.sel.tree==='m'?uciOf(tr.sel):[],san:u=>numbered(posSan(u)),board:(c,u)=>drawPos(c,u,u.length,false),mine:MY.on?MY.games.filter(g=>MY.side==='all'||g.c===MY.side).map(g=>g.u):null,
  onPick:u=>{const p=posAfter(u,u.length).p,k=posKey(p.toFEN());   // the web's way there can be a move order no tree line takes:
   let n=mnodeAll(u)||(k===posKey(Chess.START)?MROOT:(KEYS.get(k)||[]).filter(x=>!x.own&&!x.sf).sort((x,y)=>x.depth-y.depth)[0]);   // then the same position, its shortest line
   if(!n){BL=u.slice();BK=BL.length;TB=null;ownGrow();const P=placeOf(BL,BK);n=P.out==null&&P.n.tree==='m'?P.n:null;}   // a club position: played in as your own moves
   if(n){setRoute(null);goTo(n);}else toast('That position is not in the tree yet.');}});
 if(window.ATLAS_WEB3D_OPEN)return go();if(!window.ATLAS_WEB3D_SRC)return toast('The 3D move web is not in this build.');
 toast('Loading the 3D move web…');const sc=document.createElement('script');sc.src=window.ATLAS_WEB3D_SRC;sc.onload=go;sc.onerror=()=>toast('The 3D move web could not load. Check your connection.');document.head.appendChild(sc);}
// the main line: from f, at each step the move masters played most (a master move's games, or a named move's from
// tools/namedmasters.mjs), the first named move where masters have none
function mGames(c){if(c.ext)return c.ext.g;const r=MNAMED&&MNAMED[uciOf(c).join(' ')];return r?r[0]+r[1]+r[2]:0;}
function mainLine(f){let n=f;for(let i=0;i<80;i++){const ks=(n.allKids||n.kids).filter(k=>!k.own&&!k.sf);if(!ks.length)break;
  n=ks.reduce((a,b)=>mGames(b)>mGames(a)?b:a);}
 if(NAMED)setNamed(false,true);setRoute(n,false);relayout();select(n);fit();
 const from=f===tr.root?'the start':numbered(posSan(uciOf(f)));toast(n===f?'No moves are known after '+from+', so there is no main line from here.':'Main line from '+from+': '+(n.depth-f.depth)+' moves, the masters’ most-played at each step.');}
$('unfoldDlg').addEventListener('click',e=>{const d=$('unfoldDlg');if(e.target===d||e.target.closest('[data-close]')){d.close();return;}
 const b=e.target.closest('[data-uf]');if(!b)return;d.close();const k=b.dataset.uf;
 if(k==='named'){setRoute(null);if(!NAMED)setNamed(true,true);unfoldAll();return;}
 const go=k==='main'?(f=>()=>mainLine(f))(ufFrom()):openWeb3d;
 if(!MLOADED){UF_PEND=go;loadMasters();toast('Loading '+EXT_N.toLocaleString()+' master moves…');}else go();});
$('tFold').onclick=()=>{setRoute(null);for(const x of NODES)if(x.tree===mode)x.open=x.kind==='root';relayout();fit();};
$('tRandom').onclick=randomLine;$('tQuiz').onclick=()=>quizOpen();$('tPoster').onclick=()=>poster(null);
$('tColour').setAttribute('aria-pressed',String(COLOUR));
$('tNames').setAttribute('aria-pressed',String(MOVENAMES));
$('tNames').onclick=()=>{MOVENAMES=!MOVENAMES;store.set('atlas_movenames',MOVENAMES);$('tNames').setAttribute('aria-pressed',String(MOVENAMES));toast(MOVENAMES?'Opening names on moves: on':'Opening names on moves: off');draw();};
$('tColour').onclick=()=>{COLOUR=!COLOUR;store.set('atlas_colour',COLOUR);$('tColour').setAttribute('aria-pressed',String(COLOUR));miniDirty=true;draw();};
$('tTheme').onclick=()=>{const d=document.documentElement.classList.toggle('dark');TH=d?THEMES.dark:THEMES.light;store.set('atlas_theme',d?'dark':'light');miniDirty=true;draw();};
// dark unless you've picked light (the page head already set the class, so there's no white flash)
if(store.get('atlas_theme','dark')==='dark'){document.documentElement.classList.add('dark');TH=THEMES.dark;}
$('tHelp').onclick=()=>openDlg('help');
// the site box (heart, visitors, the site menu) lives at the foot of Menu; a phone moves the bar's tools into Menu too
{const box=$('siteStats');if(box)$('ddStats').replaceWith(box);
 const bar=document.querySelector('header .tools'),dd=$('hdMenu'),moved=[...bar.children].filter(x=>x.id!=='tNav'&&!x.classList.contains('ddw')),mark=document.createElement('div');mark.className='ddsep';
 const place=()=>{const phone=innerWidth<=600;if(phone&&moved[0].parentElement===bar){dd.prepend(...moved,mark);}else if(!phone&&moved[0].parentElement===dd){mark.remove();bar.prepend(...moved);}};
 place();addEventListener('resize',place);}
$('hTheme').onclick=()=>$('tTheme').click();   // phones: Light/dark lives in Help (no room in the toolbar)
function openDlg(id){const d=$(id);if(!d.open)d.showModal();}
document.querySelectorAll('dialog').forEach(d=>d.addEventListener('click',e=>{if(e.target===d)d.close();}));
document.querySelectorAll('[data-close]').forEach(b=>b.onclick=()=>b.closest('dialog').close());
let toastT=0;function toast(t){const el=$('toast');el.textContent=t;el.classList.add('on');clearTimeout(toastT);toastT=setTimeout(()=>el.classList.remove('on'),3600);}
let hinted=store.get('atlas_hinted',false);function hint(on){const el=$('hint');if(on===false){if(!hinted){hinted=true;store.set('atlas_hinted',true);}el.classList.add('off');}}
if(hinted)$('hint').classList.add('off');

// ================= poster: the open tree (or one branch) as a large PNG =================
function poster(n){n=n||tr.root;const only=new Set();(function walk(m){only.add(m);if(m.open)m.kids.forEach(walk);})(n);
 const b=bounds(n),g0=document.createElement('canvas').getContext('2d');let maxR=0,maxL=0;
 for(const m of only){const L=lab(m,1);g0.font=L.font;const leafy=!m.open||!m.kids.length;const w=g0.measureText(m.name).width+(leafy?g0.measureText(extraOf(m)).width:0);
  if(leafy)maxR=Math.max(maxR,m.x-b.x0+w+20);else if(m===n)maxL=w+20;}
 const pad=56,head=110,foot=50,w=Math.ceil(maxL+Math.max(maxR,b.x1-b.x0)+pad*2),h=Math.ceil(b.y1-b.y0+ROW*2+head+foot);
 let s=Math.min(2,16000/w,16000/h,Math.sqrt(1.2e8/(w*h)));
 const c=document.createElement('canvas');c.width=Math.round(w*s);c.height=Math.round(h*s);const g=c.getContext('2d');g.setTransform(s,0,0,s,0,0);
 const v={x:pad+maxL-b.x0,y:head+ROW-b.y0,s:1};const keepH=HOV;HOV=null;paint(g,v,w,h,{only});HOV=keepH;
 g.fillStyle=TH.text;g.textAlign='left';g.textBaseline='alphabetic';g.font='800 30px '+FF;g.fillText('CHESS ATLAS',pad,58);
 g.font='600 22px '+FF;g.fillStyle=TH.sel;g.fillText(titleOf(n)+(mode==='m'?'  ·  by moves':''),pad,90);
 g.font='500 14px '+FF;g.fillStyle=TH.sub;g.textAlign='right';g.fillText(n.count.toLocaleString()+' named lines'+(n.lo?' · ECO '+(n.lo===n.hi?n.lo:n.lo+'–'+n.hi):''),w-pad,58);
 g.fillText('Opening names: lichess-org/chess-openings (CC0)',w-pad,h-20);
 const name='chess-atlas-'+norm(titleOf(n)).replace(/[^a-z0-9]+/g,'-').replace(/^-|-$/g,'')+'.png';
 c.toBlob(bl=>{if(!bl){toast('This poster is too big for the browser. Fold some branches and try again.');return;}const a=document.createElement('a');a.href=URL.createObjectURL(bl);a.download=name;document.body.appendChild(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(a.href),4000);
  toast(s<0.55?'Saved '+name+'. It is huge, so the text is small: fold some branches, or save one branch from its panel, for a sharper poster.':'Saved '+name+' ('+c.width+' × '+c.height+').');},'image/png');}

// ================= Name that opening =================
const QZ={level:store.get('atlas_quiz_level','easy'),streak:0,best:store.get('atlas_quiz_best',{easy:0,hard:0}),cur:null,timer:0,done:false};
const famLines=new Map();for(const L of LINES){const f=family(L.name);if(!famLines.has(f))famLines.set(f,[]);famLines.get(f).push(L);}
const POP=[...famLines.entries()].filter(([f,ls])=>ls.length>=8).map(([f])=>f);
const pick=a=>a[Math.floor(Math.random()*a.length)];
function shuffle(a){for(let i=a.length-1;i>0;i--){const j=Math.floor(Math.random()*(i+1));[a[i],a[j]]=[a[j],a[i]];}return a;}
function quizNew(){$('qzTitle').textContent=QZ.level==='mine'?'My lines':'Name that opening';$('qzOpts').hidden=QZ.level==='mine';$('qzB').classList.toggle('play',QZ.level==='mine');
 if(QZ.level==='mine')return drillNew();
 const easy=QZ.level==='easy';let L,answer,opts;
 if(easy){const f=pick(POP);L=pick(famLines.get(f).filter(l=>l.uci.length>=3&&l.uci.length<=12))||famLines.get(f)[0];answer=f;
  const same=POP.filter(x=>x!==f&&famLines.get(x)[0].uci[0]===L.uci[0]),other=POP.filter(x=>x!==f&&!same.includes(x));
  opts=shuffle(same).slice(0,3);while(opts.length<3)opts.push(...shuffle(other.filter(x=>!opts.includes(x))).slice(0,3-opts.length));}
 else{const fams=[...famLines.entries()].filter(([f,ls])=>new Set(ls.map(l=>l.name)).size>=4).map(([f])=>f),f=pick(fams);
  L=pick(famLines.get(f).filter(l=>l.name.includes(':')));answer=L.name;const names=[...new Set(famLines.get(f).map(l=>l.name))].filter(x=>x!==answer);opts=shuffle(names).slice(0,3);}
 QZ.cur={L,answer,opts:shuffle([answer,...opts])};QZ.done=false;
 $('qzOpts').innerHTML=QZ.cur.opts.map((o,i)=>'<button type="button" data-qi="'+i+'"><kbd>'+(i+1)+'</kbd>'+esc(o)+'</button>').join('');
 $('qzMoves').textContent='';$('qzFb').textContent='';$('qzFb').className='qz-fb';$('qzNext').hidden=$('qzShow').hidden=true;
 $('qzAsk').textContent=easy?'Which opening is on the board?':'Which line is on the board, exactly?';
 // play the moves onto the board one by one
 clearInterval(QZ.timer);let k=0;const c=$('qzB');drawPos(c,L.uci,0,true);QZ.timer=setInterval(()=>{k++;drawPos(c,L.uci,k,true);if(k>=L.uci.length)clearInterval(QZ.timer);},matchMedia('(prefers-reduced-motion: reduce)').matches?1:260);
 quizScore();}
function quizScore(){$('qzScore').innerHTML='Streak <b>'+QZ.streak+'</b> · best <b>'+(QZ.best[QZ.level]||0)+'</b>';
 document.querySelectorAll('[data-level]').forEach(b=>b.setAttribute('aria-pressed',String(b.dataset.level===QZ.level)));}
function quizAnswer(i){if(QZ.done||!QZ.cur)return;QZ.done=true;const c=QZ.cur,ok=c.opts[i]===c.answer;clearInterval(QZ.timer);drawPos($('qzB'),c.L.uci,c.L.uci.length,true);
 $('qzOpts').querySelectorAll('button').forEach((b,j)=>{b.disabled=true;if(c.opts[j]===c.answer)b.classList.add('right');else if(j===i)b.classList.add('wrong');});
 if(ok){QZ.streak++;if(QZ.streak>QZ.best[QZ.level]){QZ.best[QZ.level]=QZ.streak;store.set('atlas_quiz_best',QZ.best);}}else QZ.streak=0;
 $('qzFb').textContent=(ok?'Right: ':'Not quite. The answer is ')+c.L.name+' ('+c.L.eco+').';$('qzFb').className='qz-fb '+(ok?'ok':'no');
 $('qzMoves').textContent=numbered(c.L.san);$('qzNext').hidden=$('qzShow').hidden=false;$('qzNext').focus();quizScore();}
function quizOpen(level){if(level){QZ.level=level;store.set('atlas_quiz_level',level);QZ.streak=0;}openDlg('quiz');quizNew();}
/* My lines: your own repertoire, from your games. Every position you have had at least twice with you to move, and
   where one move is yours at least half the time, is a card: the board shows it from your side and you play your
   usual move. Misses come back three cards later and stay likelier after that (kept on this device). */
const DRILL_MIN=2,DRILL_PLY=24,DRILL_AGAIN=3;
const DR={list:null,cur:null,sel:null,n:0,queue:[],stats:store.get('atlas_drill_v1',{})};
function drillBuild(){const m=new Map();
 MY.games.forEach(g=>{if(MY.side!=='all'&&g.c!==MY.side)return;
  for(let k=g.c==='w'?0:1;k<Math.min(g.u.length,DRILL_PLY);k+=2){const key=g.u.slice(0,k).join(' ');let e=m.get(key);if(!e)m.set(key,e={key,seq:g.u.slice(0,k),c:g.c,n:0,mv:new Map()});e.n++;e.mv.set(g.u[k],(e.mv.get(g.u[k])||0)+1);}});
 DR.list=[];for(const e of m.values()){if(e.n<DRILL_MIN)continue;const [u,c]=[...e.mv].sort((a,b)=>b[1]-a[1])[0];if(c*2>=e.n){e.best=u;e.bestN=c;DR.list.push(e);}}
 DR.games=MY.games;}
function drillPick(){DR.n++;const q=DR.queue.findIndex(x=>x.at<=DR.n);if(q>=0)return DR.queue.splice(q,1)[0].e;
 const w=e=>{const s=DR.stats[e.key]||{r:0,w:0};return (e===DR.cur||DR.queue.some(x=>x.e===e))&&DR.list.length>1+DR.queue.length?0:Math.sqrt(e.n)*(s.w+1)/(s.r+1);};
 let x=Math.random()*DR.list.reduce((a,e)=>a+w(e),0);for(const e of DR.list){x-=w(e);if(x<=0)return e;}return DR.list[0];}
const drillName=seq=>{const P=placeOf(seq,seq.length);if(P.out!=null||!P.n)return '';const l=lineAt(P.n),a=l?null:namedAbove(P.n);return l?l.name:a?family(lineAt(a).name):'';};
function drillShow(fills){const e=DR.cur,u=e.seq.concat(DR.done?[DR.done]:[]);drawPos($('qzB'),u,u.length,true,fills,e.c==='b');}
function drillNew(){QZ.cur=null;QZ.done=false;DR.sel=null;DR.done=null;clearInterval(QZ.timer);
 $('qzFb').textContent='';$('qzFb').className='qz-fb';$('qzNext').hidden=$('qzShow').hidden=true;$('qzMoves').textContent='';
 if(DR.games!==MY.games||!DR.list)drillBuild();
 const c=$('qzB'),x=c.getContext('2d');
 if(!DR.list.length){x.clearRect(0,0,c.width,c.height);SKIN.paint(x,0,0,c.width);DR.cur=null;
  $('qzAsk').innerHTML=MY.games.length?'Not enough of your games yet: a position needs to come up at least twice. Load more games, then come back.':'My lines are the moves you play in your own games. Load your games first.';
  $('qzShow').textContent='Load my games';$('qzShow').hidden=false;quizScore();return;}
 const e=DR.cur=drillPick(),nm=drillName(e.seq);
 $('qzAsk').innerHTML='You are <b>'+(e.c==='w'?'White':'Black')+'</b>'+(nm?' in the '+esc(nm):'')+'. What do you play here?';
 $('qzMoves').textContent=e.seq.length?numbered(posSan(e.seq)):'The start position';
 // the moves to here play in, the last few quickly, so you see how the position came about
 let k=Math.max(0,e.seq.length-4);const go=()=>{drawPos(c,e.seq,k,true,null,e.c==='b');if(k>=e.seq.length)clearInterval(QZ.timer);k++;};go();
 QZ.timer=setInterval(go,matchMedia('(prefers-reduced-motion: reduce)').matches?1:220);quizScore();}
function drillAnswer(u){const e=DR.cur;if(!e||DR.done)return;clearInterval(QZ.timer);DR.done=u;QZ.done=true;
 const ok=u===e.best,s=DR.stats[e.key]||(DR.stats[e.key]={r:0,w:0});ok?s.r++:s.w++;store.set('atlas_drill_v1',DR.stats);
 if(ok){QZ.streak++;if(QZ.streak>(QZ.best.mine||0)){QZ.best.mine=QZ.streak;store.set('atlas_quiz_best',QZ.best);}}else{QZ.streak=0;DR.queue.push({e,at:DR.n+DRILL_AGAIN});}
 const san=v=>posSan(e.seq.concat(v)).slice(-1)[0],yours=e.mv.get(u)||0,P=placeOf(e.seq,e.seq.length);
 const mk=P.out==null&&P.n?(P.n.allKids||baseKids(P.n)).filter(k=>!k.own&&!k.sf).map(k=>[k,mstat(k)?mstat(k).g:0]).filter(a=>a[1]>0).sort((a,b)=>b[1]-a[1])[0]:null;
 const best=[[e.best.slice(0,2),'rgba(129,182,76,.6)'],[e.best.slice(2,4),'rgba(129,182,76,.6)']];
 if(ok)drillShow(best);else{DR.done=e.best;drillShow([...best,[u.slice(0,2),'rgba(250,65,45,.45)'],[u.slice(2,4),'rgba(250,65,45,.45)']]);}
 $('qzFb').textContent=ok?'Right: '+san(e.best)+', your move here in '+e.bestN+' of '+e.n+' games.':'You usually play '+san(e.best)+' here ('+e.bestN+' of '+e.n+' games)'+(yours?'; '+san(u)+' in '+yours+'.':'.');
 $('qzFb').className='qz-fb '+(ok?'ok':'no');
 $('qzMoves').textContent=(e.seq.length?numbered(posSan(e.seq))+' ':'')+(mk&&mk[0].u!==e.best?'· Masters play '+mk[0].san+' most here ('+mk[1].toLocaleString()+' games).':mk?'· Masters play '+san(e.best)+' most here too.':'');
 $('qzShow').textContent='Show in the atlas';$('qzNext').hidden=$('qzShow').hidden=false;$('qzNext').focus();quizScore();}
// the drill's board: tap your piece, then where it goes (or drag it there)
{const c=$('qzB');let down=null;
 const at=ev=>{const r=c.getBoundingClientRect(),f=Math.floor((ev.clientX-r.left)/r.width*8),y=Math.floor((ev.clientY-r.top)/r.height*8);if(f<0||f>7||y<0||y>7)return null;const fl=DR.cur&&DR.cur.c==='b';return 'abcdefgh'[fl?7-f:f]+(fl?y+1:8-y);};
 const mine=sq=>{const p=posAfter(DR.cur.seq,DR.cur.seq.length).p,v=p.b[(+sq[1]-1)*16+sq.charCodeAt(0)-97];return v&&(v>0)===(DR.cur.c==='w');};
 const sel=sq=>{DR.sel=sq;drillShow(sq?[[sq,'rgba(246,246,105,.75)']]:null);};
 const tryMove=(a,b)=>{const p=posAfter(DR.cur.seq,DR.cur.seq.length).p;const m=Chess.findMove(p,a+b)||Chess.findMove(p,a+b+'q');if(!m)return false;drillAnswer(Chess.moveUci(m));return true;};
 c.addEventListener('pointerdown',ev=>{if(QZ.level!=='mine'||!DR.cur||DR.done)return;const sq=at(ev);if(!sq)return;ev.preventDefault();
  if(DR.sel&&DR.sel!==sq&&!mine(sq)){if(!tryMove(DR.sel,sq))sel(null);return;}
  if(mine(sq)){sel(sq);down=sq;}else sel(null);});
 c.addEventListener('pointerup',ev=>{if(!down)return;const a=down;down=null;const sq=at(ev);if(sq&&sq!==a&&DR.cur&&!DR.done)tryMove(a,sq);});}
$('qzOpts').addEventListener('click',e=>{const b=e.target.closest('[data-qi]');if(b)quizAnswer(+b.dataset.qi);});
$('qzNext').onclick=quizNew;
$('qzShow').onclick=()=>{if(QZ.level==='mine'){$('quiz').close();if(!DR.cur)return mineOpenDlg();showLine(DR.cur.seq.concat(DR.cur.best));return;}const L=QZ.cur&&QZ.cur.L;if(!L)return;$('quiz').close();const t=mode==='n'?L.nnode:L.mnode;openPath(t);relayout();select(t);flyTo(t.x,t.y,Math.max(V.s,1),viewW()*0.4,H/2);};
document.querySelectorAll('[data-level]').forEach(b=>b.onclick=()=>{QZ.level=b.dataset.level;store.set('atlas_quiz_level',QZ.level);QZ.streak=0;quizNew();});
$('quiz').addEventListener('keydown',e=>{if(/^[1-4]$/.test(e.key)){quizAnswer(+e.key-1);}else if((e.key==='Enter'||e.key===' ')&&QZ.done&&document.activeElement===$('qzNext')){}else if(e.key==='n'&&QZ.done)quizNew();});
$('quiz').addEventListener('close',()=>clearInterval(QZ.timer));

// ================= start =================
for(const e of document.querySelectorAll('[data-mastern]'))e.textContent=EXT_N.toLocaleString();
{let MV=EXT_N;(function walk(m){for(const x of m.allKids||m.kids){if(!x.ext&&!x.own)MV++;walk(x);}})(MROOT);   // the atlas's own moves: yours are not counted
 $('stat').textContent=MV.toLocaleString()+' moves · '+LINES.length.toLocaleString()+' named lines · '+FAMS+' openings';   // short: the toolbar must fit a laptop screen
 $('stat').title=MV.toLocaleString()+' moves in the tree: '+LINES.length.toLocaleString()+' named lines in '+FAMS+' openings, and '+EXT_N.toLocaleString()+' more moves from master games';}
$('helpStats').textContent=LINES.length.toLocaleString()+' named lines, '+FAMS+' openings, '+NROOT.kids.length+' first moves, '+(NODES.length-2).toLocaleString()+' points in the two trees.';
resize();
{const t=fromHash();TREES.n.ready=true;layout(TREES.n);snap();fit(NROOT,true);
 if(t&&t.ext&&NAMED){NAMED=false;applyNamed();}
 if(t){setMode(t.tree);openPath(t);if(t.kids.length)t.open=true;layout(tr);snap();select(t);const s=Math.max(V.s,1);V.s=s;V.x=viewW()*0.4-t.x*s;V.y=H/2-t.y*s;hint(false);}
 else{setMode('m');select(MROOT);$('panel').classList.remove('on');miniDirty=true;}}   // the start: the tree and the board alone; a click on any name opens the panel
const START_SEL=tr.sel;
if(innerWidth<=900)$('panel').classList.remove('on');if(STACK())liveCam(tr.sel||tr.root);   // a phone opens on the board and the tree; the panel comes up when you pick a move   // opens on the move tree: the whole thing, master moves included
addEventListener('hashchange',()=>{const t=fromHash();if(t&&t!==tr.sel)goTo(t);});
// the master moves, once the page is up and idle: kept on the device they arrive at once, and running a file that size
// takes a few seconds on a phone, so it waits until the page has been painted and nothing else is going on
(function later(){const go=()=>('requestIdleCallback'in window?requestIdleCallback(()=>loadMasters(),{timeout:4000}):setTimeout(loadMasters,1500));
 if(document.readyState==='complete')setTimeout(go,800);else addEventListener('load',()=>setTimeout(go,800),{once:true});})();
draw();
// ================= Daily challenge =================
/* Five positions a day, the same for everyone: the day number seeds the picks, so there is no server. Rounds 1-3 name
   the opening, rounds 4-5 the exact line. One answer each. The result shares as coloured squares, no spoilers. */
const DY_D0=new Date(2026,11,2);   // day #1
const dayNo=(d=new Date())=>Math.round((new Date(d.getFullYear(),d.getMonth(),d.getDate())-DY_D0)/864e5)+1;
function rng(seed){let a=seed>>>0;return()=>{a=(a+0x6D2B79F5)>>>0;let t=a;t=Math.imul(t^t>>>15,t|1);t^=t+Math.imul(t^t>>>7,t|61);return((t^t>>>14)>>>0)/4294967296;};}
const HARDF=[...famLines.entries()].filter(([f,ls])=>new Set(ls.map(l=>l.name)).size>=4).map(([f])=>f);
// days already played keep their five when the list of lines grows (2 December 2026: 3,177 to 3,865 lines)
const DY_FROZEN={"1":[{"u":"e2e4 c7c5 g1f3 a7a6 c2c4 d7d6","answer":"Sicilian Defense","hard":false,"opts":["French Defense","Sicilian Defense","Latvian Gambit","Pirc Defense"]},{"u":"e2e4 e7e5 f2f4 e5f4 g1f3 g7g5 h2h4 g5g4 f3e5 g8f6 d2d4","answer":"King's Gambit Accepted","hard":false,"opts":["King's Gambit Accepted","Caro-Kann Defense","Petrov's Defense","Sicilian Defense"]},{"u":"e2e4 e7e5 b1c3 b8c6 f2f4 e5f4 d2d4 d8h4 e1e2 b7b6","answer":"Vienna Gambit, with Max Lange Defense","hard":false,"opts":["Latvian Gambit","Ruy Lopez","Scotch Game","Vienna Gambit, with Max Lange Defense"]},{"u":"e2e4 e7e5 g1f3 b8c6 f1c4 f8c5 c2c3 g8f6 d2d4 e5d4 c3d4 c5b4 c1d2 f6e4 d2b4 c6b4 c4f7 e8f7 d1b3 d7d5 f3e5 f7f6 f2f3","answer":"Italian Game: Giuoco Piano, Krause Variation","hard":true,"opts":["Italian Game: Giuoco Piano, Therkatz-Herzog Variation","Italian Game: Scotch Gambit, Anderssen Attack","Italian Game: Evans Gambit, Compromised Defense","Italian Game: Giuoco Piano, Krause Variation"]},{"u":"d2d4 g8f6 c2c4 d7d6 g1f3 c7c6","answer":"Old Indian Defense: Czech Variation, with Nf3","hard":true,"opts":["Old Indian Defense: Tartakower-Indian","Old Indian Defense: Normal Variation","Old Indian Defense: Ukrainian Variation","Old Indian Defense: Czech Variation, with Nf3"]}]};
function dailySet(n){if(DY_FROZEN[n])return DY_FROZEN[n].map(x=>({L:LINES.find(l=>l.uci.join(' ')===x.u),answer:x.answer,hard:x.hard,opts:x.opts.slice()}));const r=rng(Math.imul(n,2654435761)+12345),pk=a=>a[Math.floor(r()*a.length)],sh=a=>{a=a.slice();for(let i=a.length-1;i>0;i--){const j=Math.floor(r()*(i+1));[a[i],a[j]]=[a[j],a[i]];}return a;};
 const out=[],usedF=new Set();
 for(let i=0;i<5;i++){const hard=i>=3;let f,L,answer,opts,guard=0;
  do{f=pk(hard?HARDF:POP);guard++;}while(usedF.has(f)&&guard<50);usedF.add(f);
  if(!hard){const pool=famLines.get(f).filter(l=>l.uci.length>=(i===0?3:5)&&l.uci.length<=(i===0?8:14));L=pool.length?pk(pool):famLines.get(f)[0];answer=f;
   const same=POP.filter(x=>x!==f&&famLines.get(x)[0].uci[0]===L.uci[0]),other=POP.filter(x=>x!==f&&!same.includes(x));
   opts=sh(same).slice(0,3);if(opts.length<3)opts.push(...sh(other).slice(0,3-opts.length));}
  else{const pool=famLines.get(f).filter(l=>l.name.includes(':'));L=pool.length?pk(pool):famLines.get(f)[0];answer=L.name;
   opts=sh([...new Set(famLines.get(f).map(l=>l.name))].filter(x=>x!==answer)).slice(0,3);}
  out.push({L,answer,hard,opts:sh([answer,...opts])});}
 return out;}
const DY={n:0,set:null,res:[],timer:0,done:false};
const dyKey='atlas_daily_v1';   // {n, res:[1,0,..], hist:{day:score}}
function dyLoad(){const d=store.get(dyKey,{});return {n:d.n||0,res:Array.isArray(d.res)?d.res:[],hist:d.hist&&typeof d.hist==='object'?d.hist:{}};}
function dySave(){const d=dyLoad();d.n=DY.n;d.res=DY.res;if(DY.res.length===5)d.hist[DY.n]=DY.res.filter(Boolean).length;store.set(dyKey,d);}
function dyBadge(){const d=dyLoad();$('tDaily').classList.toggle('done',d.n===dayNo()&&d.res.length===5);}
function dailyOpen(){const n=dayNo();if(DY.n!==n){DY.n=n;DY.set=dailySet(n);const d=dyLoad();DY.res=d.n===n?d.res.slice(0,5):[];}
 $('dyTitle').textContent='Daily challenge #'+n;openDlg('daily');DY.res.length>=5?dyFinish():dyRound();}
function dyPips(){$('dyPips').innerHTML=[0,1,2,3,4].map(i=>'<i class="'+(i<DY.res.length?(DY.res[i]?'ok':'no'):i===DY.res.length&&DY.res.length<5?'now':'')+'"></i>').join('');}
function dyRound(){const i=DY.res.length,c=DY.set[i];DY.done=false;$('dyPlay').hidden=false;$('dyDone').hidden=true;dyPips();
 $('dyRound').innerHTML='Position <b>'+(i+1)+'</b> of 5 · '+(c.hard?'<b>hard</b>: the exact line':'name the opening');
 $('dyAsk').textContent=c.hard?'Which line is on the board, exactly?':'Which opening is on the board?';
 $('dyOpts').innerHTML=c.opts.map((o,k)=>'<button type="button" data-di="'+k+'"><kbd>'+(k+1)+'</kbd>'+esc(o)+'</button>').join('');
 $('dyMoves').textContent='';$('dyFb').textContent='';$('dyFb').className='qz-fb';$('dyNext').hidden=true;
 clearInterval(DY.timer);let k=0;const cv=$('dyB'),L=c.L;drawPos(cv,L.uci,0,true);
 DY.timer=setInterval(()=>{k++;drawPos(cv,L.uci,k,true);if(k>=L.uci.length)clearInterval(DY.timer);},matchMedia('(prefers-reduced-motion: reduce)').matches?1:260);}
function dyAnswer(k){if(DY.done||DY.res.length>=5)return;DY.done=true;const c=DY.set[DY.res.length],ok=c.opts[k]===c.answer;clearInterval(DY.timer);drawPos($('dyB'),c.L.uci,c.L.uci.length,true);
 $('dyOpts').querySelectorAll('button').forEach((b,j)=>{b.disabled=true;if(c.opts[j]===c.answer)b.classList.add('right');else if(j===k)b.classList.add('wrong');});
 DY.res.push(ok?1:0);dySave();dyPips();dyBadge();
 $('dyFb').textContent=(ok?'Right: ':'Not quite. The answer is ')+c.L.name+' ('+c.L.eco+').';$('dyFb').className='qz-fb '+(ok?'ok':'no');
 $('dyMoves').textContent=numbered(c.L.san);$('dyNext').innerHTML=DY.res.length<5?'Next <kbd>N</kbd>':'See your result';$('dyNext').hidden=false;$('dyNext').focus();}
function dyStreak(hist){let s=0,n=dayNo();if(hist[n]==null)n--;while(hist[n]!=null){s++;n--;}return s;}
function dyLeft(){const now=new Date(),m=new Date(now.getFullYear(),now.getMonth(),now.getDate()+1),mins=Math.max(1,Math.round((m-now)/6e4));return 'in '+(mins>=60?Math.floor(mins/60)+' h '+(mins%60)+' min':mins+' min');}
function dyShareText(){return 'Chess Atlas Daily #'+DY.n+'  '+DY.res.filter(Boolean).length+'/5\n'+DY.res.map(x=>x?'\u{1F7E9}':'\u{1F7E5}').join('')+'\nthe-chess-atlas.github.io/#daily';}
function dyFinish(){clearInterval(DY.timer);$('dyPlay').hidden=true;$('dyDone').hidden=false;dyPips();const sc=DY.res.filter(Boolean).length;
 $('dyScore').innerHTML=sc+' / 5<small>'+['Tough one. Tomorrow is a new five.','A start. The list below shows them all.','Not bad at all.','Good eye.','Excellent. One away from perfect.','Perfect. Every one of them.'][sc]+'</small>';
 $('dyShare').textContent=dyShareText();$('dyLeft').textContent=dyLeft();
 $('dyList').innerHTML=DY.set.map((c,i)=>'<li class="'+(DY.res[i]?'ok':'no')+'"><button type="button" data-dshow="'+i+'" title="Show it in the atlas">'+esc(c.L.name)+'</button><i>'+(DY.res[i]?'right':'missed')+'</i></li>').join('');
 const h=dyLoad().hist,played=Object.keys(h).length,avg=played?Object.values(h).reduce((a,b)=>a+b,0)/played:0;
 $('dyStats').innerHTML='<div><b>'+played+'</b><span>days played</span></div><div><b>'+dyStreak(h)+'</b><span>day streak</span></div><div><b>'+(Math.round(avg*10)/10)+'</b><span>average score</span></div>';}
$('tDaily').onclick=dailyOpen;
$('dyOpts').addEventListener('click',e=>{const b=e.target.closest('[data-di]');if(b)dyAnswer(+b.dataset.di);});
$('dyNext').onclick=()=>{DY.res.length>=5?dyFinish():dyRound();};
$('dyCopy').onclick=()=>{const t=dyShareText(),fail=()=>toast('Could not copy. Select the result and copy it by hand.'),done=()=>{$('dyCopy').textContent='Copied';setTimeout(()=>$('dyCopy').textContent='Copy result',1500);};
 if(navigator.clipboard)navigator.clipboard.writeText(t).then(done,fail);else fail();};
$('dyList').addEventListener('click',e=>{const b=e.target.closest('[data-dshow]');if(!b)return;const L=DY.set[+b.dataset.dshow].L;$('daily').close();
 const t=mode==='n'?L.nnode:L.mnode;openPath(t);relayout();select(t);flyTo(t.x,t.y,Math.max(V.s,1),viewW()*0.4,H/2);});
$('daily').addEventListener('keydown',e=>{if(/^[1-4]$/.test(e.key)&&!$('dyPlay').hidden)dyAnswer(+e.key-1);else if((e.key==='n'||e.key==='N')&&DY.done&&!$('dyNext').hidden)$('dyNext').click();});
$('daily').addEventListener('close',()=>clearInterval(DY.timer));
dyBadge();setInterval(dyBadge,60000);   // a new day brings the dot back
if(DY_START)setTimeout(dailyOpen,400);
// ================= your games on the map =================
// Your finished games, placed on the tree: each game walks the move tree as far as the named lines go (a move order
// that transposes back in counts too), and every node on the way gets the game. The name tree gets it at the deepest
// named opening the game reached. Only finished games are read: nothing here can help during a game.
const MY_SCORE=x=>x>=.55?'#2f9e6e':x>=.45?'#c99a1e':'#d6496b';
const MY_DRAW=/^(agreed|repetition|stalemate|insufficient|50move|timevsinsufficient)$/;
// a SAN move in a position, without building every move's SAN (fast enough for a thousand games)
function sanMove(p,s){s=s.replace(/[+#!?]+$/,'').replace(/0/g,'O');const L=p.legal();
 if(s==='O-O'||s==='O-O-O'){for(const m of L)if((m>>17)&2){const f=m&127,t=(m>>7)&127;if((t>f)===(s==='O-O'))return m;}return 0;}
 const q=s.match(/^([NBRQK])?([a-h])?([1-8])?x?([a-h][1-8])(?:=?([NBRQ]))?$/);if(!q)return 0;
 const pc=q[1]?' PNBRQK'.indexOf(q[1]):1,to=(q[4].charCodeAt(1)-49)*16+(q[4].charCodeAt(0)-97),pr=q[5]?' pnbrqk'.indexOf(q[5].toLowerCase()):0;
 for(const m of L){const f=m&127;if(((m>>7)&127)!==to||Math.abs(p.b[f])!==pc||((m>>14)&7)!==pr)continue;
  if(q[2]&&'abcdefgh'[f&7]!==q[2])continue;if(q[3]&&String((f>>4)+1)!==q[3])continue;return m;}return 0;}
const MY_PLIES=40;   // deeper than any named line
function sansToUci(list){const p=Chess.Pos.fromFEN(Chess.START),u=[];for(const s of list){if(u.length>=MY_PLIES)break;const m=sanMove(p,s);if(!m)break;u.push(Chess.moveUci(m));p.make(m);}return u;}
function pgnMoves(t){return t.replace(/\{[^}]*\}/g,' ').replace(/;[^\n]*/g,' ').replace(/\([^()]*\)/g,' ').replace(/\([^()]*\)/g,' ').replace(/\$\d+/g,' ')
 .replace(/\d+\.(\.\.)?/g,' ').split(/\s+/).filter(w=>w&&!/^(1-0|0-1|1\/2-1\/2|\*)$/.test(w));}
const pgnBody=t=>t.replace(/^\s*\[\w+\s+"[^"\n]*"\]\s*$/gm,' ');   // the moves: every tag line out (clock comments carry [ ] too)
function pgnTags(t){const o={};for(const m of t.matchAll(/\[(\w+)\s+"([^"]*)"\]/g))o[m[1]]=m[2];return o;}
// where a game sits: the deepest move-tree node it reaches, and how many of its moves are on the map
function myPlace(g){const p=Chess.Pos.fromFEN(Chess.START);let cur=MROOT,deep=MROOT,bk=0;
 for(let k=0;k<g.u.length;k++){const m=Chess.findMove(p,g.u[k]);if(!m)break;p.make(m);
  let nx=cur&&cur.km?cur.km.get(g.u[k]):null;
  if(!nx){const a=KEYS.get(posKey(p.toFEN()));nx=a?a.find(x=>!x.own&&!x.sf)||null:null;}   // your games land on theory, not on moves you played on the board
  cur=nx;if(cur){deep=cur;bk=k+1;}}
 return {node:deep,bk};}
function myTally(){for(const n of NODES)n.my=null;MY.total=0;MY.score=0;const add=(n,g,i)=>{const s=n.my||(n.my={g:0,w:0,d:0,l:0,ids:[]});s.g++;s[g.r===1?'w':g.r===0?'l':'d']++;s.ids.push(i);};
 MY.games.forEach((g,i)=>{if(MY.side!=='all'&&g.c!==MY.side)return;if(!g.at)g.at=myPlace(g);MY.total++;MY.score+=g.r;
  for(let m=g.at.node;m;m=m.parent)add(m,g,i);
  for(let m=nodeFor(g.at.node,'n');m;m=m.parent)add(m,g,i);});
 miniDirty=true;}
const myPct=s=>(s.w+s.d/2)/s.g;
function myTag(n){const s=MY.on&&n.my;if(!s||!s.g)return '';return s.g+(s.g===1?' game ':' games ')+Math.round(myPct(s)*100)+'%';}
function myBar(s){const w=s.w/s.g*100,d=s.d/s.g*100;return '<span class="mn-bar" title="'+s.w+' won, '+s.d+' drawn, '+s.l+' lost"><i style="width:'+w+'%;background:var(--ok)"></i><i style="width:'+d+'%;background:var(--muted)"></i><i style="flex:1;background:var(--no)"></i></span>';}
function myWDL(s){return s.w+' won, '+s.d+' drawn, '+s.l+' lost';}
// the panel: your games through this name or move
function mineRender(n){const el=$('pMine');if(!el)return;const s=MY.on&&n&&n.my;if(!s||!s.g){el.innerHTML='';return;}
 const ids=s.ids.slice().sort((a,b)=>(MY.games[b].d||0)-(MY.games[a].d||0)).slice(0,6);
 const out=i=>{const g=MY.games[i];if(g.at.bk>=g.u.length)return 'on the map to move '+Math.ceil(g.u.length/2);const p=Chess.Pos.fromFEN(Chess.START);for(let k=0;k<g.at.bk;k++)p.make(Chess.findMove(p,g.u[k]));
  const m=Chess.findMove(p,g.u[g.at.bk]);return m?'left the map with '+plyLabel(g.at.bk,Chess.san(p,m)):'';};
 const res=g=>g.r===1?'<b class="mn-w">Won</b>':g.r===0?'<b class="mn-l">Lost</b>':'<b class="mn-d">Drew</b>';
 el.innerHTML='<h3>Your games here</h3><div class="mn-sum"><b style="color:'+MY_SCORE(myPct(s))+'">'+Math.round(myPct(s)*100)+'%</b> from '+s.g+(s.g===1?' game':' games')+' · '+myWDL(s)+myBar(s)+'</div>'+
  '<ul class="mn-games">'+ids.map(i=>{const g=MY.games[i],who=esc((g.c==='w'?'White':'Black')+' vs '+(g.o||'?')+(g.oe?' ('+g.oe+')':''));
   return '<li>'+res(g)+(g.url?'<a href="'+esc(g.url)+'" target="_blank" rel="noopener">'+who+'</a>':'<span>'+who+'</span>')+'<small>'+(g.d?new Date(g.d).toLocaleDateString(undefined,{day:'numeric',month:'short',year:'numeric'})+' · ':'')+esc(out(i))+'</small></li>';}).join('')+'</ul>'+
  (s.g>ids.length?'<p class="note">and '+(s.g-ids.length)+' more</p>':'');}
// ---- fetching ----
function myStatus(t,bad){const e=$('mnStatus');e.textContent=t;e.classList.toggle('bad',!!bad);}
async function myFetchChesscom(user,max){const base='https://api.chess.com/pub/player/'+encodeURIComponent(user.toLowerCase());
 const r=await fetch(base+'/games/archives');if(r.status===404)throw new Error('Chess.com has no player called "'+user+'".');if(!r.ok)throw new Error('Chess.com answered '+r.status+'. Try again in a minute.');
 const arch=((await r.json()).archives||[]).slice().reverse(),out=[];
 for(const a of arch){if(out.length>=max)break;const mo=a.slice(-7).replace('/','-');myStatus('Fetching '+new Date(mo+'-15').toLocaleDateString(undefined,{month:'long',year:'numeric'})+' from Chess.com… '+out.length+' games so far');
  const j=await (await fetch(a)).json().catch(()=>({games:[]}));
  for(const g of (j.games||[]).slice().reverse()){if(out.length>=max)break;if(g.rules!=='chess'||!g.pgn)continue;const t=pgnTags(g.pgn);if(t.SetUp==='1'||t.FEN)continue;
   const me=String(g.white&&g.white.username||'').toLowerCase()===user.toLowerCase()?'w':'b',mine=me==='w'?g.white:g.black,opp=me==='w'?g.black:g.white;
   const r1=mine.result==='win'?1:MY_DRAW.test(mine.result)?.5:0;
   out.push({u:sansToUci(pgnMoves(pgnBody(g.pgn))),c:me,r:r1,url:g.url,o:opp.username,oe:opp.rating,d:g.end_time*1000});}}
 return out;}
async function myFetchLichess(user,max,tok){const r=await fetch('https://lichess.org/api/games/user/'+encodeURIComponent(user)+'?max='+max+'&moves=true&opening=false&finished=true',{headers:{Accept:'application/x-ndjson',Authorization:'Bearer '+tok}});
 if(r.status===401)throw new Error('Lichess did not accept that token. Make a new one (no boxes ticked) and paste it again.');if(r.status===404)throw new Error('Lichess has no player called "'+user+'", or the token is missing.');if(r.status===429)throw new Error('Lichess asks to wait a minute before the next fetch.');if(!r.ok)throw new Error('Lichess answered '+r.status+'.');
 const rd=r.body.getReader(),dec=new TextDecoder(),out=[];let buf='';
 const take=line=>{if(!line.trim())return;let g;try{g=JSON.parse(line);}catch(e){return;}if(g.variant!=='standard'||g.initialFen||!g.moves)return;
  const W=g.players&&g.players.white||{},B=g.players&&g.players.black||{},wn=(W.user&&W.user.name||'').toLowerCase(),me=wn===user.toLowerCase()?'w':'b',opp=me==='w'?B:W;
  const r1=!g.winner?.5:(g.winner==='white')===(me==='w')?1:0;
  out.push({u:sansToUci(g.moves.split(' ')),c:me,r:r1,url:'https://lichess.org/'+g.id+(me==='b'?'/black':''),o:opp.user?opp.user.name:(opp.aiLevel?'Stockfish level '+opp.aiLevel:'Anonymous'),oe:opp.rating,d:g.createdAt});};
 for(;;){const {done,value}=await rd.read();if(done)break;buf+=dec.decode(value,{stream:true});const parts=buf.split('\n');buf=parts.pop();parts.forEach(take);myStatus('Fetching from Lichess… '+out.length+' games so far');}
 take(buf);return out;}
function myFromPgn(text,user){const games=text.replace(/\r/g,'').split(/\n\s*\n(?=\s*\[)/).map(t=>({t,tags:pgnTags(t)})).filter(x=>x.tags.White||x.tags.Black);
 if(!games.length)throw new Error('No games found in that file. It should be a .pgn file.');
 let me=user.trim().toLowerCase();
 if(!me){const c=new Map();for(const x of games)for(const n of [x.tags.White,x.tags.Black])if(n)c.set(n.toLowerCase(),(c.get(n.toLowerCase())||0)+1);me=[...c].sort((a,b)=>b[1]-a[1])[0][0];}
 const out=[];for(const x of games){const T=x.tags;if(T.FEN||(T.Variant&&!/standard/i.test(T.Variant)))continue;const w=(T.White||'').toLowerCase()===me,b=(T.Black||'').toLowerCase()===me;if(!w&&!b)continue;
  const res=T.Result;if(!/^(1-0|0-1|1\/2-1\/2)$/.test(res||''))continue;const c=w?'w':'b';
  const d=Date.parse((T.UTCDate||T.Date||'').replace(/\./g,'-'))||0;
  out.push({u:sansToUci(pgnMoves(pgnBody(x.t))),c,r:res==='1/2-1/2'?.5:(res==='1-0')===(c==='w')?1:0,url:T.Link||(/^https?:/.test(T.Site||'')?T.Site:''),o:w?T.Black:T.White,oe:w?T.BlackElo:T.WhiteElo,d});}
 if(!out.length)throw new Error('None of the games in that file were played by "'+me+'". Type your name as it is in the file.');
 return {games:out,me};}
function mySave(){store.set('atlas_mine_v1',{src:MY.src,user:MY.user,side:MY.side,on:MY.on,max:MY.max,when:MY.when,games:MY.games.map(g=>({u:g.u.join(' '),c:g.c,r:g.r,url:g.url,o:g.o,oe:g.oe,d:g.d}))});}
function myLoad(){const s=store.get('atlas_mine_v1',null);if(!s||!s.games)return;Object.assign(MY,{src:s.src||'chesscom',user:s.user||'',side:s.side||'all',on:s.on!==false,max:s.max||300,when:s.when||0});
 MY.games=s.games.map(g=>Object.assign({},g,{u:g.u?g.u.split(' '):[]}));myTally();}
function myUse(list,label){if(!list.length)throw new Error('No finished standard games found'+(label?' for '+label:'')+'.');list.sort((a,b)=>(b.d||0)-(a.d||0));MY.games=list;MY.on=true;MY.when=Date.now();myStatus('');myTally();mySave();mineDlg();draw();if(tr.sel)select(tr.sel);
 $('tMine').classList.add('on');}
async function myGo(){const src=MY.src,user=$('mnUser').value.trim(),max=+$('mnMax').value;MY.max=max;
 if(src==='pgn'){$('mnFile').click();return;}
 if(!user){myStatus('Type your username first.',true);$('mnUser').focus();return;}
 const tok=$('mnTok').value.trim();if(src==='lichess'&&!tok){myStatus('Lichess needs a token to list games: make one with the link below (no boxes ticked) and paste it.',true);$('mnTok').focus();return;}
 if(src==='lichess')store.set('atlas_li_tok',tok);
 $('mnGo').disabled=true;MY.user=user;
 try{const list=src==='chesscom'?await myFetchChesscom(user,max):await myFetchLichess(user,max,tok);myUse(list,user);}
 catch(e){myStatus(e&&e.message&&!/fetch/i.test(e.message)?e.message:'Could not reach '+(src==='chesscom'?'Chess.com':'Lichess')+'. Check your connection and try again.',true);}
 finally{$('mnGo').disabled=false;}}
// ---- the dialog ----
function mineSrc(s){MY.src=s;document.querySelectorAll('[data-mnsrc]').forEach(b=>b.setAttribute('aria-pressed',String(b.dataset.mnsrc===s)));
 $('mnTokRow').hidden=s!=='lichess';$('mnUser').placeholder=s==='pgn'?'Your name in the file (optional)':'Your '+(s==='chesscom'?'Chess.com':'Lichess')+' username';
 $('mnGo').textContent=s==='pgn'?'Choose a PGN file':'Fetch my games';$('mnMaxRow').hidden=s==='pgn';myStatus('');}
function mineDlg(){const has=MY.games.length>0;$('mnOut').hidden=!has;if(!has)return;
 document.querySelectorAll('[data-mnside]').forEach(b=>b.setAttribute('aria-pressed',String(b.dataset.mnside===MY.side)));
 $('mnOn').checked=MY.on;
 const fam=NODES.filter(n=>n.tree==='n'&&n.kind==='family'&&n.my&&n.my.g).sort((a,b)=>b.my.g-a.my.g);
 const off=MY.games.filter(g=>(MY.side==='all'||g.c===MY.side)&&g.at&&g.at.bk<2).length;
 $('mnSum').innerHTML='<b>'+MY.total+'</b> '+(MY.total===1?'game':'games')+(MY.side==='w'?' as White':MY.side==='b'?' as Black':'')+(MY.user?' by <b>'+esc(MY.user)+'</b>':'')+' · score <b style="color:'+MY_SCORE(MY.total?MY.score/MY.total:0)+'">'+(MY.total?Math.round(MY.score/MY.total*100):0)+'%</b> · '+fam.length+' openings'+(MY.when?'<small>fetched '+new Date(MY.when).toLocaleDateString(undefined,{day:'numeric',month:'short'})+'</small>':'');
 const enough=fam.filter(n=>n.my.g>=5),best=enough.slice().sort((a,b)=>myPct(b.my)-myPct(a.my))[0],worst=enough.slice().sort((a,b)=>myPct(a.my)-myPct(b.my))[0];
 const row=n=>'<li><button type="button" data-mngo="'+n.id+'"><span>'+esc(n.name)+'</span>'+myBar(n.my)+'<small><b style="color:'+MY_SCORE(myPct(n.my))+'">'+Math.round(myPct(n.my)*100)+'%</b> · '+n.my.g+'</small></button></li>';
 $('mnList').innerHTML=fam.slice(0,10).map(row).join('');
 // where you leave the known lines: your own move off the map, by how often you play it there (then the worst score first)
 const ex=new Map();for(const g of MY.games){if(MY.side!=='all'&&g.c!==MY.side)continue;if(!g.at)g.at=myPlace(g);const k=g.at.bk;
  if(k>=g.u.length||(k%2===0)!==(g.c==='w'))continue;const key=g.u.slice(0,k+1).join(' ');let e=ex.get(key);if(!e)ex.set(key,e={seq:g.u.slice(0,k+1),node:g.at.node,g:0,s:0});e.g++;e.s+=g.r;}
 const exits=[...ex.values()].filter(e=>e.g>=2).sort((a,b)=>b.g-a.g||a.s/a.g-b.s/b.g).slice(0,5);
 $('mnExitW').hidden=!exits.length;
 $('mnExit').innerHTML=exits.map(e=>{const sans=posSan(e.seq),k=e.seq.length-1,n=e.node,nm=n&&n.kind!=='root'?(lineAt(n)?lineAt(n).name:namedAbove(n)?family(lineAt(namedAbove(n)).name):''):'',
   mk=n?(n.allKids||baseKids(n)).filter(c=>!c.own&&!c.sf).map(c=>[c,mstat(c)?mstat(c).g:0]).filter(a=>a[1]>0).sort((a,b)=>b[1]-a[1])[0]:null,pc=e.s/e.g;
   return '<li><button type="button" data-mnline="'+e.seq.join(' ')+'"><span><b>'+esc(numbered(sans.slice(-1),k))+'</b>'+(nm?' in the '+esc(nm):'')+(mk?'<em>Masters: '+esc(numbered([mk[0].san],k))+'</em>':'')+'</span><small><b style="color:'+MY_SCORE(pc)+'">'+Math.round(pc*100)+'%</b> · '+e.g+'</small></button></li>';}).join('');
 $('mnBest').innerHTML=(best&&worst&&best!==worst?'<p><span class="mn-k">Best</span> <button type="button" data-mngo="'+best.id+'">'+esc(best.name)+'</button> '+Math.round(myPct(best.my)*100)+'% from '+best.my.g+'</p><p><span class="mn-k">Hardest</span> <button type="button" data-mngo="'+worst.id+'">'+esc(worst.name)+'</button> '+Math.round(myPct(worst.my)*100)+'% from '+worst.my.g+'</p>':'')+
  (off?'<p class="small">'+off+' '+(off===1?'game left':'games left')+' the named lines in the first move.</p>':'');}
function mineOpen(){$('mine').close();if(mode!=='n')setMode('n');for(const n of NODES)if(n.tree==='n'&&n!==NROOT)n.open=false;
 const min=Math.max(2,Math.round(MY.total*0.01));(function walk(n){for(const k of n.kids)if(k.my&&k.my.g>=min&&k.kids.length){k.open=true;walk(k);}})(NROOT);
 relayout();fit();select(null);toast('Your openings are open. Rings show your score: green above 55%, red below 45%.');}
function mineOpenDlg(){mineSrc(MY.src);$('mnUser').value=MY.src==='pgn'?'':MY.user;$('mnTok').value=store.get('atlas_li_tok','');$('mnMax').value=String(MY.max);mineDlg();openDlg('mine');}
document.querySelectorAll('[data-mnsrc]').forEach(b=>b.onclick=()=>mineSrc(b.dataset.mnsrc));
document.querySelectorAll('[data-mnside]').forEach(b=>b.onclick=()=>{MY.side=b.dataset.mnside;myTally();mySave();mineDlg();draw();if(tr.sel)select(tr.sel);});
$('mnGo').onclick=myGo;$('mnUser').addEventListener('keydown',e=>{if(e.key==='Enter')myGo();});
$('mnFile').onchange=async e=>{const f=e.target.files[0];e.target.value='';if(!f)return;try{if(f.size>60e6)throw new Error('That file is too big (over 60 MB).');myStatus('Reading '+f.name+'…');
 const r=myFromPgn(await f.text(),$('mnUser').value);MY.user=r.me;myUse(r.games,r.me);myStatus('');}catch(err){myStatus(err.message||'Could not read that file.',true);}};
$('mnOn').onchange=()=>{MY.on=$('mnOn').checked;mySave();$('tMine').classList.toggle('on',MY.on&&MY.games.length>0);draw();if(tr.sel)select(tr.sel);};
$('mnShow').onclick=mineOpen;$('mnDrill').onclick=()=>{$('mine').close();quizOpen('mine');};
$('mnClear').onclick=()=>{MY.games=[];MY.on=false;MY.user='';myTally();store.set('atlas_mine_v1',null);store.set('atlas_li_tok','');$('mnTok').value='';$('mnUser').value='';$('tMine').classList.remove('on');mineDlg();draw();if(tr.sel)select(tr.sel);myStatus('Your games and token are gone from this browser.');};
$('mine').addEventListener('click',e=>{const l=e.target.closest('[data-mnline]');if(l){$('mine').close();showLine(l.dataset.mnline.split(' '));return;}const b=e.target.closest('[data-mngo]');if(!b)return;const n=NODES[+b.dataset.mngo];$('mine').close();goTo(n);});
$('tMine').onclick=mineOpenDlg;
myLoad();$('tMine').classList.toggle('on',MY.on&&MY.games.length>0);if(MY.games.length&&tr.sel)select(tr.sel);
// Opening folders (vendor/repertoire.js, kept by TimeSkipChess and shared by both sites): the line on the board can go into a
// folder, and a folder's line can be shown here. All the folder logic lives in the module; these are only the doors.
if(window.SITE_REP)SITE_REP.init({site:'atlas',
 homeUrl:/^https?:/.test(location.protocol)?'/my-openings/':null,   // My studies has its own link; my-openings/index.html sends it back here
 theme:()=>document.documentElement.classList.contains('dark')?'dark':'light',
 boardLine:()=>BL&&BL.length?{start:null,uci:BL.slice(0,BK||BL.length)}:null,
 openLabel:'Show in the atlas',
 masters:mastersFor,   // the Database box's Masters tab
 openLine:(uci,start)=>start?'This folder starts from its own position, which is not in the atlas.':showLine(uci)});
// /my-openings/ (and /my-studies/) land here as ?my-openings: open My studies over the atlas
if(window.SITE_REP&&/[?&]my-(openings|studies)(&|=|$)/.test(location.search)){try{history.replaceState(null,'',location.pathname+location.hash);}catch(e){}if(!/^#\//.test(location.hash))setTimeout(()=>SITE_REP.open(),0);}   // a study's own link (#/name-xxxxx) is opened by the studies window itself
window.__atlas={get drill(){return DR.cur&&{seq:DR.cur.seq,c:DR.cur.c,best:DR.cur.best};},liveNext:()=>liveNext().map(k=>k.u+(k.own?'*':'')),arrows:()=>liveNext().filter(k=>!k.own).slice(0,6).map(k=>k.u),Chess,MY,myTally,myPlace,sansToUci,myFromPgn,mineOpenDlg,NODES,LINES,TREES,NROOT,MROOT,KEYS,get V(){return V;},get mode(){return mode;},select,fit,relayout,toggle,openPath,goTo,setMode,mnodeAt,parseSan,poster,quizOpen,dailyOpen,dailySet,dayNo,nodeFor,hit:(x,y)=>hit(x,y),gradeAt,mfacts,get sfCache(){return SFL.cache;},get mloaded(){return MLOADED;},get camu(){return CAMU;},get exit(){return EXIT;},seeBox:()=>seeBox(),get dbg(){return {TB,BL,BK,wait:SFL.wait,cho:CHO.key,choN:CHO.nodes.length,SF:SF&&SF.key,sfN:SFL.n,part:SFL.part.size,cut:[...SFL.cut],none:[...STORY.none]};}};
// a link to a master move: that move comes with the master games, so they load now and the start screen waits for them,
// then lifts straight onto the move (no stop at the nearest named line first)
if(HASH0.startsWith('#m=')&&!MLOADED){let u=[];try{u=decodeURIComponent(HASH0.slice(3)).split('.').filter(Boolean);}catch(e){}
 if(u.length&&!mnodeAll(u)&&window.ATLAS_MASTERS_SRC&&EXT_N){SITE_START.progress('Loading the master games');SITE_START.hold(new Promise(ok=>mastersReady.hold=ok),20000);loadMasters();}}
})();
/* Site numbers, as on TimeSkipChess: a visitor counts once per browser; the heart adds one to a public, anonymous
   count, once per browser, and stays filled after. Free counter (abacus), no key. Only on the live site. */
(function(){const CNT='https://abacus.jasoncameron.dev',NS='the-chess-atlas.github.io',$=id=>document.getElementById(id);
 let tT=0;const toast=t=>{const el=$('toast');el.textContent=t;el.classList.add('on');clearTimeout(tT);tT=setTimeout(()=>el.classList.remove('on'),3600);};
 const live=/^https?:$/.test(location.protocol)&&!/localhost|127\.0\.0\.1/.test(location.hostname);
 const call=async(op,key)=>{if(!live&&op!=='get')return null;   // copies off the live site only read the numbers
 try{const r=await fetch(CNT+'/'+op+'/'+encodeURIComponent(NS)+'/'+key,{cache:'no-store'});const j=await r.json();return typeof j.value==='number'?j.value:(op==='get'?0:null);}catch(e){return null;}};
 const show=(id,v)=>{const el=$(id);if(!el)return;el.textContent=v==null?'–':Number(v).toLocaleString();if(id==='visitors'){const l=el.nextSibling;if(l&&l.nodeType===3)l.textContent=v===1?' visitor':' visitors';}};
 const LOVE='atlas_love_v1',loved=()=>{try{return !!localStorage.getItem(LOVE);}catch(e){return false;}};
 function state(){const on=loved(),b=$('love'),c=$('loveCap');b.setAttribute('aria-pressed',String(on));b.classList.toggle('on',on);
  b.title=on?'Thank you! Your heart is counted.':'Love the site? Click this once. It keeps the dev going.';
  c.innerHTML=on?'Thank you for the love!<br>It keeps the dev going.':'Love the site? Click this once.<br>It keeps the dev going.';}
 $('love').onclick=async()=>{if(loved())return;const b=$('love');
  if(!live){window.open('https://the-chess-atlas.github.io/','_blank','noopener');toast('This is a copy, so the heart opened the live site in a new tab. Click it there to count.');return;}
  try{localStorage.setItem(LOVE,'pending');}catch(e){}b.classList.add('pop');setTimeout(()=>b.classList.remove('pop'),600);
  const cur=parseInt(($('loves').textContent||'').replace(/\D/g,''),10);show('loves',isNaN(cur)?1:cur+1);state();
  const v=await call('hit','loves');
  if(v!=null){try{localStorage.setItem(LOVE,String(v));}catch(e){}show('loves',v);}
  else{try{localStorage.removeItem(LOVE);}catch(e){}show('loves',isNaN(cur)?null:cur);state();toast('Could not reach the counter. Try the heart again in a moment.');}};
 state();
 if(!live){$('siteStats').title='The live numbers from the-chess-atlas.github.io (this copy does not count as a visit)';setTimeout(async()=>{show('visitors',await call('get','visitors'));show('loves',await call('get','loves'));},800);return;}
 setTimeout(async()=>{let v=null,counted=false;try{counted=!!localStorage.getItem('atlas_counted_v1');}catch(e){}
  if(!counted){v=await call('hit','visitors');if(v!=null)try{localStorage.setItem('atlas_counted_v1','1');}catch(e){}}
  if(v==null)v=await call('get','visitors');show('visitors',v);show('loves',await call('get','loves'));},800);})();
// CLICK ME on the logo: shown until What's new has been opened once for this update (bump UPDATE with each new item)
(function(){const b=document.getElementById('clickMe'),UPDATE='2026-12-08a',K='atlas_whatsnew_v1';if(!b)return;
 let seen=false;try{if(localStorage.getItem(K)===null)localStorage.setItem(K,UPDATE);seen=localStorage.getItem(K)===UPDATE;}catch(e){}   // a first visit: nothing to announce yet
 if(seen){b.remove();return;}
 b.addEventListener('click',e=>{e.preventDefault();e.stopPropagation();try{localStorage.setItem(K,UPDATE);}catch(x){}
  document.getElementById('tHelp').click();const w=document.getElementById('whatsNew');if(w)w.scrollIntoView({block:'start'});b.classList.add('pop');setTimeout(()=>b.remove(),400);});})();
// the start menu's buttons (startmenu.js): the same doors as the header's; the page is ready once this script has run
window.__startPick=id=>{const el=x=>document.getElementById(x);if(id==='explore')return;if(id==='search'){el('q').focus();return;}
 const b={daily:'tDaily',quiz:'tQuiz',mine:'tMine',rep:'tRep',random:'tRandom'}[id];if(b)el(b).click();};
SITE_START.ready();

;
/* NEW!, POPULAR! and CLICK ME! stickers, in the same family and with the same rules as the Pokémon site's:
   - CLICK ME! sits on the logo while there is an update you have not read. Clicking it opens What's new (a menu slide)
     and the sticker leaves; the notes stay in the menu. A new UPDATE id brings it back.
   - NEW! sits on things a recent update added. The first click pops it (a little burst of stars) and it never comes
     back in this browser. To sticker a future update, add entries to NEW with a new id; old ids are simply ignored.
   - POPULAR! sits on exactly one thing, the most-used feature, and stays.
   - One sticker per item: POPULAR wins, a locked or hidden control never gets one.
   Shared by TimeSkipChess and Chess Atlas (Chess Atlas's build copies this file; its page has <html data-site="atlas">):
   each site's stickers are listed below, so one look shows both. Chess Atlas has its own CLICK ME (atlas.js). */
const TSC_STICKERS=(function(){
 'use strict';
 const SITES={
  tsc:{key:'tsc_stickers_v1',clickMe:true,
   // Load position: the most-used way in (links, PGNs, screenshots)
   popular:{id:'popular-load',sel:'#tLoad, .hm-b[data-home="load"]'},
   new:[
    // Update 2026-12-07: the start menu in place of the film; New moves; Gold marble and Ruby, and any set on any board.
    // (The NEW! stickers of 2026-12-04 on Puzzles, the explorer, the Coach and the Chess Atlas link retired.)
    {id:'database-1208',sel:'#hmNav [data-rep-open]'},   // My studies' Database box
    {id:'menu-1207',sel:'#hmNav [data-start-open]'},
    {id:'newmoves-1207',sel:'[data-nav2="newmoves"]'},
    {id:'look-1207',sel:'[data-nav2="look"]'},
   ]},
  atlas:{key:'atlas_stickers_v1',clickMe:false,popular:null,
   new:[
    // Update 2026-12-07: the start menu in place of the film; New moves; Gold marble and Ruby, and any set on any board.
    // (The NEW! sticker on How it ends retired.)
    {id:'database-1208',sel:'#tRep'},   // My studies' Database box
    {id:'menu-1207',sel:'.menu-btn'},
    {id:'newmoves-1207',sel:'#tNewMoves'},
    {id:'look-1207',sel:'#tLook'},
   ]},
 };
 const SITE=SITES[document.documentElement.dataset.site]||SITES.tsc,NEW=SITE.new,POPULAR=SITE.popular;
 const KEY=SITE.key;
 const seen=(()=>{try{return new Set(JSON.parse(localStorage.getItem(KEY)||'[]'));}catch(e){return new Set();}})();
 const save=()=>{try{localStorage.setItem(KEY,JSON.stringify([...seen]));}catch(e){}};
 // a first visit to the site: all of it is new, so no NEW! or CLICK ME! (they mark what changed since you were last here)
 const firstVisit=(()=>{try{return localStorage.getItem(KEY)===null;}catch(e){return false;}})();
 if(firstVisit){for(const n of NEW)seen.add(n.id);save();}
 const SRC={NEW:'data:image/svg+xml;base64,PHN2ZyB4bWxucz0iaHR0cDovL3d3dy53My5vcmcvMjAwMC9zdmciIHZpZXdCb3g9IjAgMCAxNjAgMTMwIiB3aWR0aD0iMTYwIiBoZWlnaHQ9IjEzMCIgcm9sZT0iaW1nIiBhcmlhLWxhYmVsPSJOZXchIj4NCiAgPGRlZnM+DQogICAgPGNsaXBQYXRoIGlkPSJkaXNjIj48Y2lyY2xlIGN4PSI2MiIgY3k9IjY0IiByPSI0NSIvPjwvY2xpcFBhdGg+DQogICAgPGxpbmVhckdyYWRpZW50IGlkPSJnb2xkIiB4MT0iMCIgeTE9IjAiIHgyPSIwIiB5Mj0iMSI+DQogICAgICA8c3RvcCBvZmZzZXQ9IjAiIHN0b3AtY29sb3I9IiNmZmY2Y2YiLz48c3RvcCBvZmZzZXQ9Ii41IiBzdG9wLWNvbG9yPSIjZjJjZDZiIi8+PHN0b3Agb2Zmc2V0PSIxIiBzdG9wLWNvbG9yPSIjYzg5MTJhIi8+DQogICAgPC9saW5lYXJHcmFkaWVudD4NCiAgICA8bGluZWFyR3JhZGllbnQgaWQ9ImdsYXNzIiB4MT0iMCIgeTE9IjAiIHgyPSIxIiB5Mj0iMCI+DQogICAgICA8c3RvcCBvZmZzZXQ9IjAiIHN0b3AtY29sb3I9IiNmZmZmZmYiLz48c3RvcCBvZmZzZXQ9Ii42IiBzdG9wLWNvbG9yPSIjZWVmM2VlIi8+PHN0b3Agb2Zmc2V0PSIxIiBzdG9wLWNvbG9yPSIjYzlkNmNjIi8+DQogICAgPC9saW5lYXJHcmFkaWVudD4NCiAgICA8cmFkaWFsR3JhZGllbnQgaWQ9InZpZyIgY3g9Ii41IiBjeT0iLjU1IiByPSIuNTUiPjxzdG9wIG9mZnNldD0iLjU1IiBzdG9wLWNvbG9yPSIjMDAwIiBzdG9wLW9wYWNpdHk9IjAiLz48c3RvcCBvZmZzZXQ9IjEiIHN0b3AtY29sb3I9IiMwMDAiIHN0b3Atb3BhY2l0eT0iLjQ1Ii8+PC9yYWRpYWxHcmFkaWVudD4NCiAgICA8cmFkaWFsR3JhZGllbnQgaWQ9Imdsb3NzIiBjeD0iLjMyIiBjeT0iLjIyIiByPSIuNiI+DQogICAgICA8c3RvcCBvZmZzZXQ9IjAiIHN0b3AtY29sb3I9IiNmZmYiIHN0b3Atb3BhY2l0eT0iLjciLz48c3RvcCBvZmZzZXQ9Ii41IiBzdG9wLWNvbG9yPSIjZmZmIiBzdG9wLW9wYWNpdHk9IjAiLz4NCiAgICA8L3JhZGlhbEdyYWRpZW50Pg0KICAgIDxmaWx0ZXIgaWQ9ImRyb3AiIHg9Ii0yMCUiIHk9Ii0yMCUiIHdpZHRoPSIxNDAlIiBoZWlnaHQ9IjE1MCUiPg0KICAgICAgPGZlRHJvcFNoYWRvdyBkeD0iMCIgZHk9IjMiIHN0ZERldmlhdGlvbj0iMyIgZmxvb2QtY29sb3I9IiMwMDAiIGZsb29kLW9wYWNpdHk9Ii40NSIvPg0KICAgIDwvZmlsdGVyPg0KICAgIDxmaWx0ZXIgaWQ9Imdsb3ciIHg9Ii0zMCUiIHk9Ii0zMCUiIHdpZHRoPSIxNjAlIiBoZWlnaHQ9IjE2MCUiPg0KICAgICAgPGZlR2F1c3NpYW5CbHVyIGluPSJTb3VyY2VBbHBoYSIgc3RkRGV2aWF0aW9uPSIzLjIiIHJlc3VsdD0iYiIvPjxmZUZsb29kIGZsb29kLWNvbG9yPSIjZmZkMjdhIiBmbG9vZC1vcGFjaXR5PSIuNzUiIHJlc3VsdD0iZiIvPjxmZUNvbXBvc2l0ZSBpbj0iZiIgaW4yPSJiIiBvcGVyYXRvcj0iaW4iIHJlc3VsdD0iZyIvPg0KICAgICAgPGZlTWVyZ2U+PGZlTWVyZ2VOb2RlIGluPSJnIi8+PGZlTWVyZ2VOb2RlIGluPSJTb3VyY2VHcmFwaGljIi8+PC9mZU1lcmdlPg0KICAgIDwvZmlsdGVyPg0KICA8L2RlZnM+DQogIDxnIGZpbHRlcj0idXJsKCNkcm9wKSI+DQogICAgPCEtLSBjaGVzc2JvYXJkIGJhZGdlIHdpdGggYSB3aGl0ZSBzdGlja2VyIGVkZ2UgYW5kIHRoZSBnbGFzcyBxdWVlbiAtLT4NCiAgICA8ZyB0cmFuc2Zvcm09InJvdGF0ZSgtMTQgNjIgNjQpIj4NCiAgICAgIDxjaXJjbGUgY3g9IjYyIiBjeT0iNjQiIHI9IjUwIiBmaWxsPSIjZmZmIi8+DQogICAgICA8ZyBjbGlwLXBhdGg9InVybCgjZGlzYykiPjxjaXJjbGUgY3g9IjYyIiBjeT0iNjQiIHI9IjQ1IiBmaWxsPSIjMmIxYTEwIi8+PGcgb3BhY2l0eT0iLjUiPjxyZWN0IHg9IjEyLjAiIHk9IjE0LjAiIHdpZHRoPSIxMi42IiBoZWlnaHQ9IjEyLjYiIGZpbGw9IiNmMGQ5YjUiLz48cmVjdCB4PSIyNC41IiB5PSIxNC4wIiB3aWR0aD0iMTIuNiIgaGVpZ2h0PSIxMi42IiBmaWxsPSIjYjU4ODYzIi8+PHJlY3QgeD0iMzcuMCIgeT0iMTQuMCIgd2lkdGg9IjEyLjYiIGhlaWdodD0iMTIuNiIgZmlsbD0iI2YwZDliNSIvPjxyZWN0IHg9IjQ5LjUiIHk9IjE0LjAiIHdpZHRoPSIxMi42IiBoZWlnaHQ9IjEyLjYiIGZpbGw9IiNiNTg4NjMiLz48cmVjdCB4PSI2Mi4wIiB5PSIxNC4wIiB3aWR0aD0iMTIuNiIgaGVpZ2h0PSIxMi42IiBmaWxsPSIjZjBkOWI1Ii8+PHJlY3QgeD0iNzQuNSIgeT0iMTQuMCIgd2lkdGg9IjEyLjYiIGhlaWdodD0iMTIuNiIgZmlsbD0iI2I1ODg2MyIvPjxyZWN0IHg9Ijg3LjAiIHk9IjE0LjAiIHdpZHRoPSIxMi42IiBoZWlnaHQ9IjEyLjYiIGZpbGw9IiNmMGQ5YjUiLz48cmVjdCB4PSI5OS41IiB5PSIxNC4wIiB3aWR0aD0iMTIuNiIgaGVpZ2h0PSIxMi42IiBmaWxsPSIjYjU4ODYzIi8+PHJlY3QgeD0iMTIuMCIgeT0iMjYuNSIgd2lkdGg9IjEyLjYiIGhlaWdodD0iMTIuNiIgZmlsbD0iI2I1ODg2MyIvPjxyZWN0IHg9IjI0LjUiIHk9IjI2LjUiIHdpZHRoPSIxMi42IiBoZWlnaHQ9IjEyLjYiIGZpbGw9IiNmMGQ5YjUiLz48cmVjdCB4PSIzNy4wIiB5PSIyNi41IiB3aWR0aD0iMTIuNiIgaGVpZ2h0PSIxMi42IiBmaWxsPSIjYjU4ODYzIi8+PHJlY3QgeD0iNDkuNSIgeT0iMjYuNSIgd2lkdGg9IjEyLjYiIGhlaWdodD0iMTIuNiIgZmlsbD0iI2YwZDliNSIvPjxyZWN0IHg9IjYyLjAiIHk9IjI2LjUiIHdpZHRoPSIxMi42IiBoZWlnaHQ9IjEyLjYiIGZpbGw9IiNiNTg4NjMiLz48cmVjdCB4PSI3NC41IiB5PSIyNi41IiB3aWR0aD0iMTIuNiIgaGVpZ2h0PSIxMi42IiBmaWxsPSIjZjBkOWI1Ii8+PHJlY3QgeD0iODcuMCIgeT0iMjYuNSIgd2lkdGg9IjEyLjYiIGhlaWdodD0iMTIuNiIgZmlsbD0iI2I1ODg2MyIvPjxyZWN0IHg9Ijk5LjUiIHk9IjI2LjUiIHdpZHRoPSIxMi42IiBoZWlnaHQ9IjEyLjYiIGZpbGw9IiNmMGQ5YjUiLz48cmVjdCB4PSIxMi4wIiB5PSIzOS4wIiB3aWR0aD0iMTIuNiIgaGVpZ2h0PSIxMi42IiBmaWxsPSIjZjBkOWI1Ii8+PHJlY3QgeD0iMjQuNSIgeT0iMzkuMCIgd2lkdGg9IjEyLjYiIGhlaWdodD0iMTIuNiIgZmlsbD0iI2I1ODg2MyIvPjxyZWN0IHg9IjM3LjAiIHk9IjM5LjAiIHdpZHRoPSIxMi42IiBoZWlnaHQ9IjEyLjYiIGZpbGw9IiNmMGQ5YjUiLz48cmVjdCB4PSI0OS41IiB5PSIzOS4wIiB3aWR0aD0iMTIuNiIgaGVpZ2h0PSIxMi42IiBmaWxsPSIjYjU4ODYzIi8+PHJlY3QgeD0iNjIuMCIgeT0iMzkuMCIgd2lkdGg9IjEyLjYiIGhlaWdodD0iMTIuNiIgZmlsbD0iI2YwZDliNSIvPjxyZWN0IHg9Ijc0LjUiIHk9IjM5LjAiIHdpZHRoPSIxMi42IiBoZWlnaHQ9IjEyLjYiIGZpbGw9IiNiNTg4NjMiLz48cmVjdCB4PSI4Ny4wIiB5PSIzOS4wIiB3aWR0aD0iMTIuNiIgaGVpZ2h0PSIxMi42IiBmaWxsPSIjZjBkOWI1Ii8+PHJlY3QgeD0iOTkuNSIgeT0iMzkuMCIgd2lkdGg9IjEyLjYiIGhlaWdodD0iMTIuNiIgZmlsbD0iI2I1ODg2MyIvPjxyZWN0IHg9IjEyLjAiIHk9IjUxLjUiIHdpZHRoPSIxMi42IiBoZWlnaHQ9IjEyLjYiIGZpbGw9IiNiNTg4NjMiLz48cmVjdCB4PSIyNC41IiB5PSI1MS41IiB3aWR0aD0iMTIuNiIgaGVpZ2h0PSIxMi42IiBmaWxsPSIjZjBkOWI1Ii8+PHJlY3QgeD0iMzcuMCIgeT0iNTEuNSIgd2lkdGg9IjEyLjYiIGhlaWdodD0iMTIuNiIgZmlsbD0iI2I1ODg2MyIvPjxyZWN0IHg9IjQ5LjUiIHk9IjUxLjUiIHdpZHRoPSIxMi42IiBoZWlnaHQ9IjEyLjYiIGZpbGw9IiNmMGQ5YjUiLz48cmVjdCB4PSI2Mi4wIiB5PSI1MS41IiB3aWR0aD0iMTIuNiIgaGVpZ2h0PSIxMi42IiBmaWxsPSIjYjU4ODYzIi8+PHJlY3QgeD0iNzQuNSIgeT0iNTEuNSIgd2lkdGg9IjEyLjYiIGhlaWdodD0iMTIuNiIgZmlsbD0iI2YwZDliNSIvPjxyZWN0IHg9Ijg3LjAiIHk9IjUxLjUiIHdpZHRoPSIxMi42IiBoZWlnaHQ9IjEyLjYiIGZpbGw9IiNiNTg4NjMiLz48cmVjdCB4PSI5OS41IiB5PSI1MS41IiB3aWR0aD0iMTIuNiIgaGVpZ2h0PSIxMi42IiBmaWxsPSIjZjBkOWI1Ii8+PHJlY3QgeD0iMTIuMCIgeT0iNjQuMCIgd2lkdGg9IjEyLjYiIGhlaWdodD0iMTIuNiIgZmlsbD0iI2YwZDliNSIvPjxyZWN0IHg9IjI0LjUiIHk9IjY0LjAiIHdpZHRoPSIxMi42IiBoZWlnaHQ9IjEyLjYiIGZpbGw9IiNiNTg4NjMiLz48cmVjdCB4PSIzNy4wIiB5PSI2NC4wIiB3aWR0aD0iMTIuNiIgaGVpZ2h0PSIxMi42IiBmaWxsPSIjZjBkOWI1Ii8+PHJlY3QgeD0iNDkuNSIgeT0iNjQuMCIgd2lkdGg9IjEyLjYiIGhlaWdodD0iMTIuNiIgZmlsbD0iI2I1ODg2MyIvPjxyZWN0IHg9IjYyLjAiIHk9IjY0LjAiIHdpZHRoPSIxMi42IiBoZWlnaHQ9IjEyLjYiIGZpbGw9IiNmMGQ5YjUiLz48cmVjdCB4PSI3NC41IiB5PSI2NC4wIiB3aWR0aD0iMTIuNiIgaGVpZ2h0PSIxMi42IiBmaWxsPSIjYjU4ODYzIi8+PHJlY3QgeD0iODcuMCIgeT0iNjQuMCIgd2lkdGg9IjEyLjYiIGhlaWdodD0iMTIuNiIgZmlsbD0iI2YwZDliNSIvPjxyZWN0IHg9Ijk5LjUiIHk9IjY0LjAiIHdpZHRoPSIxMi42IiBoZWlnaHQ9IjEyLjYiIGZpbGw9IiNiNTg4NjMiLz48cmVjdCB4PSIxMi4wIiB5PSI3Ni41IiB3aWR0aD0iMTIuNiIgaGVpZ2h0PSIxMi42IiBmaWxsPSIjYjU4ODYzIi8+PHJlY3QgeD0iMjQuNSIgeT0iNzYuNSIgd2lkdGg9IjEyLjYiIGhlaWdodD0iMTIuNiIgZmlsbD0iI2YwZDliNSIvPjxyZWN0IHg9IjM3LjAiIHk9Ijc2LjUiIHdpZHRoPSIxMi42IiBoZWlnaHQ9IjEyLjYiIGZpbGw9IiNiNTg4NjMiLz48cmVjdCB4PSI0OS41IiB5PSI3Ni41IiB3aWR0aD0iMTIuNiIgaGVpZ2h0PSIxMi42IiBmaWxsPSIjZjBkOWI1Ii8+PHJlY3QgeD0iNjIuMCIgeT0iNzYuNSIgd2lkdGg9IjEyLjYiIGhlaWdodD0iMTIuNiIgZmlsbD0iI2I1ODg2MyIvPjxyZWN0IHg9Ijc0LjUiIHk9Ijc2LjUiIHdpZHRoPSIxMi42IiBoZWlnaHQ9IjEyLjYiIGZpbGw9IiNmMGQ5YjUiLz48cmVjdCB4PSI4Ny4wIiB5PSI3Ni41IiB3aWR0aD0iMTIuNiIgaGVpZ2h0PSIxMi42IiBmaWxsPSIjYjU4ODYzIi8+PHJlY3QgeD0iOTkuNSIgeT0iNzYuNSIgd2lkdGg9IjEyLjYiIGhlaWdodD0iMTIuNiIgZmlsbD0iI2YwZDliNSIvPjxyZWN0IHg9IjEyLjAiIHk9Ijg5LjAiIHdpZHRoPSIxMi42IiBoZWlnaHQ9IjEyLjYiIGZpbGw9IiNmMGQ5YjUiLz48cmVjdCB4PSIyNC41IiB5PSI4OS4wIiB3aWR0aD0iMTIuNiIgaGVpZ2h0PSIxMi42IiBmaWxsPSIjYjU4ODYzIi8+PHJlY3QgeD0iMzcuMCIgeT0iODkuMCIgd2lkdGg9IjEyLjYiIGhlaWdodD0iMTIuNiIgZmlsbD0iI2YwZDliNSIvPjxyZWN0IHg9IjQ5LjUiIHk9Ijg5LjAiIHdpZHRoPSIxMi42IiBoZWlnaHQ9IjEyLjYiIGZpbGw9IiNiNTg4NjMiLz48cmVjdCB4PSI2Mi4wIiB5PSI4OS4wIiB3aWR0aD0iMTIuNiIgaGVpZ2h0PSIxMi42IiBmaWxsPSIjZjBkOWI1Ii8+PHJlY3QgeD0iNzQuNSIgeT0iODkuMCIgd2lkdGg9IjEyLjYiIGhlaWdodD0iMTIuNiIgZmlsbD0iI2I1ODg2MyIvPjxyZWN0IHg9Ijg3LjAiIHk9Ijg5LjAiIHdpZHRoPSIxMi42IiBoZWlnaHQ9IjEyLjYiIGZpbGw9IiNmMGQ5YjUiLz48cmVjdCB4PSI5OS41IiB5PSI4OS4wIiB3aWR0aD0iMTIuNiIgaGVpZ2h0PSIxMi42IiBmaWxsPSIjYjU4ODYzIi8+PHJlY3QgeD0iMTIuMCIgeT0iMTAxLjUiIHdpZHRoPSIxMi42IiBoZWlnaHQ9IjEyLjYiIGZpbGw9IiNiNTg4NjMiLz48cmVjdCB4PSIyNC41IiB5PSIxMDEuNSIgd2lkdGg9IjEyLjYiIGhlaWdodD0iMTIuNiIgZmlsbD0iI2YwZDliNSIvPjxyZWN0IHg9IjM3LjAiIHk9IjEwMS41IiB3aWR0aD0iMTIuNiIgaGVpZ2h0PSIxMi42IiBmaWxsPSIjYjU4ODYzIi8+PHJlY3QgeD0iNDkuNSIgeT0iMTAxLjUiIHdpZHRoPSIxMi42IiBoZWlnaHQ9IjEyLjYiIGZpbGw9IiNmMGQ5YjUiLz48cmVjdCB4PSI2Mi4wIiB5PSIxMDEuNSIgd2lkdGg9IjEyLjYiIGhlaWdodD0iMTIuNiIgZmlsbD0iI2I1ODg2MyIvPjxyZWN0IHg9Ijc0LjUiIHk9IjEwMS41IiB3aWR0aD0iMTIuNiIgaGVpZ2h0PSIxMi42IiBmaWxsPSIjZjBkOWI1Ii8+PHJlY3QgeD0iODcuMCIgeT0iMTAxLjUiIHdpZHRoPSIxMi42IiBoZWlnaHQ9IjEyLjYiIGZpbGw9IiNiNTg4NjMiLz48cmVjdCB4PSI5OS41IiB5PSIxMDEuNSIgd2lkdGg9IjEyLjYiIGhlaWdodD0iMTIuNiIgZmlsbD0iI2YwZDliNSIvPjwvZz48Y2lyY2xlIGN4PSI2MiIgY3k9IjY0IiByPSI0NSIgZmlsbD0idXJsKCN2aWcpIi8+PC9nPg0KICAgICAgPGNpcmNsZSBjeD0iNjIiIGN5PSI2NCIgcj0iNDUiIGZpbGw9Im5vbmUiIHN0cm9rZT0iIzNhMjQxNSIgc3Ryb2tlLXdpZHRoPSI0Ii8+DQogICAgICA8aW1hZ2UgaHJlZj0iZGF0YTppbWFnZS93ZWJwO2Jhc2U2NCxVa2xHUnA0VkFBQlhSVUpRVmxBNFdBb0FBQUFRQUFBQS93QUEvd0FBUVV4UVNGb0NBQUFCb0JpQWJkeElZbW5vREtXaE5PenVQZG1RSEdMK2lZZ0pxQi8vZi9TVnplRGsvMFJvOHY5RVpQTC9SbUR5ZzR3TGZoaHA4VEcrc2NHdkR3cXJGQjhlWTFxbGg1QVdIbEpsRGZseE1TbjY3NG9wUWY3N0dkRlBSVUQwYzRYMGJLUkRQMTNoMEEwUkMyMVRIUXpaUmg1MGQwUWhUMFVJOG1CbTROR0lqKy9DT0VtVjRTU0d3RG1xRk1lb1l1UVU1bEJEVkVGeUJwT29HWWlDRTFSWlRtQVlIRkJwOW1NY2FsZnBNWS9xVm9HcUYrTkRJcVZXbFI3anc5c1VPbFdvNnNQNEtsWEVWMHFQYm90UTRMNE1oWTJNVE5TSjhUay9wS2VLRkkxVW9iS05LbFoxUVM1dWkxQ2dQbVlrY20va0lYZG5HblIvaE9IMEdKOG5NZ3FOc0pDRFBCVXB5SE9SQVQxWUdYZzA0dU83djRxUWs1Z0JKbFdJbklNVWlrT0VDcExxSjFTWVZDc0psU2picUdKVmwzcS9odmhLYjM3ODlvZSsvSE42akUvdkpSQ2ZQNjJqMnlJVjlWRjgvcUFHcDZkT2lJL3hHZS9SNFBUWWk0bW9sL0VHNWViTWc5MmNoOW9oRHFmSCtEd3dQMlRCK0R3eVB5VEIrRHdVYjBlY0lzVGdzVEZ3RGxQd1hNVm5ac0Q0UEZrSmdLT3MrOUhUaGVQUkMrcDA5SW82SEwya3pnYXZtWjgrL2VIVlNtdlUxZUV0ZFRWNFQ5NE0zcFFYZzNmbHZlQnRlUzE0WDk0SzNwaVhnbmZtbmVDdGVTVjRieDZKaTVrbmdsZm5nZURsZVI5dVo1ekg2L002M004NGp0LzZHSi9mL0JSZjVhZjRzQi9ydWxvUGJ4MzAram9PL1FMcU5QU0xpTXY0ZFV6eEdSLysrSTZKTDBSZFZpOENUbE42QVZqSDFYNTFYaTJIT2pCWFE1MFlYQXQxWm5BbDFLa0JMZ1BVdlFGd0J3R29zd1BnTEFHbzh3TUEyVS80WnlYSmY5ZXppUCtzWFBsYzFQZmJBVlpRT0NBZUV3QUE4RkVBblFFcUFBRUFBVDQ5SG8xRW9pR2hFWXFzL0NBRHhMUzNjZDRIdWkxUEcvckw3UXpnOGZSZUozdjlKdi9EM2ZIUEthWjEvUyttNzlMckJZLzV0K0ZQNjRlTmY5eC9HN3p0L0VmbFA3VCtWdjl6NWJyeTMyay9NZjNiOXJQWVB2bCtJMzc1K1lmd0hmam44ci92ZjVsK1V6M0ttdi82NzBCZlliNkovbnY3NytVbnBkLzNmbzE0Z0g4Ni9xWCtyKzN2MndmQ1MrMWY1MzJBLzVwL2JQK2YvbVB5QStsNytsLzczK244K241Ly9pdit6L25mZ0gvbDM5WS80bitCL2U3NHlQWWg2SUg3Ty8rNGRqem5sSExFN3U3dTd1N29LYTY1dlhTenh1UzZBWXJpL1NlMm10OGxhZEdyeldmT3VPWjVMV2ZUdzRlUGp5U1g1bHFONUEwZFBWbFhCQzdUZWlWNlN2V1pnaWxlUEJUSEthUUlkM1J2VTI1ZFhva2F2MmRFcnh4MHI1WW5kM2RFRzhvR2pBZXVhUW14Q2k4MzJFVFZFUzJiTnV4Tzd1N3U1cXU5MlR6SnNhTmsxdjU1NEo2ZS9ueTlpWmRGWEJSWXpmQ3FxcXFqbmUyTEd4OTdaeFlWUlNHZ001ZjZWdDUzQi9FRmprcXpNek16TXVQZlFqUTFnMzlkN2VCMmVSWnJ2SWxnODU1Unl4SG9wRWpvak9yVnk1eEF4ODRIYWE3MkFJdmhWVlZWVkp4WGNoZk1hYVF3RkpzRStLNzl6bzBYS09XSjNkeld0ZW9taVd1N3hrVmRrc2N3cEdMUjJhZk5QRmVrcjFtR01KbUxZSENYYU1ORGZJL3V4ZEQ4VUN0UTdzaWx1aTN0MjRiRklIL1ZBUXQ4bGFjajhSRHMwcDZ6MXFKTVpjL0JPdkZXV3dzK3dDcGVNN1djdkhXc29VZkxFWVcvVkg5T01vUE9lT0FLVndEbmw5eGtJVGcwSzlwSXJRSm0vVjVOZk0vb0NhVDRTS2pnQ3UvOTBsTytyMVIwTVR1N25jNmRZZ3FpS0R4cE1hcTdEVFhGMWF3WGNDUlpQL0JlYzdmeFdPeG80TmRqQWIrZlVMeVBTa01TMWQzZDNTd3B1WjhXSk03bmM3V2w5bmViNWJxNUdmMlpzTmgzODJKekFBRCsvOVVIQURtRm9Qdy9LTlJsR2plZHdGUGwzNGE1RHJOcTRUT2YvWFFMaXhyRkI3TitXbDc0OFlsblI1N1ViYjB4SlRKSmQ0LzhnYy9tM0hmY3c5bHB1Tm1NUThuNmJQdkdnWGNHSEwyYldCMEZudDZMOWFpNUx6MWJpcURnckhnZldxa2ZWeXVpN0RTZ2VSM211cVVVaWhDUHp1NEN5TFRabjh0STE1NENyaTJvN0MxOXFtTEpiZVcxbXJMN1RQTWlQNmU3SU5RVHplVHgxK1dqR2hTbVFRVHo1MTZ3bHNLRG1TTmxPMXZENno2VGN6dGZwK1oxL2RDNG5kOS95dGtRSDFTbXJTMVp4Zk5yc3Uvakh1TkppUVdyNm04NVR0OWVFMzdQRldDZzNVR3h1K2M0a0UyVnVkWVhQTkh3YU9vK3M0elZXckZqOUFsbVR6UFpJR1N0NFZ4SVdQLzJUSHU5aUUzK2VRR0VJdGJscUxHQkZCdFNxMVgwTWdZV1cwRUJWSkhGWXlENnN2eWdmTVlkclBqbENod3RBTzNTNWV5bFlvSGpPcTZSWTBodEpHdkdMemYyMDZjOCttRG5qYzZSMGl3RTlBWkRUZWJFQUl3ZERnbFYzbjdSRlBQb0FNc3FGYVJCVHl6K1FqNDg3aDJ3K25KSHZURG81MU9XMDNHR2xqME5ORlV0U2hQUm9SOUUvNy92Ti9jTHNLUExkZjB2bjZxbUNVMnc2MmdkWUJHUFdyTHZ4Y0dDNU81RXllNjNlZTRZbFplOVIvU2J4RHA4OFVOWnpRK3FuemMzdnlwU0hvYUlnRk42WlZ3cFh2WjFjSVA5QUd2K1VPRVllL01yWEJVNy9GMWtuczd4OW1veEw5LzB6TWs5Mmp3d0xybm5NanIrK1FPOEt6N1V3amdUYWo0ekEyMEtsdHRSVVJvRmZMS3c5Y2Voc3djU2g4QjZxb2JtQTNnREcxaWlqeE56Qnk2VHgrZmRrczlzMXc0RWlMQUVnbTZnRkE1aXhibitmeDJUMHhOZW96M1d0THdHT3RyN0dkSmRZekI0ZjRjRkNPVWhZeXhQTTB3c2xrVjNObnZ1UDJpNkErZUVSSS9sRVBiUlZ0VWwwbXpidEVjWmYwL1NOVXltVFRjOUV4NEdlamxERXg5OEhPTjk0SE1EM1lCVFMyNDRsMXp0NmZpSTJDOEZOdVhUdExRSjJtcWRMeHp6UGtOVjBWdjFwWkNvUEhHbjBUUGgzRXZ5clZZSjRvdDd1WVVyRmdhaEFOY1JqK0R2eTJBK0Ivb2ZMRGs3a3pPV1B1dy9KNTd5d0pKMUFGczZVOTNFN0trNmJVaHk1Z25VRENyL0Z4T0lQK2hpNmdaajlMOUs0TjExeVJmY0JhQ3pNQUw1YVE0Wk44Y21ucTZyK2I0dGNNYmpKM0NtQlpvUVB5Yk9ET0krOHBNeWxibjRCZ2xRSHo0VGdhTy9veVVZU0FXV0hzWmNtcEFVZjIwOHNkaWpDYlYzS253bFNpdEx3SFBoTFV5ODh2dXZMK3ZybFp2Q3o3K2EvQm1hKzVRVDBqWTh2NTd5Y3J3SHFxMmZNajdEZDk0dWNhSWVFVUpaYUxKQ2FOa1lscXZwbXJ2RjBxaE5kN25Mbm42L3J6S2x1MzlyeStXL1h4SVY3RWJlZmdaVnFEalFRQ1l0Wk1HSC8weExaQ3VjUWhrS1RZRXFVZW5meE0vSXJJNjBFY3M4clBXK1VLZ2FYdThjYzFzM21oZitxRzdNcTk2dEViSittdlU4Ym8vcmVrdjJlT1diOGRHWGxrZWd4N0syS1A5SnRRQWVndk5sWDBFV1dpN1JVWHVCdG4zRjM2bFd5dVZ6VU16bDg4SkJXSndISzg3ZkhXZEx2QjBrQW9SSEF5VFQrWkNwRURvdDVqWFlTS3o4K3dDUDhVMHBlaU4rUG02ZnN6eWNjOHJyRjdPVHN6NDdqR0tDNUpSdDNXTy8wWFRPanZXdEhlRHpHbzduaXR2b2lWa0x5NjkvQnJxa0VUQ0ovNzQ2T1MrK2Z6Yk45ZW5zbUczcGlqak9FanBrREhNancyajRIMjdhOTdWZ29ERkNYSmFQZnA3dmF4ZEhmN0o5c2NYNW8zcGVmMk1paERPZkZ0YWFPYi9jVmIxTWl2WWR6Nlh1YkFMVmhCeXpoYXNYZ0Q3dG1JSHNFakhXRk8xNk9vVURaV2VaeFNiSUFwK0hMbEN3dEpFcXBjejBjL0t0ajhmbHVHdHVVVUZiRThnVkg1LzkvMjhqQjNoSlB3SUt4ZUdPenlKaGhBVXVMUlZKRG1oYnhZM0lGSi9vYWdvcEVYaStUREYvc3BHeXZ1eDFvczAzUTlKSkVZeFg1eWkvbi9TTGRrSUZmN2x5WG90VXNFTWFhODhLclVCeWNoRGJEbXQ3b05id2JtUFo1b0ZuWGZHSWpKRVhjZTBnV3ZkMzh4ajJnMG9QT2kzaEFmMGdjUU03YVZwQm1na3NRakdzQThyc1IwTzdncW9BMTh6QUdRZzVFYU1FQ3RUS0ZrT2pLTENpS053dStTUW9IVjIwNEF5WXgrMXZRanhTNWJDbVBDclN6eWEyNExEQVV3NTljdVNEYzZwaUlUZTJMR1djTjRuMzhmZnV4bUUxR09VUFNBZ0JNY2RnYnhOdUdFcjVzb1d2SUZYaWE1bU0xYVMwcERWeUV2bjJmMnRmUjVNSTRISkNxQWlDSXZobWsyYnM4NDdOU1ZyYlY2NHlLWldXYjlIQmUzUUZDSmlWQ0JBMUttYnYreWlMb0Y4VnFKRGlqUmMraGY2S2tmL05YaGc0OE0rRVV5SytrTlVxV0EwL1hvQnRWV3JwZnY1dzVCK0FBajBYdC9WZUx3THRUczdDUnc2TGIrd1Ezck1qWXIvejJ3ZXlYOTZpNThYYm9RNW1LZXZHa241Mkg4aFVUSUtVdEVuc0tocUdwN3labGg3VHZmdURha01wbTJkcE5kYVo5V3dOTURTR3N1TnBFZkd0clBrbWZiekNQazNaR1YrR2dWRDQ2c3hManlZZWlUdXNZMkNkazc5Mi95RFgwRXJXTnNlSk11YklzN3ZlNUpsOTc0RnlHOVpvbEQrOFVEQXVMT0J3aUdadzdVMmVsQ2JRbmlTTTBnZGJnYndXV2VDdXJsUlI2YmtGRUpHN21tL2hiSGtBYk9XZ05BOXlTTkZUNVdhRG9xL3dnaktoeE0wWnkrcXBFeCtld2duOC9IK0E0dXN4UmV6Y05tNGUySmVIcS9PME1EbytmODk1RVRQSFcvc1BreVlYejVaTEsyMEdOUTFBRHVTMHVPQ21MbVNibktCTlZqRyt0UDhZNEwxT2IvY1l4WTJoNXNodXVWUk92ZW9XdVVYaXdPOHhpN3FFaVJJNFZJWXI5cG1kR0FpZ2p2b2dOcTdZRUtSbnhRMXJkazI1ZXFXM2pqWW9hUVRHQlpZWFRCclRZV21seUZGWUVrYWdwclo0cDJSR2paYkY0VnFoVWxlTlVnUG1QRnJXM01sWkFGUWNoWHNtQnBHbjhFM0JLcHZ5Wno4ZWNtTkNKbkM3Smp6azB4V2N3UnlsNzcrQkJDTllMQXE4cE54Wk9XTTJpS2g5UnFNT0F1aFdkcUMxYnZPUW0yMFhUWlQ4eVlSZEtrZDNlQmNiVERKQ3c2eEpSVFFOTUw3dFkyN3plNVlkak4xZ01PaVIyMFlDZW8wT25vb3BNM1p4SmVGc2tEYXpqd0dodEl0WDZhWUxnQld5QWR1V05vL2ZPczM0M0dkUVd1THlHTDhZNHlaTEs5VmFTNk5OSzBwMTJFdEtFRC94anBrYkRiWStJTmRFTWxzQWtmTVYwQmhXSGM5di9TTEtlU2tLcUFFM002aWdKSFFYVkV6ekgvY0x6ZXJwcVZiNks3dndIWFFCVEJBNDA1TkpvS1NBK0xCOGlCeVFoaHN3ajFvOHJDb2pUdEVtdWovTW9xZ2FJUmhLbEZLOEhqNDZJQ1ExSTk3NTNnUlg2WmZLWCswQWZ4YllFVS9ReVU2UE5mQmlKT2g2S3NwTjJiMTNsWktWL05CcTQ5aDBVR3ltSVdCUUVOSFFXcWZBamxHeTJiVDBMdFVWTnhxc3lRa3hqd3l5RUNBOVczK1FvdWlmdk1KMEtISEZFK2VBQVpaVE4yYlpDZVFVc1dqa2dha3hlSGlKcmJIYzdVT3k0MTBDU2FzaTJVVm9tUEt1R0I4MjhZK2MxNXpHcXlHcXpWWDVYUUFhQ2NLTFlnM1o1SWl2M3F2S3AxUDFubS9idHpHMjdoNFNuRFB5QnlSY1g5UWUrdHNneGdldVB1K1RhVUF2NDNCeklHTWk2SlpKT1E3YWFuYmxUN3VpR2pwQUxPV3ZUSmVhQkpDWkhrSmtDWVYyV3lCeUtnR3JhYlRMbkZhbVJKcXF0OElDYW5Ma1Q0anpQbFFJV1NyUWJjWTdLK0paSTVyNkJJZUxIZkVIQmNWSnZPYnM2UTF4ZVVmemNnWE9KU003VE1MR0FFTGlwZUtVNjBXQzNtL2tFZE1OMVp5NmM0THdmeHVPLy9lSmlESWlNWDJHZG9SOThCN2pyRm92bHFBVnRkM3p4VVZ0dXlVd01adCtYUnVVK2lNRHhHYklxYUNrZS9VcmhHd3p2K05KUDVBTGVIWVE3MnI0bS84ZnErRnZ6M1pmOEFjSjhOWktCK1BjRXlCOHNyQU91QkpIZ0ZzL25SYWthQWF0WVpXTEpCdEo2M2ttME5IejcxTFo3VGxXNFVJYWUrbmJHNFRIS3E4WHJjVlY2MEdObVZUa3R0QlIzVlNTaEt6U1Q3SU5McFRaOFhUckVoSFptZVRDSDJ1L0d4eGk2eGtwdXF1MmxMNElxS1pHbU4xakU1a1BqV1dYQVJQem5SaGFJeFJLQjdOTU1taGpCeUVrY0l4aVdybDlubFpXa3J2M2FQaG5BVVlNREtDYkxOc1ZFQVRXL0tsV0ttSE5XM09VcjZGYUc2clc0NXNrbjA2NVkyTUc1eSsrV09BMWFMZW56bi9QWEFkYy9lSS81Zk5kRXlmVkJ2MGY0c1hsbU5uV1BMTDIwbzZjS1FrQmVZcnJUcVVPY3Q4ZExmTXlVZmhNV0Y1YWV3UnZQT09kaWxtbVl2Q2VrczdxKzVqQUtUSklSaGlPQmpIT09pWk5vbXlYTXRlTEJ0L1VqdWpQVEMwUkU4WEVEdzUxMGN1Q1dmeFdqM1F2ZTlSbm1ncng5N1hjKzBTQ0NMeXU4K1JhQjgyc2ZwNnJkVWgyWGptcGMwRHU0MmhUZ1IwdXBVSzJwNW9wMDIyMm1qNXJPdVZvVnBHWWZqKzFQSlY3SnB1ZktrcUtJZEpHbndXMkFVSWh4anFkeWtTSmYwOHNhRHRwTWMvRC9ta1BPZ1VFMktVOGtWVzZ2Q0k0Y1VIdzA5bTFNMFNaT3Z3djM5MDJ4Z2p5L0Y4WnJoRDlrbXBkVThGeFEzYlowREFkYlZhNEJLS0YrekxmejF5dG9rNTQ5SmorTkFHd3NyM1Y0SWN3NXBVVC9NeituQTVLdkgwRU95cnNqNG9vMVFKbXhLRTlXTlhiMkhMZzJnNWwyeHo2TmE1YlAxdUZkK2k5aXhGeGJ1WXZSQzJxSFdoN0VJdXVLVDM1bUxzMVQrSHg1ZUNHMjNtVWdhbmhVOWFPUWx2WCtSSlRrM1ExOHJLOW5Ed2tsSE5TOTJSY29IRndCVW9KaXRFbmRHMURveUhwRmxXclRkRmY1Vmg0bUorYVV4TDFLK2ZtWDRLOStFNWJaSU54Y2Q0b3NpNU9OMWpua0VicEhVM2c1OUt2SVFrVmQwa25WaC94MnJYSzI3MTB2dWpoekVhTDJEOFJWMjdSSjlQWjJrSWM4QUxtSVFoc0pQSWJmbzUwaUtYMExQZm5DUEJIMnowbll3R2J5S1B5ODhieGI0c3NSQTV5NmNQRU1BY3NhQUd2dUVUTE8yZHRLUkdtdXkvdStKcTg0ZFNCWElYQURLZitZclZ4MW5Nam1QTGRzeEFUZHpBVi85NUVXdFl3RTNrSVR1U0JCbVkrUFFNQVpjU05IcHdFUzg2d0ltR2hHL1hJUEN1QzhiUXJGbi8rWnhURXNRSEZCdDNiOTZNOU5VMzdHMHdyMXJQeU1CbVkzNkJwelhRSDZLZmtrTzNMQW9WWFRURktSRVgrOUNRMEhkNnFHMHBFN0hJaXZMSEZjTll6d1ppZU1kMlhCa1Qrbk9mOTN5d0NrZVpBT2YzRDFOSWJ2Q2Z2V2Q4UU5wT3RKbXlxeFQ5NlhkUWhuMDgzNk9XM3V0WXRHSDRncVVZbHVNU2ZnTnlzTHFvcTBmeGhkNGkxbVB3TFFGbWdFYlRPdUJQbkJaR1pZWkFKRTViZFNPUzVYbFpoekhNejc1YWpmUFc5TVRiNGtDMEFyM1ZtUEhTa1lzRXNpUXdvSmRHUFE5MHhETTlreSthKzlIZTBIUUdaaitBeFBlSEM0Q1I2aUdUK2hyWDMzeWRNK1pwNDNqbExRTTgyVlRVWXN2MndWNUViOEVWVGhNU2hKVXhleFNrOGRBU0hpdWZaeHdBajhCSnVTNjhvUDZwbmwzbTZaTWVzZnBYVE1reTNXZFMwZHhnRjhBUUtxM3dwRWtqZUluUDdHZGx0ZWRRSGNkd2Q2YVl2ZlVFeGtyNFRHclA0c0ZWb2R3M0pvRFRjUXg5WWF1YW5Uc1VMNmhqZ1BFN0Ezak8yZk1xWjMyYjlRQjd1QWwyTkZtanJYc0hwUWsyMERMQVFxVlNLekVJRndDaWhoODlUODB3SGQ1QXdSdmpSdzkvN28zNTBjWFZpMElzNG5CZnZjd09nNWNTcGlZMXErMU4yWER2L09heU82eUo3dnQ0OGJoWkJXWFU2N2E1bEhNUEpGSk16eGdUN0R6VmVMZ0NpcFhoblUyK3hCZzh5eWcyaHJNcjJGalBlMmpjbW9zdWFhVEpkWEFIazFBQjZ0WVI1a05ZcnF4eWY0Uk14ZHpyZEdrcGx2MS9ISVAxWm9hL2d3dTFDT1hBSnplUkQ0VGpKTE9yNlRIL1F1cmppRVJ4RXV4dituSDdyR2Y1K1liellXMEs1L3l3Z3kyN0prUUg5UkZ1WmpHVVlIZFJIOVRBcFZxSUNJYjFRdkpKZ3JVS0hacU1IcTExVmxZeEFaT2JPV05IdDVWMEhGbmVNL2pDZWVoNFlzQmVIcmFQYzdLc2pWUjBEc0ZpZTltZFhwU01VM0h6QzAzeW41aXZZUnFuS0ZGaVE0cDJMM2daSHJvdXNvTXBNeE12RnBvcS9odjVDUFBrM1I5TU5aZ0x5dEtEaTd2UjVSbTY4bm5ackJyb0psUm1LMG04Z3UrNFBSekdUeU03VzNKYXNtWStmSnJ5bmVINmVJTEltbWUxSGpEV3JxZjFqdDl6eE8yWUE4QzkxYlEwM3o3dTE3OWFBdjcvdG9YLy9yV1gvOWFNLy8rc3V3S0hJTzVYb0VwMTJSYitZQUFBQUFBPT0iIHg9IjYiIHk9Ii00IiB3aWR0aD0iMTEyIiBoZWlnaHQ9IjExMiIgZmlsdGVyPSJ1cmwoI2dsb3cpIi8+DQogICAgICA8Y2lyY2xlIGN4PSI2MiIgY3k9IjY0IiByPSI0NSIgZmlsbD0idXJsKCNnbG9zcykiLz4NCiAgICA8L2c+DQogICAgPCEtLSBORVchIGFjcm9zcyB0aGUgYmFkZ2UgLS0+DQogICAgPGcgdHJhbnNmb3JtPSJyb3RhdGUoLTEwIDk4IDc4KSI+DQogICAgICA8dGV4dCB4PSI5OCIgeT0iOTIiIHRleHQtYW5jaG9yPSJtaWRkbGUiIGZvbnQtZmFtaWx5PSInQXJpYWwgQmxhY2snLCdTZWdvZSBVSSBCbGFjaycsSW1wYWN0LHNhbnMtc2VyaWYiIGZvbnQtc2l6ZT0iMzgiIGZvbnQtd2VpZ2h0PSI5MDAiIGxldHRlci1zcGFjaW5nPSItMSINCiAgICAgICAgICAgIGZpbGw9InVybCgjZ29sZCkiIHN0cm9rZT0iIzNhMjQxNSIgc3Ryb2tlLXdpZHRoPSI5IiBzdHJva2UtbGluZWpvaW49InJvdW5kIiBwYWludC1vcmRlcj0ic3Ryb2tlIj5ORVchPC90ZXh0Pg0KICAgICAgPHRleHQgeD0iOTgiIHk9IjkyIiB0ZXh0LWFuY2hvcj0ibWlkZGxlIiBmb250LWZhbWlseT0iJ0FyaWFsIEJsYWNrJywnU2Vnb2UgVUkgQmxhY2snLEltcGFjdCxzYW5zLXNlcmlmIiBmb250LXNpemU9IjM4IiBmb250LXdlaWdodD0iOTAwIiBsZXR0ZXItc3BhY2luZz0iLTEiDQogICAgICAgICAgICBmaWxsPSJub25lIiBzdHJva2U9IiMxYzEwMDgiIHN0cm9rZS13aWR0aD0iMiIgc3Ryb2tlLWxpbmVqb2luPSJyb3VuZCIgb3BhY2l0eT0iLjU1Ij5ORVchPC90ZXh0Pg0KICAgIDwvZz4NCiAgICA8IS0tIHNwYXJrbGVzIC0tPg0KICAgIDxwYXRoIGQ9Ik0xNDAgMTQgbDMgNy41IDcuNSAzIC03LjUgMyAtMyA3LjUgLTMgLTcuNSAtNy41IC0zIDcuNSAtM3oiIGZpbGw9IiNmMmNkNmIiIHN0cm9rZT0iI2ZmZiIgc3Ryb2tlLXdpZHRoPSIxLjUiLz4NCiAgICA8cGF0aCBkPSJNMTI2IDExMiBsMiA1IDUgMiAtNSAyIC0yIDUgLTIgLTUgLTUgLTIgNSAtMnoiIGZpbGw9IiNmZmYiLz4NCiAgPC9nPg0KPC9zdmc+DQo=',POP:'',CLICK:''};
 const UPDATE='2026-12-08a',WN_KEY='tsc_whatsnew_v1';
 const wnSeen=()=>{try{return localStorage.getItem(WN_KEY)===UPDATE;}catch(e){return false;}};
 if(firstVisit)try{if(localStorage.getItem(WN_KEY)===null)localStorage.setItem(WN_KEY,UPDATE);}catch(e){}
 function clickMe(){if(!SITE.clickMe||wnSeen())return;const host=document.getElementById('logo');if(!host||host.querySelector('.tsc-click'))return;   // on the logo itself, over the end of the name
  const b=document.createElement('button');b.type='button';b.className='tsc-click';b.setAttribute('aria-label','What\u2019s new: click to read');b.innerHTML='<img src="'+SRC.CLICK+'" alt="">';
  b.addEventListener('click',e=>{e.preventDefault();e.stopPropagation();try{localStorage.setItem(WN_KEY,UPDATE);}catch(x){}document.querySelectorAll('.tsc-click').forEach(x=>x.remove());if(typeof TSC_MENU!=='undefined')TSC_MENU.open('new');});
  if(getComputedStyle(host).position==='static')host.style.position='relative';host.appendChild(b);}
 function stick(el,kind,id){if(getComputedStyle(el).position==='static')el.style.position='relative';
  const img=Object.assign(document.createElement('img'),{src:kind==='POP'?SRC.POP:SRC.NEW,alt:'',className:kind==='POP'?'tsc-pop':'tsc-new',draggable:false});
  img.setAttribute('aria-hidden','true');img.dataset.stk=id;el.appendChild(img);if(kind==='NEW')el.dataset.newSticker=id;}
 function place(){clickMe();
  // every button for the most-used feature (the home screen's and the board's), not just the first, which may be hidden
  if(POPULAR)for(const pop of document.querySelectorAll(POPULAR.sel)){if(pop.querySelector(':scope > .tsc-pop'))continue;
   pop.querySelectorAll(':scope > .tsc-new').forEach(x=>x.remove());delete pop.dataset.newSticker;stick(pop,'POP',POPULAR.id);}
  for(const n of NEW){if(seen.has(n.id))continue;
   for(const el of document.querySelectorAll(n.sel)){if(el.hidden||el.disabled||el.querySelector(':scope > .tsc-new, :scope > .tsc-pop'))continue;stick(el,'NEW',n.id);}}}
 // Pop: a copy of the sticker swells, spins and vanishes in a burst of stars (gold, ivory and green).
 function burst(img){const r=img.getBoundingClientRect();if(!r.width)return;const fx=document.createElement('div');fx.className='tsc-stk-fx';
  fx.style.cssText='left:'+(r.left+r.width/2)+'px;top:'+(r.top+r.height/2)+'px';const g=Object.assign(document.createElement('img'),{src:SRC.NEW,alt:''});g.style.width=r.width+'px';fx.appendChild(g);
  ['#f2cd6b','#ffffff','#3ee28c','#d6b26a','#f2cd6b','#ffffff','#3ee28c','#d6b26a'].forEach((c,i)=>{const s=document.createElement('i');const a=i/8*Math.PI*2+Math.random()*.4,d=34+Math.random()*22;
   s.style.cssText='--dx:'+Math.cos(a)*d+'px;--dy:'+Math.sin(a)*d+'px;--c:'+c+';animation-delay:'+(60+i*12)+'ms';fx.appendChild(s);});
  document.body.appendChild(fx);setTimeout(()=>fx.remove(),900);}
 document.addEventListener('click',e=>{const el=e.target.closest&&e.target.closest('[data-new-sticker]');if(!el)return;const id=el.dataset.newSticker;if(seen.has(id))return;
  seen.add(id);save();const own=el.querySelector(':scope > .tsc-new');if(own)burst(own);
  document.querySelectorAll('.tsc-new[data-stk="'+id+'"]').forEach(i=>{if(i.parentElement)delete i.parentElement.dataset.newSticker;i.remove();});},true);
 // The page re-renders often (chips, the step panel): re-place after each change, batched.
 let queued=false;new MutationObserver(()=>{if(queued)return;queued=true;setTimeout(()=>{queued=false;place();},60);}).observe(document.body,{childList:true,subtree:true});
 const css=`.tsc-new{position:absolute;top:-23px;right:-30px;width:42px;height:auto;z-index:6;pointer-events:none;transform-origin:50% 55%;
  animation:tsc-new-wiggle 3.2s ease-in-out infinite;filter:drop-shadow(0 2px 3px rgba(0,0,0,.4))}
.tsc-pop{position:absolute;bottom:-20px;right:-14px;width:54px;height:auto;z-index:6;pointer-events:none;transform:rotate(8deg);filter:drop-shadow(0 3px 6px rgba(0,0,0,.6))}
[role=tab] .tsc-new{width:24px;top:-1px;right:-1px}.row>.b8:last-child .tsc-new{right:-4px}
.tsc-click{position:absolute;right:-58px;top:-27px;width:62px;padding:0;border:0;background:none;cursor:pointer;z-index:30;animation:tsc-bob 2.4s ease-in-out infinite;filter:drop-shadow(0 3px 6px rgba(0,0,0,.6))}.tsc-click img{width:100%;display:block}
@keyframes tsc-bob{0%,100%{transform:rotate(-6deg) translateY(0)}50%{transform:rotate(-2deg) translateY(-3px)}}
.chip .tsc-new,.rs-btns .tsc-new{width:30px;top:-13px;right:-10px}
/* a list of full-width buttons (TimeSkipChess's Site list): inside the button's right end, so it is clearly that button's */
#hmNav .tsc-new{width:34px;top:calc(50% - 16px);right:8px}
/* Chess Atlas's toolbar icons: smaller, so neighbours stay readable */
header .tsc-new{width:32px;top:-13px;right:-14px}
@media(max-width:600px){.tsc-pop{width:50px;bottom:-18px;right:-10px}.tsc-new{width:36px;top:-19px;right:-24px}.tsc-click{width:50px;right:-44px;top:-22px}[role=tab] .tsc-new{width:24px;top:-1px;right:-1px}}
@keyframes tsc-new-wiggle{0%,82%,100%{transform:rotate(0) scale(1)}86%{transform:rotate(-9deg) scale(1.08)}90%{transform:rotate(8deg) scale(1.08)}94%{transform:rotate(-4deg) scale(1.03)}}
.tsc-stk-fx{position:fixed;z-index:9999;pointer-events:none;width:0;height:0}
.tsc-stk-fx img{position:absolute;left:0;top:0;translate:-50% -50%;animation:tsc-stk-pop .55s cubic-bezier(.2,.9,.3,1.3) forwards}
.tsc-stk-fx i{position:absolute;left:-4px;top:-4px;width:8px;height:8px;background:var(--c);opacity:0;clip-path:polygon(50% 0,62% 38%,100% 50%,62% 62%,50% 100%,38% 62%,0 50%,38% 38%);animation:tsc-stk-star .6s ease-out forwards}
@keyframes tsc-stk-pop{0%{transform:scale(1) rotate(0);opacity:1}35%{transform:scale(1.45) rotate(-16deg);opacity:1}100%{transform:scale(0) rotate(160deg);opacity:0}}
@keyframes tsc-stk-star{0%{transform:translate(0,0) scale(.4);opacity:0}25%{opacity:1}100%{transform:translate(var(--dx),var(--dy)) scale(1.3) rotate(90deg);opacity:0}}
@media (prefers-reduced-motion:reduce){.tsc-new,.tsc-click{animation:none}.tsc-stk-fx img{animation:tsc-stk-fade .3s forwards}.tsc-stk-fx i{display:none}@keyframes tsc-stk-fade{to{opacity:0}}}`;
 const st=document.createElement('style');st.textContent=css;document.head.appendChild(st);
 setTimeout(place,0);
 return {reset(){seen.clear();save();try{localStorage.removeItem(WN_KEY);}catch(e){}place();},ids:NEW.map(n=>n.id),update:UPDATE};
})();

