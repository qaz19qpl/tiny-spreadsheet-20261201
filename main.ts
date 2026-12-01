import fs from 'node:fs';
const I=process.env.MAKEFUN_INPUT_DIR||'/input',O=process.env.MAKEFUN_OUTPUT_DIR||'/output';
const VE={e:'#VALUE!'},DE={e:'#DIV/0!'},RE={e:'#REF!'},NE={e:'#NAME?'},NA={e:'#N/A'},UE={e:'#NUM!'},CE={e:'#CIRC!'};
const $=v=>v&&typeof v=='object';
const EP=Date.UTC(1899,11,30);
const N=v=>{
if($(v))return v;
if(typeof v=='number')return v;
if(typeof v!='string')return v===null?0:v?1:0;
const s=v.trim();
if(!/^[+-]?(\d*\.?\d+)(e[+-]?\d+)?%?$/i.test(s))return VE;
let x=+s.replace(/%$/,'');
return/%$/.test(s)?x/100:x;};
const T=v=>{
if($(v)||typeof v=='string')return v;
if(v===null)return'';
return typeof v=='boolean'?(v?'TRUE':'FALSE'):''+(+v.toPrecision(15));};
const B=v=>$(v)?v:typeof v=='boolean'?v:v===null?false:typeof v=='number'?v!==0:(v=v.toLowerCase())==='true'?true:v==='false'?false:VE;
const C=(a,b)=>typeof a=='number'?a<b?-1:a>b?1:0:typeof a=='boolean'?a===b?0:a?1:-1:(a=a.toLowerCase(),b=b.toLowerCase(),a<b?-1:a>b?1:0);
const Z=(v,o)=>v===null?(typeof o=='number'?0:typeof o=='string'?'':false):v;
const D=(o,a,b)=>{
a=Z(a,b);b=Z(b,a);
const k=typeof a===typeof b?C(a,b):typeof a=='number'||typeof a=='string'&&typeof b=='boolean'?-1:1;
return o==='='?k===0:o==='<>'?k!==0:o==='<'?k<0:o==='>'?k>0:o==='<='?k<=0:k>=0;};
const rc=s=>[s.charCodeAt(0)-65,+s.slice(1)];
const R=n=>{
if(n[0]!=='ref'&&n[0]!=='range')return null;
const A=rc(n[1]),B=n[0]==='range'?rc(n[2]):A;
const a=Math.min(A[1],B[1]),b=Math.max(A[1],B[1]),c=Math.min(A[0],B[0]),d=Math.max(A[0],B[0]),o=[];
for(let r=a;r<=b;r++)for(let q=c;q<=d;q++)o.push(String.fromCharCode(65+q)+r);
return[o,d-c+1,b-a+1];};
const L=(v,cs,t)=>{let b=-1;for(let i=0;i<cs.length;i++){const c=cs[i];if(c===null||$(c)||typeof c!==typeof v)continue;const k=C(c,v);if(t===0){if(!k)return i;}else if(k*t>0)break;else b=i;}return b;};
let Tt,P,GR;
const BP=o=>o==='^'?5:'*/'.includes(o)?4:'+-'.includes(o)?3:o==='&'?2:'=<> <= >='.includes(o)?1:-1;
function tk(s){const t=[],re=/([\d.]+)|("(?:[^"]|"")*")|(\$?[A-Za-z]\$?\d+)|([A-Za-z]+)|(<=|>=|<>|[-()<>+*/^&%:=,.])/g;let m;while((m=re.exec(s))){if(m[1])t.push(['n',+m[1]]);else if(m[2])t.push(['s',m[2].slice(1,-1).replace(/""/g,'"')]);else if(m[3])t.push(['r',m[3].replace(/\$/g,'').toUpperCase()]);else if(m[4])t.push(['w',m[4].toUpperCase()]);else t.push(['o',m[5]]);}return t;}
function is(c){const t=Tt[P];return t&&t[0]==='o'&&t[1]===c;}
function pe(m){let l;if(is('-')||is('+')){const o=Tt[P++][1],e=pe(6);l=o==='-'?['neg',e]:e;}else l=pp();for(;;){const u=Tt[P];if(!u||u[0]!=='o')break;if(u[1]==='%'){P++;l=['pct',l];continue;}const p=BP(u[1]);if(p<m)break;P++;l=[u[1],l,pe(p+1)];}return l;}
function pp(){const t=Tt[P++];if(!t)return['name'];if(t[0]==='n'||t[0]==='s')return t[1];if(t[0]==='r'){if(is(':')){P++;const u=Tt[P++],n=['range',t[1],u[1]];GR.push(...R(n)[0]);return n;}GR.push(t[1]);return['ref',t[1]];}if(t[0]==='o'&&t[1]==='('){const e=pe(0);P++;return e;}if(t[0]==='w'){const w=t[1];if(is('(')){P++;const a=[];if(!is(')'))for(;;){a.push(pe(0));if(!is(','))break;P++;}P++;return['call',w,a];}return w==='TRUE'?!0:w==='FALSE'?!1:['name'];}return['name'];}
let lit,frm,memo,cyc,txt;
function V(r){
if(r in memo)return memo[r];
if(r in cyc)return CE;
if(r in frm)return memo[r]=ev(frm[r][0]);
if(r in lit)return lit[r];
return null;}
const E2=x=>{const v=ev(x);return $(v)?v:N(v);};
function AI(x){const n=E2(x);if($(n))return n;return Math.trunc(n);}
function A(f,a){
let s=0,c=0,mn=Infinity,mx=-Infinity;
for(const x of a){
const rf=x[0]==='ref'||x[0]==='range';
const vs=rf?R(x)[0].map(V):[ev(x)];
for(const v of vs){
if($(v)){if(f==='COUNT')continue;return v;}
if(typeof v==='number'){c++;s+=v;if(v<mn)mn=v;if(v>mx)mx=v;continue;}
if(!rf){
if(f==='COUNT'){if(typeof v==='boolean')c++;else if(typeof v==='string'&&!$(N(v)))c++;}
else{const q=N(v);if($(q))return q;c++;s+=q;if(q<mn)mn=q;if(q>mx)mx=q;}
}
}
}
return f==='COUNT'?c:f==='SUM'?isFinite(s)?s:UE:f==='AVERAGE'?c===0?DE:isFinite(s)?s/c:UE:c===0?0:f==='MIN'?mn:mx;}
function VL(a){
if(a.length<3||a.length>4)return VE;
const v=ev(a[0]);if($(v))return v;
if(v===null)return NA;
const g=R(a[1]);if(!g)return VE;
const[cs,w,h]=g;
const col=AI(a[2]);if($(col))return col;
let ap=!0;
if(a.length===4){ap=B(ev(a[3]));if($(ap))return ap;}
if(col<1)return VE;
if(col>w)return RE;
const i=L(v,cs.filter((_,j)=>!(j%w)).map(V),ap?1:0);
if(i<0)return NA;
return V(cs[i*w+col-1]);}
function IX(a){
if(a.length<2||a.length>3)return VE;
const g=R(a[0]);if(!g)return VE;
const[cs,w,h]=g;
const x=AI(a[1]);if($(x))return x;
let row,col;
if(a.length===2){row=h===1&&w>1?1:x;col=h===1&&w>1?x:1;}
else{row=x;col=AI(a[2]);if($(col))return col;}
if(row<1||col<1)return VE;
if(row>h||col>w)return RE;
return V(cs[(row-1)*w+col-1]);}
function MT(a){
if(a.length<2||a.length>3)return VE;
const v=ev(a[0]);if($(v))return v;
if(v===null)return NA;
const g=R(a[1]);if(!g)return VE;
let t=a.length===3?AI(a[2]):1;
if($(t))return t;
t=t===0?0:t>0?1:-1;
if(g[2]>1&&g[1]>1)return NA;
const i=L(v,g[0].map(V),t);
return i<0?NA:i+1;}
function AR(n){
const a=E2(n[1]),b=$(a)?a:E2(n[2]);
if($(a))return a;
if($(b))return b;
const k=n[0];let x;
if(k==='/'){if(b===0)return DE;x=a/b;}
else if(k==='^'){if(a===0&&b===0)return UE;if(a===0&&b<0)return DE;x=Math.pow(a,b);if(x!==x)return UE;}
else x=k==='+'?a+b:k==='-'?a-b:a*b;
return isFinite(x)?x:UE;}
function F(f,a){
if(f==='IF'){
if(a.length<2||a.length>3)return VE;
const b=B(ev(a[0]));if($(b))return b;
return b?ev(a[1]):a.length===3?ev(a[2]):!1;}
if(/^(SUM|AVERAGE|MIN|MAX|COUNT)$/.test(f)){
if(!a.length)return VE;
return A(f,a);}
if(f==='CONCAT'){
if(!a.length)return VE;
let s='';
for(const x of a){const vs=x[0]==='ref'||x[0]==='range'?R(x)[0].map(V):[ev(x)];for(const v of vs){if($(v))return v;s+=T(v);}}
return s;}
if(f==='LEFT'||f==='RIGHT'||f==='LEN'){
if(a.length<1||a.length>2||f==='LEN'&&a.length!==1)return VE;
const s=T(ev(a[0]));if($(s))return s;
if(f==='LEN')return s.length;
let n=a.length===2?AI(a[1]):1;
if($(n))return n;
if(n<0)return VE;
return f==='LEFT'?s.slice(0,n):n===0?'':s.slice(-n);}
if(f==='DATE'){
if(a.length!==3)return VE;
const z=a.map(AI);
for(const v of z)if($(v))return v;
if(z[0]<1900||z[0]>9999)return UE;
const t=Date.UTC(z[0],z[1]-1,z[2]),q=new Date(t);
let s=Math.floor((t-EP)/864e5);
if(q.getUTCFullYear()===1900&&q.getUTCMonth()<2)s--;
if(s<61||s>2958465)return UE;
return s;}
if(f==='YEAR'||f==='MONTH'||f==='DAY'){
if(a.length!==1)return VE;
const x=E2(a[0]);if($(x))return x;
const s=Math.floor(x);
if(s<61||s>2958465)return UE;
const q=new Date(EP+s*864e5);
return[q.getUTCFullYear(),q.getUTCMonth()+1,q.getUTCDate()]['YMD'.indexOf(f[0])];}
return f==='VLOOKUP'?VL(a):f==='INDEX'?IX(a):f==='MATCH'?MT(a):NE;}
function ev(n){
if(!Array.isArray(n))return n;
switch(n[0]){
case 'name':case 'range':return n[0]==='name'?NE:VE;
case 'ref':return V(n[1]);
case 'neg':{const x=E2(n[1]);return $(x)?x:-x||0;}
case 'pct':{const x=E2(n[1]);return $(x)?x:x/100;}
case '+':case '-':case '*':case '/':case '^':return AR(n);
case '&':{const l=ev(n[1]);if($(l))return l;const r=ev(n[2]);return $(r)?r:T(l)+T(r);}
case '=':case '<>':case '<':case '>':case '<=':case '>=':{const l=ev(n[1]);if($(l))return l;const r=ev(n[2]);return $(r)?r:D(n[0],l,r);}
case 'call':return F(n[1],n[2]);
}
return VE;}
for(const id of fs.readdirSync(I)){
txt=fs.readFileSync(I+'/'+id+'/workbook.txt','utf8');
lit={};frm={};memo={};cyc={};
for(const l of txt.split('\n')){
const[r,c]=l.split('\t');
if(c===undefined)continue;
if(c[0]==='='){let a;try{Tt=tk(c.slice(1));P=0;GR=[];a=pe(0);}catch{a=['name'];GR=[];}frm[r]=[a,GR];}
else lit[r]=c[0]==="'"?c.slice(1):c==='TRUE'?true:c==='FALSE'?false:/^-?[\d.]+$/.test(c)?+c:c;}
for(const r in frm){
const s={},q=[...frm[r][1]];
while(q.length){const x=q.pop();if(x===r){cyc[r]=1;break;}if(!s[x]){s[x]=1;if(frm[x])q.push(...frm[x][1]);}}}
const out=[];
for(const r in frm){let v;try{v=V(r);}catch{v=VE;}out.push(r+'\t'+(v===null?'0':$(v)?v.e:typeof v=='number'?''+v:typeof v=='string'?JSON.stringify(v):T(v))+'\n');}
fs.mkdirSync(O+'/'+id,{recursive:!0});
fs.writeFileSync(O+'/'+id+'/values.txt',out.join(''));}
