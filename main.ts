import{mkdirSync as mk,readdirSync as rd,readFileSync as rf,writeFileSync as wf}from'node:fs';
const B={},E=c=>({e:c}),X=v=>v?.e!==undefined,un=v=>{if(X(v))throw v;return v},
tn=v=>typeof v=='number',D='#DIV/0!',V='#VALUE!',R='#REF!',N='#NAME?',A='#N/A',W='#NUM!',C='#CIRC!';
function n2(v){if(v===B)return 0;if(tn(v))return v;if(typeof v=='boolean')return v?1:0;
let s=v.trim(),p=s.endsWith('%');if(p)s=s.slice(0,-1);
if(!/^[+-]?(\d+(\.\d*)?|\.\d+)([eE][+-]?\d+)?$/.test(s))throw E(V);return p?Number(s)/100:Number(s)}
function t2(v){if(v===B)return'';if(typeof v=='string')return v;
return tn(v)?String(Number(v.toPrecision(15))):v?'TRUE':'FALSE'}
function b2(v){if(v===B)return false;if(typeof v=='boolean')return v;if(tn(v))return v!==0;
const s=v.toUpperCase();if(s=='TRUE')return true;if(s=='FALSE')return false;throw E(V)}
function cmp(a,b){const df=(v,o)=>v===B?(typeof o=='number'?0:typeof o=='string'?'':false):v;
a=df(a,b);b=df(b,a);
const x=typeof a,y=typeof b;
if(x!=y)return x=='number'?-1:y=='number'?1:x=='string'?-1:1;
if(x=='number')return a<b?-1:a>b?1:0;
if(x=='string'){a=a.toLowerCase();b=b.toLowerCase();return a<b?-1:a>b?1:0}
return a===b?0:a?1:-1}
function parse(s){let i=0;const PR={'=':1,'<>':1,'<':1,'>':1,'<=':1,'>=':1,'&':2,'+':3,'-':3,'*':4,'/':4,'^':5},
pk=()=>{while(s[i]==' ')i++;return s[i]},wm=/^(\$?)([A-Za-z]+)(\$?)(\d*)/;
function ex(mp){let l=pf();for(;;){const c=pk(),w=s.slice(i,i+2),op=PR[w]?w:PR[c]?c:null;
if(!op||PR[op]<mp)return l;i+=op.length;l=['b',op,l,ex(PR[op]+1)]}}
function pf(){let x=sg();for(;;){if(pk()=='%'){i++;x=['p',x]}else return x}}
function sg(){const c=pk();if(c=='-'){i++;return['g',sg()]}if(c=='+'){i++;return sg()}return at()}
function at(){const c=pk();if(c===undefined)return['w'];
if(/\d/.test(c)||c=='.'&&/\d/.test(s[i+1]||'')){const m=/^(\d+(\.\d*)?|\.\d+)/.exec(s.slice(i));i+=m[0].length;return['v',Number(m[0])]}
if(c=='"'){const m=/^"((?:[^"]|"")*)"?/.exec(s.slice(i));i+=m[0].length;return['v',m[1].replace(/""/g,'"')]}
if(c=='('){i++;const e=ex(1);if(pk()==')')i++;return e}
if(/[A-Za-z$]/.test(c)){const g=wm.exec(s.slice(i)),t=g[0];i+=t.length;
if(pk()=='('){i++;const a=[];if(pk()!=')')for(;;){a.push(ex(1));if(pk()!=',')break;i++}if(pk()==')')i++;return['c',t.toUpperCase(),a]}
const L=g[2],G=g[4];
if(G&&L.length==1){const c1=L.toUpperCase().charCodeAt(0)-64,r1=parseInt(G,10);
if(pk()==':'){i++;const e2=at();return['r',Math.min(c1,e2[1]),Math.min(r1,e2[2]),Math.max(c1,e2[1]),Math.max(r1,e2[2])]}
return['f',c1,r1]}
const up=L.toUpperCase();if(!G&&(up=='TRUE'||up=='FALSE'))return['v',up=='TRUE'];return['w']}
i++;return['w']}
return ex(1)}
function solve(text){const M=new Map(),ord=[];
for(const line of text.split('\n')){if(!line)continue;const tb=line.indexOf('\t');if(tb<0)continue;
const ref=line.slice(0,tb),ct=line.slice(tb+1);if(!/^[A-Z]\d+$/.test(ref))continue;
const key=(ref.charCodeAt(0)-64)+','+parseInt(ref.slice(1),10),
cl=ct[0]=='='?{f:parse(ct.slice(1))}:{v:ct[0]=="'"?ct.slice(1):ct=='TRUE'?true:ct=='FALSE'?false:/^-?\d+(\.\d+)?$/.test(ct)?Number(ct):ct};
M.set(key,cl);if(cl.f)ord.push([ref,key])}
const memo=new Map(),K=(c,r)=>c+','+r,adj=new Map(),
ls2=(a,b,c,d)=>{const o=[];for(let r=b;r<=d;r++)for(let q=a;q<=c;q++)o.push(K(q,r));return o},
refs=(nd,o)=>{const t=nd[0];
if(t=='f'||t=='r')o.push(...ac(nd));
else if(t=='b'){refs(nd[2],o);refs(nd[3],o)}
else if(t=='g'||t=='p')refs(nd[1],o);
else if(t=='c')for(const a of nd[2])refs(a,o)};
for(const[k,cl]of M)if(cl.f){const o=[];refs(cl.f,o);adj.set(k,o.filter(q=>M.get(q)?.f))}
const circ=new Set();
for(const k of adj.keys()){const seen=new Set(),st=[...adj.get(k)];
while(st.length){const w=st.pop();if(w==k){circ.add(k);break}
if(!seen.has(w)){seen.add(w);for(const q of adj.get(w))st.push(q)}}}
const cell=k=>{const c=M.get(k);if(!c)return B;if(!c.f)return c.v;if(circ.has(k))return E(C);
let v=memo.get(k);if(v===undefined){try{v=ev(c.f)}catch(e){v=e}memo.set(k,v)}return v};
function ac(nd){return nd[0]=='f'?[K(nd[1],nd[2])]:nd[0]=='r'?ls2(nd[1],nd[2],nd[3],nd[4]):null}
function lk(list,val,ty){const vt=typeof val;let f=-1;
for(let k=0;k<list.length;k++){const cv=list[k];if(cv===B||X(cv)||typeof cv!=vt)continue;
const c=cmp(cv,val);if(ty==1){if(c>0)break;f=k}else if(ty==-1){if(c<0)break;f=k}else if(c==0)return k}return f}
const th=c=>{throw E(c)},uv=a=>un(ev(a)),iv=a=>Math.trunc(n2(uv(a))),
ls=(a,b,c,d)=>ls2(a,b,c,d).map(k=>cell(k)),
itr=(a,f)=>{const cs=ac(a);if(cs)for(const k of cs)f(cell(k),1);else f(ev(a),0)},
rf2=a=>{if(a[0]!='f'&&a[0]!='r')th(V);return a[0]=='f'?[a[1],a[2],a[1],a[2]]:a.slice(1)};
function ev(nd){const t=nd[0];if(t=='v')return nd[1];if(t=='w')th(N);
if(t=='f')return cell(K(nd[1],nd[2]));if(t=='r')th(V);
if(t=='g'||t=='p'){const v=n2(uv(nd[1]));return t=='g'?-v:v/100}
if(t=='b'){const o=nd[1],l=un(ev(nd[2]));
if(!'+-*/^'.includes(o)){const r=un(ev(nd[3]));
if(o=='&')return t2(l)+t2(r);const c=cmp(l,r);
return{'=':c==0,'<>':c!=0,'<':c<0,'>':c>0,'<=':c<=0,'>=':c>=0}[o]}
const a=n2(l),b=n2(un(ev(nd[3])));
const v=o=='+'?a+b:o=='-'?a-b:o=='*'?a*b:o=='/'?(b==0?th(D):a/b):a==0&&b==0?th(W):a==0&&b<0?th(D):Math.pow(a,b);
if(!Number.isFinite(v))th(W);return v}
const nm=nd[1],ar=nd[2],AR={SUM:9,AVERAGE:9,MIN:9,MAX:9,COUNT:9,CONCAT:9,IF:3,VLOOKUP:4,INDEX:3,MATCH:3,LEFT:2,RIGHT:2,LEN:1,DATE:3,YEAR:1,MONTH:1,DAY:1},
MN={IF:2,VLOOKUP:3,INDEX:2,MATCH:2,DATE:3},z=AR[nm];
if(!z)th(N);if(ar.length>z||ar.length<(MN[nm]||1))th(V);
if('SUM AVERAGE MIN MAX'.includes(nm)){const ns=[];
for(const a of ar)itr(a,(v,r)=>{if(X(v))throw v;if(tn(v))ns.push(v);else if(!r)ns.push(n2(v))});
if(nm=='MIN')return ns.length?Math.min(...ns):0;if(nm=='MAX')return ns.length?Math.max(...ns):0;
const s=ns.reduce((a,b)=>a+b,0);if(!Number.isFinite(s))th(W);return nm=='SUM'?s:ns.length?s/ns.length:E(D)}
if(nm=='COUNT'){let ct=0;
for(const a of ar)itr(a,(v,r)=>{if(r){if(tn(v))ct++}
else{if(X(v)||v===B)return;if(tn(v)||typeof v=='boolean')ct++;else try{n2(v);ct++}catch(e){}}});
return ct}
if(nm=='IF')return b2(uv(ar[0]))?ev(ar[1]):ar.length==3?ev(ar[2]):false;
if(nm=='VLOOKUP'||nm=='MATCH'){const val=uv(ar[0]);if(val===B)th(A);const d=rf2(ar[1]);
if(nm=='VLOOKUP'){const col=iv(ar[2]),ap=ar.length==4?b2(uv(ar[3])):true;
if(col<1)th(V);if(col>d[2]-d[0]+1)th(R);
const z2=lk(ls(d[0],d[1],d[0],d[3]),val,ap?1:0);return z2<0?th(A):cell(K(d[0]+col-1,d[1]+z2))}
const ty=ar.length==3?Math.sign(iv(ar[2])):1;
if(d[3]-d[1]+1>1&&d[2]-d[0]+1>1)th(A);
const z2=lk(ls(d[0],d[1],d[2],d[3]),val,ty);return z2<0?E(A):z2+1}
if(nm=='INDEX'){const d=rf2(ar[0]),h=d[3]-d[1]+1,w=d[2]-d[0]+1,q=iv(ar[1]);
const row=ar.length==3||h>1||w==1?q:1,col=ar.length==3?iv(ar[2]):h==1&&w>1?q:1;
if(row<1||col<1)th(V);if(row>h||col>w)th(R);return cell(K(d[0]+col-1,d[1]+row-1))}
if(nm=='CONCAT'){let o='';for(const a of ar)itr(a,v=>{if(X(v))throw v;o+=t2(v)});return o}
if('LEFT RIGHT'.includes(nm)){const s=t2(uv(ar[0])),q=ar.length==2?iv(ar[1]):1;
if(q<0)th(V);return nm=='LEFT'?s.slice(0,q):s.slice(Math.max(0,s.length-q))}
if(nm=='LEN')return t2(uv(ar[0])).length;
if(nm=='DATE'){const[y,m,d]=ar.map(a=>iv(a));if(y<1900||y>9999)th(W);
const sr=Date.UTC(y,m-1,d)/864e5+25569;return sr<61||sr>2958465?th(W):sr}
const s=Math.floor(n2(uv(ar[0])));if(s<61||s>2958465)th(W);const d=new Date((s-25569)*864e5),
p=[d.getUTCFullYear(),d.getUTCMonth()+1,d.getUTCDate()];
return p[nm=='YEAR'?0:nm=='MONTH'?1:2]}
const fmt=v=>v===B?'0':X(v)?v.e:tn(v)?String(v):typeof v=='string'?JSON.stringify(v):v?'TRUE':'FALSE';
return ord.map(([r,k])=>r+'\t'+fmt(cell(k))+'\n').join('')}
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
for(const d of rd(I).sort()){mk(O+'/'+d,{recursive:true});
wf(O+'/'+d+'/values.txt',solve(rf(I+'/'+d+'/workbook.txt','utf8')))}
