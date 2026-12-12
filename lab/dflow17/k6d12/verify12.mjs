// k=6, D=12, integer first-exit tree, two independent 30-bit limbs.
function verify() {
    const A=new Int32Array(13), B=new Int32Array(13);
    for(let d=1;d<=12;d++)for(let i=1;i<=5;i++){
        const p=i*d-1;
        if(p<30)A[d]|=1<<p; else B[d]|=1<<(p-30);
    }
    const X=[],Y=[],S=[], bits=new Uint8Array(300);
    let xmax=0,xword="",visits=0, exits=0, peak=0, depth=0, maxLength=0, drop=1, extremal='', longest='', cycles=[];
    function enter(n,x,y,s){
        ++visits;
        if(237*s+n>20*xmax){xmax=(237*s+n)/20;xword=bits.slice(0,n).join("");}
        if(n>=299)throw Error('unresolved positive prefix');
        if(n>depth)depth=n;
        if(s>peak){peak=s;extremal=bits.slice(0,n).join('');}
        if(n%20===0 && n>=60){
            for(let j=60;j<n;j+=20)if(X[j]===x && Y[j]===y && S[j]>=s){
                if(S[j]===s)throw Error('zero cycle');
                cycles.push({j,n,loss:S[j]-s});
                if((n-j)*drop>maxLength*(S[j]-s)){maxLength=n-j;drop=S[j]-s;longest=bits.slice(j,n).join('');}
                return;
            }
            X[n]=x;Y[n]=y;S[n]=s;
        }
        const v=(x<<1)&0x3fffffff,w=((y<<1)&0x3fffffff)|(x>>>29);
        if(s>=13){
            bits[n]=0;enter(n+1,v,w,s-13);
        } else {
            ++exits;
            if((n+1)*drop>maxLength*(13-s)){
                maxLength=n+1;drop=13-s;longest=bits.slice(0,n).join('')+'0';
            }
        }
        for(let d=1;d<=12;d++)if((x&A[d])===A[d] && (y&B[d])===B[d])return;
        bits[n]=1;enter(n+1,v+1,w,s+7);
    }
    enter(0,0,0,0);
    return {xmax,xword,visits,exits,peak,depth,maxLength,drop,cycles,extremal,longest};
}
const r=verify();
if (r.visits!==133043444 || r.exits!==60970602 || r.peak!==107 ||
    r.depth!==244 || r.maxLength!==237 || r.drop!==1 || r.xmax!==1272 ||
    r.cycles.length!==2) throw Error('unexpected tree summary');
function check(w) {
    for (let d=1;d<=12;d++)for(let i=0;i+5*d<w.length;i++)
        if([0,1,2,3,4,5].every(j=>w[i+j*d]==='1')) throw Error('inadmissible word');
    return w.replaceAll('0','').length;
}
if(r.xword.length!==81 || check(r.xword)!==58 || r.longest.length!==237 ||
    check(r.longest)!==154) throw Error('example mismatch');
console.log(JSON.stringify(r,null,2));
