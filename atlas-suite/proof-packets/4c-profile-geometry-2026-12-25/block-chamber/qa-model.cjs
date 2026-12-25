"use strict";
const fs=require("fs"), vm=require("vm"), assert=require("assert"),path=require("path");
const html=fs.readFileSync(path.join(__dirname,"4c-Carry-Block-Chamber.html"),"utf8");
const script=html.match(/<script>([\s\S]*?)<\/script>/)[1];
const ctx=vm.createContext({console});
vm.runInContext(script.slice(0,script.indexOf('id("mode").addEventListener')),ctx);
const js=code=>vm.runInContext(code,ctx);
const checks={
 "exact base radix":"R===11390625n",
 "two signed defects":"block('A').delta===-12n && block('B').delta===12n",
 "A exact scores":"block('A').scores.join(',')==='367,367,355'",
 "B exact scores":"block('B').scores.join(',')==='367,355,355'",
 "A/B carry closure":"[block('A'),block('B')].every(b=>carries(b).end===0n)",
 "literal proper AP and score histogram":"assemble(sequence()).proper && assemble(sequence()).sameHist && assemble(sequence()).sameScore",
 "literal assembled integers":"assemble(sequence()).words.join(',')==='7879656924861261223508583296,3943649897769893683442797376,7642870678526143377011456'",
 "endpoint reversal negates common step":"(()=>{const a=assemble(sequence());flip=true;const b=assemble(sequence());flip=false;return b.gap===-a.gap&&b.words[0]===a.words[2]&&b.sameHist})()",
 "rotation preserves witness":"(()=>{rotation=1;const a=assemble(sequence());rotation=0;return a.proper&&a.sameHist})()",
 "pair is not equal scores":"(()=>{mode='pair';const a=assemble(sequence());mode='balanced';return a.proper&&a.delta===0n&&!a.sameHist&&!a.sameScore&&a.totals.join(',')==='734,722,710'})()",
 "no numeric precision loss":"typeof assemble(sequence()).words[0]==='bigint' && assemble(sequence()).words[0]>2n**53n",
 "negative control digits":"(()=>{const x=block('A');x.numbers[0]++;try{carries(x);return false}catch(e){return true}})()"
};
for(const [name,code] of Object.entries(checks)){assert(js(code),name);console.log("PASS",name);}
console.log("All",Object.keys(checks).length,"BigInt model checks passed.");
