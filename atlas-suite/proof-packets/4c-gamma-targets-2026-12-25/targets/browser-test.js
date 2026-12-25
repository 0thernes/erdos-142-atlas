const fs=require('node:fs'),os=require('node:os'),path=require('node:path'),{spawn}=require('node:child_process'),{pathToFileURL}=require('node:url');
const profile=fs.mkdtempSync(path.join(os.tmpdir(),'4c-engine-edge-'));
const executable=process.env.BROWSER_EXECUTABLE;if(!executable)throw Error('Set BROWSER_EXECUTABLE to a Chromium-compatible browser executable');
const proc=spawn(executable,['--headless=new','--disable-gpu','--disable-background-networking','--no-first-run','--disable-extensions','--remote-debugging-port=0','--user-data-dir='+profile,'about:blank'],{windowsHide:true,stdio:'ignore'});
const delay=ms=>new Promise(r=>setTimeout(r,ms));let ws,checks=[],errors=[],pending=new Map(),counter=0;
function ck(name,pass){checks.push({name,pass:!!pass});if(!pass)throw Error(name)}
async function wait(fn,ms=15000){const end=Date.now()+ms;while(Date.now()<end){try{let r=await fn();if(r)return r}catch{}await delay(100)}throw Error('Timed out')}
async function send(method,params={}){const id=++counter;return new Promise((resolve,reject)=>{pending.set(id,{resolve,reject});ws.send(JSON.stringify({id,method,params}))})}
async function ev(expression){const r=await send('Runtime.evaluate',{expression,awaitPromise:true,returnByValue:true});if(r.exceptionDetails)throw Error(r.exceptionDetails.exception?.description||r.exceptionDetails.text);return r.result.value}
async function main(){
 const port=await wait(()=>{const p=path.join(profile,'DevToolsActivePort');return fs.existsSync(p)?fs.readFileSync(p,'utf8').split(/\r?\n/)[0]:null});
 const page=await wait(async()=>{const a=await(await fetch('http://127.0.0.1:'+port+'/json/list')).json();return a.find(p=>p.type==='page')});
 ws=new WebSocket(page.webSocketDebuggerUrl);await new Promise((r,j)=>{ws.onopen=r;ws.onerror=j});
 ws.onmessage=e=>{const m=JSON.parse(e.data);if(m.method==='Runtime.exceptionThrown')errors.push(m.params.exceptionDetails.text);if(m.id&&pending.has(m.id)){const p=pending.get(m.id);pending.delete(m.id);m.error?p.reject(Error(m.error.message)):p.resolve(m.result)}};
 await send('Runtime.enable');await send('Page.enable');
 for(const width of [1440,768,390,320]){
  await send('Emulation.setDeviceMetricsOverride',{width,height:900,deviceScaleFactor:1,mobile:false});
  await send('Page.navigate',{url:pathToFileURL(path.resolve('4c-Exact-Target-Engine.html')).href});await wait(()=>ev('document.readyState==="complete"&&document.querySelectorAll("#rows tr").length===38'));
  ck(width+' responsive',await ev('document.documentElement.scrollWidth<=innerWidth+1'));
  ck(width+' 38 exact targets',await ev('document.querySelectorAll("#rows tr").length===38'));
  ck(width+' zero and strict near-2',await ev('document.getElementById("rows").textContent.includes("19999999999999/10000000000000")&&document.getElementById("rows").textContent.includes("OPEN LIMIT")'));
  for(const [f,n] of [['tenths',21],['eighths',17],['quarters',9],['thirds',7],['all',38]]){
   await ev('document.querySelector("[data-filter='+f+']").click()');
   ck(width+' '+f,await ev('document.querySelectorAll("#rows tr").length==='+n));
  }
  await ev('document.getElementById("a").value="1.25";document.getElementById("b").value="2";recalc()');
  ck(width+' hypothetical sub2',await ev('Number(document.getElementById("cval").textContent)<2&&document.getElementById("modelstatus").textContent.includes("still needs")'));
  await ev('document.getElementById("a").value="2";recalc()');
  ck(width+' rejects model',await ev('Number(document.getElementById("cval").textContent)>2&&document.getElementById("modelstatus").textContent.includes("Does not meet")'));
 }
 ck('no JS exception',errors.length===0);
 fs.writeFileSync('browser-results.json',JSON.stringify({passed:checks.length,checks},null,2));
 console.log(JSON.stringify({passed:checks.length}));
}
main().catch(e=>{console.error(e);process.exitCode=1}).finally(()=>{try{ws?.close()}catch{}proc.kill()});
