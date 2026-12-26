use std::{fs,env,process,mem};
type Lit=i32;
fn fail(s:&str)->!{eprintln!("{}",s);process::exit(1)}
fn idx(l:Lit)->usize{2*l.unsigned_abs() as usize+usize::from(l<0)}
struct R{
 n:usize,cs:Vec<Vec<Lit>>,watch:Vec<Vec<usize>>,units:Vec<Lit>,val:Vec<i8>,trail:Vec<Lit>,empty:bool,prop:u64
}
impl R{
 fn new(n:usize)->Self{Self{n,cs:Vec::new(),watch:vec![Vec::new();2*n+2],units:Vec::new(),val:vec![0;n+1],trail:Vec::new(),empty:false,prop:0}}
 fn valid(&self,l:Lit){if l==0||l.unsigned_abs()as usize>self.n{fail("out of range literal")}}
 fn get(&self,l:Lit)->i8{if l>0{self.val[l as usize]}else{-self.val[l.unsigned_abs()as usize]}}
 fn put(&mut self,l:Lit)->bool{
  let j=l.unsigned_abs() as usize;let s=if l>0{1}else{-1};
  if self.val[j]!=0{return self.val[j]==s}
  self.val[j]=s;self.trail.push(l);true
 }
 fn reset(&mut self){for l in self.trail.drain(..){self.val[l.unsigned_abs()as usize]=0}}
 fn add(&mut self,mut c:Vec<Lit>){
  for &l in &c{self.valid(l)}
  c.sort_unstable();c.dedup();
  if c.is_empty(){self.empty=true;return}
  if c.len()==1{self.units.push(c[0]);return}
  // Watch first and last, unlike primary. Put last in position 1.
  let last=c.len()-1;c.swap(1,last);
  let id=self.cs.len();self.watch[idx(c[0])].push(id);self.watch[idx(c[1])].push(id);self.cs.push(c);
 }
 fn rup(&mut self,c:&[Lit])->bool{
  self.reset();for &l in c{self.valid(l)}
  if self.empty{return true}
  // assumptions first, opposite order from primary
  for &l in c{if !self.put(-l){return true}}
  for j in 0..self.units.len(){let l=self.units[j];if !self.put(l){return true}}
  let mut scan=0;
  while scan<self.trail.len(){
   let gone=-self.trail[scan];scan+=1;self.prop+=1;
   let wx=idx(gone);let todo=mem::take(&mut self.watch[wx]);let mut keep=Vec::new();
   for (k,&id) in todo.iter().enumerate(){
    let c0=self.cs[id][0];let c1=self.cs[id][1];
    let pos=if c0==gone{0}else if c1==gone{1}else{fail("invalid watch membership")};
    let other=self.cs[id][1-pos];
    if self.get(other)==1{keep.push(id);continue}
    // Search from end, different scan order.
    let replacement=(2..self.cs[id].len()).rev().find(|&j|self.get(self.cs[id][j])>=0);
    if let Some(j)=replacement{
     self.cs[id].swap(pos,j);
     let q=idx(self.cs[id][pos]);if q==wx{fail("replacement same watch")}
     self.watch[q].push(id);
    }else{
     keep.push(id);
     if !self.put(other){
      keep.extend_from_slice(&todo[k+1..]);self.watch[wx]=keep;return true
     }
    }
   }
   self.watch[wx]=keep;
  }
  false
 }
}
fn parse(line:&str)->Vec<Lit>{
 let mut z=Vec::new();let mut done=false;
 for t in line.split_whitespace(){
  if done{fail("trailing token")}
  let l=t.parse::<Lit>().unwrap_or_else(|_|fail("integer parse"));
  if l==0{done=true}else{z.push(l)}
 }
 if !done{fail("missing zero")};z
}
fn main(){
 let a:Vec<String>=env::args().collect();if a.len()!=3{fail("args")}
 let cnf=fs::read_to_string(&a[1]).unwrap();let mut rows=cnf.lines().filter(|l|!l.trim().is_empty());
 let h:Vec<&str>=rows.next().unwrap().split_whitespace().collect();if h.len()!=4||h[0]!="p"||h[1]!="cnf"{fail("header")}
 let n=h[2].parse::<usize>().unwrap();let m=h[3].parse::<usize>().unwrap();let mut r=R::new(n);let mut count=0;
 for row in rows{r.add(parse(row));count+=1}if count!=m{fail("bad count")}
 let p=fs::read_to_string(&a[2]).unwrap();let(mut adds,mut dels)=(0u64,0u64);let mut finish=false;
 for row in p.lines().filter(|l|!l.trim().is_empty()){
  if finish{fail("proof continues after empty")}
  let row=row.trim();if let Some(rest)=row.strip_prefix("d "){for l in parse(rest){r.valid(l)}dels+=1;continue}
  let c=parse(row);if !r.rup(&c){fail(&format!("RUP failed {}",adds+1))};r.reset();finish=c.is_empty();r.add(c);adds+=1;
 }
 if !finish||!r.empty{fail("missing proof empty")}
 println!("PASS RUP additions={} ignored_deletions={} propagations={} variables={} initial_clauses={}",adds,dels,r.prop,n,m)
}