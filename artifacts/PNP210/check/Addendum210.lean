import Lean.Data.Json
import Std
/-! Direct replay of the 4,287 original rows from the section 209 supplement. -/
open Lean
namespace Addendum
abbrev Row := Std.HashMap (List Nat) Nat
def insist (ok : Bool) (e : String) : IO Unit := do
  unless ok do throw (IO.userError e)
def adj (i j : Nat) : Bool :=
  if i==55 || j==55 then min i j /11 ==4
  else
    let t := (i%11+11-j%11)%11
    (t==1 || t==10) && ((i<11 && j<11) || i/11+1==j/11 || j/11+1==i/11)
def chord (i j : Nat) : Row :=
  Std.HashMap.ofList [([i,i],1),([j,j],1),([min i j,max i j],1),([],2)]
def sum (p q : Row) : Row := Id.run do
  let mut a := p
  for (m,c) in q do
    let t := (a.getD m 0+c)%3
    if t==0 then a := a.erase m else a := a.insert m t
  return a
def mul (p : Row) (i : Nat) : Row := Id.run do
  let mut a : Row := ∅
  for (m,c) in p do a := a.insert ((i::m).mergeSort) c
  return a
def index (n : Nat) : IO Unit := insist (n<56) "bad variable"
def prior (a : Array Row) (i : Nat) : IO Row := do
  insist (i<a.size) "bad reference"
  return a[i]!
def row (q : Array Row) (j : Json) : IO Row := do
  let line ← IO.ofExcept j.getArr?
  insist (line.size>0) "empty line"
  let name ← IO.ofExcept line[0]!.getStr?
  let args ← (line.toList.drop 1).mapM fun e => IO.ofExcept e.getNat?
  match name,args with
  | "field",[i] => index i; return Std.HashMap.ofList [([i,i,i],1),([i],2)]
  | "edge",[i,t] => index i;index t;insist (adj i t) "invalid edge";return chord i t
  | "neg",[a] => return (← prior q a).map (fun _ c => 3-c)
  | "add",[a,b] => return sum (← prior q a) (← prior q b)
  | "x",[a,i] => index i; return mul (← prior q a) i
  | _,_ => throw (IO.userError "unknown rule")
def check (p : String) : IO Unit := do
  let obj ← IO.ofExcept (Json.parse (← IO.FS.readFile p))
  let a ← IO.ofExcept obj.getArr?
  insist (a.size==3) "bad header"
  let k ← IO.ofExcept a[0]!.getNat?
  let goal ← IO.ofExcept a[2]!.getNat?
  let log ← IO.ofExcept a[1]!.getArr?
  insist (k==11 && goal+1==log.size && log.size==4287) "wrong task"
  let mut lines := #[]
  let mut num := 0
  for x in log do
    let r ← row lines x
    let mut d := 0
    for (word,_) in r do d := max d word.length
    insist (d<=7) "degree overflow"
    if d==7 then num := num+1
    lines := lines.push r
  let last := lines[goal]!
  insist (num==682 && last.size==1 && last.getD [] 0 == 1) "bad conclusion"
  IO.println s!"PASS. Lean uncentred GM(11,5) trace. Rows {lines.size}, degree-7 rows {num}, final 1."
end Addendum
def main (args : List String) : IO Unit := do
  match args with
  | [a] => Addendum.check a
  | _ => throw (IO.userError "Expected gm115.json")

