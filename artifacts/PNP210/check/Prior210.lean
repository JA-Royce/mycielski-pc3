import Std
namespace Prior
abbrev Row := Array Nat
def requireOk (t : Bool) (msg : String) : IO Unit := do
  unless t do throw (IO.userError msg)
@[inline] def u32 (b : ByteArray) (j : Nat) :=
  b[j]!.toNat + 256*b[j+1]!.toNat + 65536*b[j+2]!.toNat + 16777216*b[j+3]!.toNat
def bin (n r : Nat) : Nat := Id.run do
  let mut b := 1
  for j in [:r] do b := b * (n-j) / (j+1)
  return b
def tab : Row := (Array.range 7).flatMap fun i => (Array.range 64).map fun x => bin (x+i-1) (i+1)
def off : Row := (Array.range 7).map fun i => if i == 0 then 0 else bin (37+i-1) (i-1)
@[inline] def rank (m : Nat) : Nat := Id.run do
  let mut w := m
  let mut a := 0
  let mut i := 0
  for _ in [:6] do
    if w==0 then break
    a := a + tab[64*i + w%64]!
    i := i+1
    w := w/64
  return off[i]! + a

structure Acc where
  buf : ByteArray
  count : Nat
  pos : Nat
  num : Nat

def initAcc : Acc := Id.run do
  let mut b := ByteArray.emptyWithCapacity 850668
  for _ in [:850668] do b := b.push 0
  return ⟨b,0,0,0⟩

/-- Store coefficients densely but update only touched entries. -/
@[inline] def addRow (s : Acc) (r : Row) (neg : Nat) : Acc := Id.run do
  let mut m := s.buf
  let mut count := s.count
  for x in r do
    let i := x/2
    let a := m[i]!
    let b := a + (if x%2 == neg then 1 else 2)
    let c := if b>=3 then b-3 else b
    if a==0 then count := count+1
    if c==0 then count := count-1
    m := m.set! i c
  return ⟨m,count,s.pos,s.num+r.size⟩

def satisfy (s : Acc) (vals : Array Row) (b : ByteArray)  : IO Acc := do
  let mut st := s
  repeat
    let i := st.pos
    unless i+4<=b.size do throw (IO.userError "truncated hints")
    let a := u32 b i
    st := { st with pos := i+4 }
    if a==0 then break
    let j := a/2
    unless j>0 && j<vals.size && !vals[j]!.isEmpty do throw (IO.userError "nondecreasing step")
    st := addRow st vals[j]! (a%2)
  if st.count != 0 then throw (IO.userError s!"nonzero residue at {st.pos}")
  return st


def encode (x : Nat) : Nat := Id.run do
  let mut d := 0
  for i in [1:5] do
    if x>=off[i]! then d := i
  let mut z := x - off[d]!
  let mut w := 0
  for j in [:d] do
    let a := d-1-j
    let mut i := 1
    for v in [2:38] do
      if tab[64*a+v]! > z then break
      i := v
    z := z-tab[64*a+i]!
    w := 64*w+i
  return w

def pushVar (m i : Nat) : Nat := Id.run do
  let mut w := m
  let mut v := 0
  let mut f := 1
  for _ in [:4] do
    if w==0 || w%64>=i then break
    v := v + f*(w%64)
    w := w/64
    f := f*64
  return v+f*(i+64*w)

def inputs : Array Row := Id.run do
  let mut r := #[]
  for x in [1:38] do r := r.push #[2*rank (x*4161),2*x+1]
  let edge := fun a b : Nat =>
    let x := 37-a
    let y := 37-b
    #[2*rank (x*65),2*rank (pushVar x y),2*rank (y*65),1]
  for j in [:9] do
    r := r.push (edge j ((j+1)%9))
    for h in [1:4] do
      r := r.push (edge (9*h+j) (9*(h-1)+(j+1)%9))
      r := r.push (edge (9*h+j) (9*(h-1)+(j+8)%9))
    r := r.push (edge 36 (27+j))
  return r

def verify (path hint : String) : IO Unit := do
  let raw ← IO.FS.readBinFile path
  let h ← IO.FS.readBinFile hint
  let mut rows : Array Row := Array.replicate 850668 #[]
  let mut j := 0
  let mut last := 0
  while j < raw.size do
    requireOk (j+4<=raw.size) "file end"
    let size := u32 raw j
    j := j+4
    requireOk (size>0 && j+size*4<=raw.size) "row size"
    let mut r := Array.mkEmpty size
    let mut prev := 850668
    for _ in [:size] do
      let v := u32 raw j
      requireOk (v/2<prev) "term order"
      r := r.push v
      prev := v/2
      j := j+4
    let lead := r[0]!
    requireOk (lead%2==0 && lead/2>last) "row order"
    last := lead/2
    rows := rows.set! last r
  let mut s := initAcc
  for r in inputs do s ← satisfy (addRow s r 0) rows h
  let mut count := 0
  let mut words := Array.mkEmpty 101270
  for p in [:101270] do
    let m := encode p
    requireOk (rank m == p) "variable ranking"
    words := words.push m
  for p in [1:101270] do
    if rows[p]!.isEmpty then continue
    for i in [1:38] do
      let mut r := Array.mkEmpty rows[p]!.size
      for t in rows[p]! do
        r := r.push (2*rank (pushVar words[t/2]! i)+t%2)
      s ← satisfy (addRow s r 0) rows h
      count := count+1
  requireOk (s.pos==h.size && count==1783289 && inputs.size==109) "final counts"
  IO.println s!"PASS. Lean GM(9,4): {inputs.size} inputs, {count} products, no constant pivot. No degree-five refutation."
end Prior
def main (args : List String) : IO Unit := do
  match args with
  | [a,b] => Prior.verify a b
  | _ => throw (IO.userError "Expected matrix and reduction hints")
