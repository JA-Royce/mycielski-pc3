import Std
/-! Executable, independent arithmetic replay. The search program supplies
    identities, never assumed Boolean correctness or unverified remainders. -/
namespace Replay
abbrev Row := Array Nat
def requireOk (t : Bool) (msg : String) : IO Unit := do
  unless t do throw (IO.userError msg)
@[inline] def u32 (b : ByteArray) (j : Nat) :=
  b[j]!.toNat + 256*b[j+1]!.toNat + 65536*b[j+2]!.toNat + 16777216*b[j+3]!.toNat
@[inline] def u64 (b : ByteArray) (j : Nat) := u32 b j + 4294967296*u32 b (j+4)
def valid (w n : Nat) : Bool := Id.run do
  if w >= 68719476736 then return false
  let mut z := w
  let mut last := 1
  for _ in [:6] do
    if z == 0 then break
    let a := z % 64
    if a < last || a > n then return false
    last := a
    z := z / 64
  return true

/-- Increasing six-bit digits, lowest variable in the low bits. -/
@[inline] def merge (a b : Nat) (least : Bool := false) : Nat := Id.run do
  let mut x := a
  let mut y := b
  let mut w := 0
  let mut base := 1
  for _ in [:6] do
    if x == 0 || y == 0 then break
    let u := x % 64
    let v := y % 64
    w := w + base * min u v
    if u <= v then x := x / 64
    if v < u || (least && v == u) then y := y / 64
    base := base * 64
  if x  !=  0 && y  !=  0 then return 68719476736
  return w + base*(x+y)

def quotWord (a b : Nat) : Nat := Id.run do
  let mut x := a
  let mut y := b
  let mut w := 0
  let mut base := 1
  for _ in [:6] do
    if x == 0 then break
    let u := x % 64
    if y > 0 && u == y % 64 then y := y/64
    else
      w := w + u*base
      base := base*64
    x := x / 64
  return w

def bin (n r : Nat) : Nat := Id.run do
  let mut b := 1
  for j in [:r] do b := b * (n-j) / (j+1)
  return b
def tab : Row := (Array.range 7).flatMap fun i => (Array.range 64).map fun x => bin (x+i-1) (i+1)
def off : Row := (Array.range 7).map fun i => if i == 0 then 0 else bin (55+i-1) (i-1)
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

def allRows (buf : ByteArray) : IO (Array Row) := do
  let mut j := 0
  let mut rows := #[]
  while j < buf.size do
    requireOk (j+4<=buf.size) "row size"
    let n := u32 buf j
    j := j+4
    requireOk (n>0 && j+8*n<=buf.size) "row end"
    let mut r := #[]
    let mut prev := 68719476736
    for i in [:n] do
      let z := u64 buf j
      let m := z/2
      requireOk (valid m 55 && m<prev && (i != 0 || (m>0 && z%2==0))) "invalid sorted monic row"
      prev := m
      r := r.push z
      j := j+8
    rows := rows.push r
  requireOk (rows.size==8659) "basis size"
  return rows

def scaleRow (r : Row) (q : Nat) : Row := Id.run do
  let mut a := Array.mkEmpty r.size
  for t in r do a := a.push (rank (merge (t/2) q)*2 + t%2)
  return a

/-- Each dictionary record only proposes the index of a checked row and a multiplier. -/
def makeDict (rows : Array Row) (buf : ByteArray) : IO (Row × Array Row) := do
  requireOk (buf.size%12==0) "dictionary size"
  let mut heads := #[0]
  let mut vals := #[#[]]
  for i in [:buf.size/12] do
    let j := u32 buf (12*i)
    let q := u64 buf (12*i+4)
    requireOk (j<rows.size && valid q 55) "bad rule reference"
    let r := rows[j]!
    let m := merge (r[0]!/2) q
    requireOk (m < 68719476736) "degree overflow in dictionary"
    heads := heads.push m
    vals := vals.push (scaleRow r q)
  return (heads,vals)

structure Acc where
  buf : ByteArray
  count : Nat
  pos : Nat
  num : Nat

def initAcc : Acc := Id.run do
  let mut b := ByteArray.emptyWithCapacity 55525372
  for _ in [:55525372] do b := b.push 0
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

def satisfy (s : Acc) (heads : Row) (vals : Array Row) (b : ByteArray) (bound : Nat) : IO Acc := do
  let mut st := s
  repeat
    let i := st.pos
    unless i+4<=b.size do throw (IO.userError "truncated hints")
    let a := u32 b i
    st := { st with pos := i+4 }
    if a==0 then break
    let j := a/2
    unless j>0 && j<heads.size && heads[j]!<bound do throw (IO.userError "nondecreasing step")
    st := addRow st vals[j]! (a%2)
  if st.count != 0 then throw (IO.userError s!"nonzero residue at {st.pos}")
  return st

def vertex (t i : Nat) : Nat := 5*(if i%2==0 then i/2 else 10-i/2)+t+1
def sq (x : Nat) := 65*x
def edge (x y : Nat) : Row := #[2*rank (sq x),2*rank (merge x y),2*rank (sq y),1]
def inputs : Array Row := Id.run do
  let mut out := #[]
  for i in [1:56] do out := out.push #[2*rank (4161*i),2*rank i+1]
  for i in [:11] do
    out := out.push #[2*rank (sq (vertex 4 i)),1]
    out := out.push (edge (vertex 0 i) (vertex 0 ((i+1)%11)))
    for t in [:4] do
      out := out.push (edge (vertex t i) (vertex (t+1) ((i+1)%11)))
      out := out.push (edge (vertex t i) (vertex (t+1) ((i+10)%11)))
  return out

def run11 (data dict instructions : String) : IO Unit := do
  let rows ← allRows (← IO.FS.readBinFile data)
  let (hs,vs) ← makeDict rows (← IO.FS.readBinFile dict)
  let b ← IO.FS.readBinFile instructions
  IO.println s!"Lean replay. Basis {rows.size}, checked multiples {hs.size-1}"
  (← IO.getStdout).flush
  let mut s := initAcc
  for r in inputs do s ← satisfy (addRow s r 0) hs vs b 68719476736
  IO.println s!"Inputs verified {inputs.size}"
  (← IO.getStdout).flush
  let mut count := 0
  let mut total := 0
  for i in [:rows.size] do
    let f := rows[i]!
    let x := f[0]!/2
    for j in [:i] do
      total := total+1
      let g := rows[j]!
      let y := g[0]!/2
      let l := merge x y true
      if l < 68719476736 then
        let q := quotWord l x
        let v := quotWord l y
        requireOk (merge x q == l && merge y v == l) "lcm quotient"
        s := addRow (addRow s (scaleRow f q) 0) (scaleRow g v) 1
        s ← satisfy s hs vs b l
        count := count+1
    if (i+1)%1000==0 then IO.println s!"Basis rows {i+1}, pairs {count}, term additions {s.num}"
    if (i+1)%200 == 0 then (← IO.getStdout).flush
  requireOk (s.pos==b.size && count==112047 && total==37484811) "pair counts or trailing data"
  IO.println s!"PASS. GM(11,5), all {total} pairs examined, {count} lower-degree identities verified."
end Replay

def main (args : List String) : IO Unit := do
  match args with
  | [file,dict,steps] => Replay.run11 file dict steps
  | _ => throw (IO.userError "Expected basis, dictionary and hints")

