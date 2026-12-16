import Std
/-! Strict six-degree replay of the short-cycle proof. No calls into the search code. -/
namespace Short
abbrev Row := Std.HashMap Nat Nat

def guardIO (v : Bool) (msg : String) : IO Unit := do
  unless v do throw (IO.userError msg)

def digitOk (m : Nat) : Bool := Id.run do
  let mut z := m
  let mut a := 1
  for _ in [:6] do
    if z == 0 then break
    let j := z%64
    if j<a || j>45 then return false
    a := j
    z := z/64
  return z==0

def product (m q : Nat) : Nat := Id.run do
  let mut a := m
  let mut b := q
  let mut code := 0
  let mut base := 1
  for _ in [:6] do
    if a==0 && b==0 then break
    if b==0 || (a>0 && a%64<=b%64) then
      code := code+base*(a%64)
      a := a/64
    else
      code := code+base*(b%64)
      b := b/64
    base := 64*base
  if a>0 || b>0 then return 68719476736
  return code

def change (r : Row) (m v : Nat) : Row :=
  let z := (r.getD m 0+v)%3
  if z==0 then r.erase m else r.insert m z

def edge (x y : Nat) : Row :=
  Std.HashMap.ofList [(x*65,1),(product x y,1),(y*65,1),(0,2)]

def axioms : Array Row := Id.run do
  let mut a := #[∅]
  for i in [1:46] do a := a.push (Std.HashMap.ofList [(4161*i,1),(i,2)])
  for i in [1:10] do a := a.push (Std.HashMap.ofList [(65*i,1),(0,2)])
  for i in [1:10] do
    let j := i%9+1
    a := a.push (edge (36+i) (36+j))
    for t in [:4] do
      a := a.push (edge (9*t+i) (9*(t+1)+j))
      a := a.push (edge (9*t+j) (9*(t+1)+i))
  return a

def readInt (s : String) : IO Int := do
  let some v := s.toInt? | throw (IO.userError "expected integer")
  return v

def check (path : String) : IO Unit := do
  let lines ← IO.FS.lines path
  let mut rows : Array Row := #[∅]
  let mut terms := 0
  let mut peak := 3
  for line in lines do
    let a ← ((line.splitOn " ").toArray).mapM readInt
    guardIO (a.size>=3) "truncated"
    let neg := a[0]!
    let ax := a[1]!
    let n := a[2]!
    guardIO (neg.natAbs==1 && ax>=0 && ax.toNat<axioms.size && n>=0 && 3+2*n.toNat==a.size)
      "invalid header"
    let mut r := axioms[ax.toNat]!
    for j in [:n.toNat] do
      let i := a[3+2*j]!
      let q := a[4+2*j]!
      guardIO (i != 0 && i.natAbs<rows.size && q>=0 && digitOk q.toNat) "factor"
      let c := if i>0 then 1 else 2
      for (m,z) in rows[i.natAbs]! do
        let v := product m q.toNat
        guardIO (v<68719476736) "strict degree exceeded"
        if v>=1073741824 then peak := 6
        r := change r v (c*z)
      terms := terms+1
    if neg<0 then r := r.map fun _ z => 3-z
    rows := rows.push r
  let last := rows.back!
  guardIO (last.size==1 && last.getD 0 0 == 1 && rows.size==3608 && peak==6) "wrong conclusion"
  IO.println s!"PASS. Lean GM(9,5). Rows {rows.size-1}, blocks {terms}, strict maximum {peak}, final 1."
end Short
def main (args : List String) : IO Unit := do
  match args with
  | [f] => Short.check f
  | _ => throw (IO.userError "expected a trace")

