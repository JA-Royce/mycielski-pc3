import Raw209
namespace Balance209
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 16384
open Boxes209
def vlist : List Nat := [0, 0, 0, 6, 6, 6, 7, 7, 8, 9, 12, 12, 13, 14, 18, 18, 19, 19, 20, 21, 23, 23, 24, 25, 27, 27, 28, 28, 30, 30, 30, 32, 32, 32]
def elist : List (Nat × Nat) := [(7, 20), (7, 21), (8, 23), (8, 24), (8, 24), (8, 25), (8, 25), (9, 27), (9, 28), (12, 20), (12, 21), (13, 23), (13, 24), (13, 24), (13, 25), (13, 25), (14, 27), (14, 28), (18, 24), (18, 25)]
abbrev Tag := Fin 4
def miss (p q : Tag) : Nat := if p = 0 ∨ p = q ∨ q = 3 then 1 else 0

def forced (a b c d e f g : Tag) (i : Nat) : Nat :=
  match i with
  | 0 => miss 3 a
  | 6 => miss a b
  | 7 => miss a c
  | 8 => miss a d
  | 9 => miss a e
  | 12 => miss b c
  | 13 => miss b d
  | 14 => miss b e
  | 18 => miss c d
  | 19 => miss c e
  | 20 => miss c f
  | 21 => miss c g
  | 23 => miss d e
  | 24 => miss d f
  | 25 => miss d g
  | 27 => miss e f
  | 28 => miss e g
  | 30 => miss f g
  | 32 => miss g 0
  | _ => 0

def score (p : Nat → Nat) :=
  (vlist.map p).sum + (elist.map (fun t => p t.1 * p t.2)).sum

def compact (a b c d e f g : Tag) :=
  (miss 3 a) + (miss 3 a) + (miss 3 a) + (miss a b) + (miss a b) + (miss a b) + (miss a c) + (miss a c) + (miss a d) + (miss a e) + (miss b c) + (miss b c) + (miss b d) + (miss b e) + (miss c d) + (miss c d) + (miss c e) + (miss c e) + (miss c f) + (miss c g) + (miss d e) + (miss d e) + (miss d f) + (miss d g) + (miss e f) + (miss e f) + (miss e g) + (miss e g) + (miss f g) + (miss f g) + (miss f g) + (miss g 0) + (miss g 0) + (miss g 0) + (miss a c)*(miss c f) + (miss a c)*(miss c g) + (miss a d)*(miss d e) + (miss a d)*(miss d f) + (miss a d)*(miss d f) + (miss a d)*(miss d g) + (miss a d)*(miss d g) + (miss a e)*(miss e f) + (miss a e)*(miss e g) + (miss b c)*(miss c f) + (miss b c)*(miss c g) + (miss b d)*(miss d e) + (miss b d)*(miss d f) + (miss b d)*(miss d f) + (miss b d)*(miss d g) + (miss b d)*(miss d g) + (miss b e)*(miss e f) + (miss b e)*(miss e g) + (miss c d)*(miss d f) + (miss c d)*(miss d g)
theorem evalScore (a b c d e f g : Tag) :
    score (forced a b c d e f g) = compact a b c d e f g := by
  simp only [score,vlist,elist,forced,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,compact]
  omega
set_option Elab.async false
private theorem slice00 : ∀ c d e f g : Tag, 12 ≤ compact 0 0 c d e f g := by decide +kernel
private theorem slice01 : ∀ c d e f g : Tag, 12 ≤ compact 0 1 c d e f g := by decide +kernel
private theorem slice02 : ∀ c d e f g : Tag, 12 ≤ compact 0 2 c d e f g := by decide +kernel
private theorem slice03 : ∀ c d e f g : Tag, 12 ≤ compact 0 3 c d e f g := by decide +kernel
private theorem slice10 : ∀ c d e f g : Tag, 12 ≤ compact 1 0 c d e f g := by decide +kernel
private theorem slice11 : ∀ c d e f g : Tag, 12 ≤ compact 1 1 c d e f g := by decide +kernel
private theorem slice12 : ∀ c d e f g : Tag, 12 ≤ compact 1 2 c d e f g := by decide +kernel
private theorem slice13 : ∀ c d e f g : Tag, 12 ≤ compact 1 3 c d e f g := by decide +kernel
private theorem slice20 : ∀ c d e f g : Tag, 12 ≤ compact 2 0 c d e f g := by decide +kernel
private theorem slice21 : ∀ c d e f g : Tag, 12 ≤ compact 2 1 c d e f g := by decide +kernel
private theorem slice22 : ∀ c d e f g : Tag, 12 ≤ compact 2 2 c d e f g := by decide +kernel
private theorem slice23 : ∀ c d e f g : Tag, 12 ≤ compact 2 3 c d e f g := by decide +kernel
private theorem slice30 : ∀ c d e f g : Tag, 12 ≤ compact 3 0 c d e f g := by decide +kernel
private theorem slice31 : ∀ c d e f g : Tag, 12 ≤ compact 3 1 c d e f g := by decide +kernel
private theorem slice32 : ∀ c d e f g : Tag, 12 ≤ compact 3 2 c d e f g := by decide +kernel
private theorem slice33 : ∀ c d e f g : Tag, 12 ≤ compact 3 3 c d e f g := by decide +kernel
theorem localBound : ∀ a b c d e f g : Tag, 12 ≤ score (forced a b c d e f g) := by
  intro a b c d e f g
  rw [evalScore]
  have pick : ∀ x : Fin 4, x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by decide
  rcases pick a with rfl|rfl|rfl|rfl <;> rcases pick b with rfl|rfl|rfl|rfl
  · exact slice00 ..
  · exact slice01 ..
  · exact slice02 ..
  · exact slice03 ..
  · exact slice10 ..
  · exact slice11 ..
  · exact slice12 ..
  · exact slice13 ..
  · exact slice20 ..
  · exact slice21 ..
  · exact slice22 ..
  · exact slice23 ..
  · exact slice30 ..
  · exact slice31 ..
  · exact slice32 ..
  · exact slice33 ..
end Balance209
