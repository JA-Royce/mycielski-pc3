import Std

/-! A finite test of keeping full one-colour configurations and compatible distributions
for each pair of colours. Vertices 0,...,4 form a cycle, 5,...,9 are their Mycielski
copies, and 10 is the final vertex. Outcomes are equiprobable and mask i denotes a
set of vertices. Source file is standalone on Lean 4.19.0. -/
namespace ColorPair207

abbrev Color := Fin 3
abbrev Outcome := Nat × Nat

def edges : List (Nat × Nat) := (List.range 5).flatMap fun i =>
  [(i, (i+1)%5), (5+i, (i+1)%5), (5+i, (i+4)%5), (10, 5+i)]

def adjacent (u v : Nat) : Bool := edges.contains (u,v) || edges.contains (v,u)
def Proper (f : Nat → Color) : Prop := ∀ u v, adjacent u v = true → f u ≠ f v

def compatible (u : Nat) (c : Color) (assigned : List (Nat × Color)) : Bool :=
  assigned.all fun q => !(adjacent u q.1 && decide (c = q.2))

def search : List Nat → List (Nat × Color) → Bool
  | [], _ => true
  | u :: rest, assigned => ([0, 1, 2] : List Color).any fun c =>
      compatible u c assigned && search rest ((u,c) :: assigned)

theorem search_of_proper (f : Nat → Color) (hf : Proper f) (rest : List Nat)
    (assigned : List (Nat × Color)) (ha : ∀ q ∈ assigned, f q.1 = q.2) :
    search rest assigned = true := by
  induction rest generalizing assigned with
  | nil => rfl
  | cons u us ih =>
    apply List.any_eq_true.mpr
    refine ⟨f u, ?_, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
    · have allColors : ∀ c : Color, c ∈ ([0, 1, 2] : List Color) := by decide
      exact allColors (f u)
    · apply List.all_eq_true.mpr
      intro q hq
      cases hadj : adjacent u q.1 with
      | false => simp
      | true =>
        have hne : f u ≠ q.2 := (ha q hq) ▸ hf u q.1 hadj
        simp [hne]
    · apply ih
      intro q hq
      rcases List.mem_cons.mp hq with h | h
      · subst q; rfl
      · exact ha q h

def order : List Nat := [10,5,1,3,8,9,2,4,0,6,7]
set_option maxHeartbeats 5000000 in
theorem no_three_coloring : ¬ ∃ f : Nat → Color, Proper f := by
  have h : search order [] = false := by decide +kernel
  rintro ⟨f, hf⟩
  have yes := search_of_proper f hf order [] (by simp)
  simp [h] at yes

/-- Both endpoints of every edge lie in the intended 11-vertex graph. -/
theorem edge_bounds : ∀ e ∈ edges, e.1 < 11 ∧ e.2 < 11 := by
  intro e he
  have hb : edges.all (fun q => decide (q.1 < 11 ∧ q.2 < 11)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hb e he)

def ProperFinite (c : Fin 11 → Color) : Prop :=
  ∀ u v : Fin 11, adjacent u.val v.val = true → c u ≠ c v

theorem finite_no_three_coloring : ¬ ∃ c : Fin 11 → Color, ProperFinite c := by
  rintro ⟨c, hc⟩
  let extend (u : Nat) := if h : u < 11 then c ⟨u,h⟩ else 0
  apply no_three_coloring
  refine ⟨extend, ?_⟩
  intro u v h
  have bounds : u < 11 ∧ v < 11 := by
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact edge_bounds _ (List.contains_iff_mem.mp h)
    · exact (edge_bounds _ (List.contains_iff_mem.mp h)).symm
  simpa [extend, bounds.1, bounds.2] using hc ⟨u,bounds.1⟩ ⟨v,bounds.2⟩ h

def rotateVertex (r v : Nat) : Nat :=
  if v < 5 then (v+r)%5 else if v < 10 then 5+(v-5+r)%5 else 10

def mask (vs : List Nat) : Nat := vs.foldl (fun a v => a ||| 2^v) 0

def seeds : List (List Nat × List Nat) :=
  [([0,2,5],[1,3,10]), ([5,6,7,8,9],[0,2,10]), ([0,2,5,7],[1,3,6,8])]

def rotated : List Outcome := seeds.flatMap fun s => (List.range 5).map fun r =>
  (mask (s.1.map (rotateVertex r)), mask (s.2.map (rotateVertex r)))

def swap (p : Outcome) : Outcome := (p.2,p.1)
def outcomes : List Outcome := rotated ++ rotated.map swap

def independent (s : Nat) : Bool := edges.all fun e => !(s.testBit e.1 && s.testBit e.2)
def goodPair (p : Outcome) : Bool :=
  independent p.1 && independent p.2 && decide ((p.1 &&& p.2) = 0) &&
    decide (p.1 < 2^11) && decide (p.2 < 2^11)

theorem all_pairs_valid : ∀ p ∈ outcomes, goodPair p = true :=
  List.all_eq_true.mp (by decide +kernel : outcomes.all goodPair = true)

theorem same_configuration_marginals :
    (outcomes.map Prod.fst).Perm (outcomes.map Prod.snd) := by
  simpa [outcomes, List.map_append, List.map_map, swap, Function.comp_def] using
    (List.perm_append_comm (l₁ := rotated.map Prod.fst) (l₂ := rotated.map Prod.snd))

def frequency (v : Nat) (side : Outcome → Nat) : Nat :=
  (outcomes.filter (fun p => (side p).testBit v)).length

theorem coverage : outcomes.length = 30 ∧
    ∀ v : Fin 11, frequency v.val Prod.fst = 10 ∧ frequency v.val Prod.snd = 10 := by
  decide +kernel

/-- The four bit-pattern counts match the two-colour projection of a uniform
one-of-three choice at every vertex. -/
def patternCount (v : Fin 11) (first second : Bool) : Nat :=
  (outcomes.filter fun p => (p.1.testBit v.val == first) && (p.2.testBit v.val == second)).length

theorem vertex_pair_profiles (v : Fin 11) :
    (patternCount v false false, patternCount v false true,
     patternCount v true false, patternCount v true true) = (10,10,10,0) := by
  revert v
  decide +kernel

/-- This particular symmetric pair table has no triangle in its support. -/
theorem no_joint_support {a b c : Nat} (hab : (a,b) ∈ outcomes)
    (hac : (a,c) ∈ outcomes) : (b,c) ∉ outcomes := by
  have table : outcomes.all (fun p => outcomes.all (fun q =>
        decide (p.1 ≠ q.1 ∨ (p.2,q.2) ∉ outcomes))) = true := by decide +kernel
  have row := List.all_eq_true.mp table (a,b) hab
  have h := of_decide_eq_true (List.all_eq_true.mp row (a,c) hac)
  exact h.resolve_left (by simp)

theorem pairwise_counterexample :
    (¬ ∃ f : Fin 11 → Color, ProperFinite f) ∧
    (∀ p ∈ outcomes, goodPair p = true) ∧
    (outcomes.map Prod.fst).Perm (outcomes.map Prod.snd) ∧
    outcomes.length = 30 ∧
    ∀ v : Fin 11, frequency v.val Prod.fst = 10 ∧ frequency v.val Prod.snd = 10 :=
  ⟨finite_no_three_coloring, all_pairs_valid, same_configuration_marginals, coverage⟩
end ColorPair207
