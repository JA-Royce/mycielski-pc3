import Std
-- source Projection205
section
namespace Merge205
abbrev Col := Bool × Bool
def black : Col := (false,false)
def diff (p q : Col) : Col := (p.1 ^^ q.1,p.2 ^^ q.2)
end Merge205

namespace Merge205

/-- Four actual ordinary clauses for d = a XOR b. -/
def xorClauses (a b d : Bool) : Bool :=
  (a || b || !d) && (a || !b || d) && (!a || b || d) && (!a || !b || !d)

def edgeClauses (a b d : Col) : Prop :=
  xorClauses a.1 b.1 d.1 = true ∧ xorClauses a.2 b.2 d.2 = true ∧ (d.1 || d.2) = true

private theorem edgeClauses_spec : ∀ a b d : Col,
    edgeClauses a b d ↔ a ≠ b ∧ d = diff a b := by
  rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩
  unfold edgeClauses
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

private theorem nonzero_clause (c : Col) : (c.1 || c.2) = true ↔ c ≠ black := by
  obtain ⟨a,b⟩ := c; cases a <;> cases b <;> decide

/-- Each edge has its own pair of auxiliary difference bits. The original vertex
assignment is fixed on both sides, so this proves equality of the projected model sets. -/
theorem coloring_CNF_projection (left right : E → V) (f : V → Col) :
    (∃ aux : E → Col, (∀ v, ((f v).1 || (f v).2) = true) ∧
      ∀ e, edgeClauses (f (left e)) (f (right e)) (aux e)) ↔
    (∀ v, f v ≠ black) ∧ ∀ e, f (left e) ≠ f (right e) := by
  constructor
  · rintro ⟨aux,pins,edges⟩
    exact ⟨fun v => (nonzero_clause _).1 (pins v),fun e => ((edgeClauses_spec ..).1 (edges e)).1⟩
  · rintro ⟨pins,edges⟩
    exact ⟨fun e => diff (f (left e)) (f (right e)),fun v => (nonzero_clause _).2 (pins v),
      fun e => (edgeClauses_spec ..).2 ⟨edges e,rfl⟩⟩

end Merge205
end

-- source ColorPair207
section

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
end

-- source PairCNF207
section

namespace ColorPair207

abbrev GraphEdge := {e : Nat × Nat // e ∈ edges}

def source (e : GraphEdge) : Fin 11 := ⟨e.val.1, (edge_bounds _ e.property).1⟩
def target (e : GraphEdge) : Fin 11 := ⟨e.val.2, (edge_bounds _ e.property).2⟩

def decodeColor : Merge205.Col → Color
  | (false,true) => 0
  | (true,false) => 1
  | (true,true) => 2
  | (false,false) => 0

private theorem decode_reflects : ∀ p q : Merge205.Col,
    p ≠ Merge205.black → q ≠ Merge205.black → decodeColor p = decodeColor q → p = q := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The project's ordinary vertex / XOR / nonzero clauses are jointly unsatisfiable
on this graph, using the already verified projection theorem of section 205. -/
theorem projected_CNF_unsat : ¬ ∃ f : Fin 11 → Merge205.Col, ∃ aux : GraphEdge → Merge205.Col,
    (∀ v, ((f v).1 || (f v).2) = true) ∧
    ∀ e, Merge205.edgeClauses (f (source e)) (f (target e)) (aux e) := by
  rintro ⟨f,hf⟩
  obtain ⟨pins, different⟩ := (Merge205.coloring_CNF_projection source target f).mp hf
  apply finite_no_three_coloring
  refine ⟨fun v => decodeColor (f v), ?_⟩
  intro u v ha he
  have heq := decode_reflects _ _ (pins u) (pins v) he
  rcases Bool.or_eq_true_iff.mp ha with h | h
  · let e : GraphEdge := ⟨(u.val,v.val), List.contains_iff_mem.mp h⟩
    exact different e heq
  · let e : GraphEdge := ⟨(v.val,u.val), List.contains_iff_mem.mp h⟩
    exact different e heq.symm
end ColorPair207
end

-- source Residual208
section
/-!
A bound for every finite uniform table, including repeated rows. The counting
argument applies to arbitrary predicates. A reduced XOR encoding keeps the
same projected solutions on vertices. This file uses only Lean 4.19.0 Std.
-/
namespace Residual208

variable {A E : Type}

def count (hit : A → E → Bool) (xs : List A) (e : E) : Nat :=
  (xs.filter fun x => hit x e).length

private theorem oneRow (hit : A → E → Bool) (x : A) (xs : List A) (es : List E) :
    (es.map (count hit (x::xs))).sum =
    (es.map (count hit xs)).sum + (es.filter (hit x)).length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have h : count hit (x::xs) e = count hit xs e + if hit x e then 1 else 0 := by
      cases a : hit x e <;> simp [count, a]
    cases a : hit x e <;> simp [h,a,ih] <;> omega

theorem cover (hit : A → E → Bool) (xs : List A) (es : List E)
    (h : ∀ x ∈ xs, ∃ e ∈ es, hit x e = true) :
    xs.length ≤ (es.map (count hit xs)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨e,he,ok⟩ := h x (by simp)
    have mem := List.mem_filter.mpr (show e ∈ es ∧ hit x e = true from ⟨he,ok⟩)
    have t := List.length_pos_of_mem mem
    have s := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [oneRow, List.length_cons]; omega

theorem peak_bound (hit : A → E → Bool) (xs : List A) (es : List E) (cap : Nat)
    (h : ∀ x ∈ xs, ∃ e ∈ es, hit x e = true)
    (bound : ∀ e ∈ es, count hit xs e ≤ cap) :
    xs.length ≤ es.length * cap := by
  apply Nat.le_trans (cover hit xs es h)
  clear h
  induction es with
  | nil => simp
  | cons e es ih =>
    have a := bound e (by simp)
    have b := ih (fun z hz => bound z (List.mem_cons_of_mem _ hz))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]; omega

open Merge205
def guard (x y d : Bool) : Bool := (x || y || !d) && (!x || !y || !d)
def thin (u v t : Col) : Prop :=
  guard u.1 v.1 t.1 = true ∧ guard u.2 v.2 t.2 = true ∧ (t.1 || t.2) = true

private theorem eq5 : ∀ u v : Col, (∃ t, thin u v t) ↔ u ≠ v := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [thin,guard]

private theorem realize : ∀ u v : Col, u ≠ v → thin u v (diff u v) := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [thin,guard,diff]

/-- The directions dropped from each XOR are irrelevant to existence of auxiliary bits. -/
theorem thin_projection {V : Type} (left right : E → V) (f : V → Col) :
    (∃ t : E → Col, (∀ v, ((f v).1 || (f v).2) = true) ∧
      ∀ e, thin (f (left e)) (f (right e)) (t e)) ↔
    (∃ t : E → Col, (∀ v, ((f v).1 || (f v).2) = true) ∧
      ∀ e, edgeClauses (f (left e)) (f (right e)) (t e)) := by
  rw [coloring_CNF_projection]
  constructor
  · rintro ⟨t,pins,edges⟩
    refine ⟨fun v he => ?_,fun e => (eq5 _ _).mp ⟨t e,edges e⟩⟩
    have := pins v
    simp [he,black] at this
  · rintro ⟨pins,edges⟩
    refine ⟨fun e => diff (f (left e)) (f (right e)),fun v => ?_,
      fun e => realize _ _ (edges e)⟩
    have ne := pins v
    generalize f v = p at *
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> simp_all [black]

open ColorPair207

theorem small_core_unsat : ¬ ∃ f : Fin 11 → Col, ∃ t : GraphEdge → Col,
    (∀ v, ((f v).1 || (f v).2) = true) ∧
    ∀ e, thin (f (source e)) (f (target e)) (t e) := by
  rintro ⟨f,h⟩
  exact projected_CNF_unsat ⟨f,(thin_projection source target f).mp h⟩

def defect (p : Outcome) (e : Nat × Nat) : Bool :=
  !(p.1.testBit e.1 || p.2.testBit e.1 || p.1.testBit e.2 || p.2.testBit e.2)

/-- If the residual set has no internal edge, it is a third independent set. -/
theorem every_pair_fails (x : Outcome) (ok : goodPair x = true) :
    ∃ e ∈ edges, defect x e = true := by
  apply Decidable.byContradiction
  intro h
  simp only [not_exists,not_and] at h
  have ind : independent x.1 = true ∧ independent x.2 = true := by
    simp only [goodPair,Bool.and_eq_true] at ok
    exact ok.1.1.1
  let f : Nat → Color := fun i => if x.1.testBit i then 0 else if x.2.testBit i then 1 else 2
  have one {u v : Nat} (e : (u,v) ∈ edges) : f u ≠ f v := by
    have a := List.all_eq_true.mp ind.1 (u,v) e
    have b := List.all_eq_true.mp ind.2 (u,v) e
    have c := h (u,v) e
    simp only [defect] at c
    dsimp [f]
    cases h1 : x.1.testBit u <;> cases h2 : x.2.testBit u <;>
      cases h3 : x.1.testBit v <;> cases h4 : x.2.testBit v <;>
      simp [h1,h2,h3,h4] at a b c ⊢
  apply no_three_coloring
  refine ⟨f,fun u v he => ?_⟩
  rcases Bool.or_eq_true_iff.mp he with e | e
  · exact one (List.contains_iff_mem.mp e)
  · exact Ne.symm (one (List.contains_iff_mem.mp e))

theorem any_table (xs : List Outcome) (cap : Nat) (ok : ∀ p ∈ xs, goodPair p = true)
    (h : ∀ e ∈ edges, count defect xs e ≤ cap) : xs.length ≤ 20 * cap :=
  peak_bound defect xs edges cap (fun p hp => every_pair_fails p (ok p hp)) h
end Residual208
end

-- source Tight208
section
namespace Residual208
open ColorPair207
/-- One orientation of the rows of balanced5.tsv. Repetition encodes mass. -/
def half : List Outcome :=
  [(165,330),(165,330),(165,1034),(165,1034),(165,1034),(165,1034),(165,1034),(165,594),
   (165,594),(165,1042),(165,1042),(165,1042),(165,1042),(165,1042),(165,834),(165,834),
   (297,594),(297,594),(297,1042),(297,1042),(297,1042),(297,1042),(297,1042),(297,578),
   (297,578),(161,330),(161,330),(417,1034),(417,594),(417,594),(165,328),(165,328),
   (165,592),(165,592),(297,660),(297,660),(297,1044),(297,1044),(297,1044),(297,1044),
   (297,1044),(297,644),(297,644),(417,1044),(289,660),(289,660),(297,720),(297,720),
   (330,1029),(330,1029),(330,1029),(330,1029),(330,1029),(594,1029),(594,1029),(594,1029),
   (594,1029),(594,1029),(594,1033),(594,1033),(594,1033),(594,1033),(594,1033),(834,1033),
   (660,1033),(660,1033),(660,1033),(660,1033),(660,1033),(676,1033),(360,1029),(720,1029),
   (992,1029),(992,1029),(992,1029),(992,1029),(992,1033),(992,1033),(992,1033),(992,1033),
   (330,660),(330,660),(330,1044),(330,1044),(330,1044),(330,1044),(330,1044),(330,676),
   (330,676),(322,660),(322,660),(834,1044),(330,656),(330,656),(660,1034),(660,1034),
   (660,1034),(660,1034),(660,1034),(164,594),(164,594),(676,1042),(360,1042),(296,594),
   (296,594),(720,1034),(992,1034),(992,1034),(992,1034),(992,1034),(992,1042),(992,1042),
   (992,1042),(992,1042),(360,660),(360,660),(992,1044),(992,1044),(992,1044),(992,1044)]

def table : List Outcome := half ++ half.map swap

theorem sameLaw : (table.map Prod.fst).Perm (table.map Prod.snd) := by
  simpa [table, List.map_append, List.map_map, swap, Function.comp_def] using
    (List.perm_append_comm (l₁ := half.map Prod.fst) (l₂ := half.map Prod.snd))

set_option maxHeartbeats 3000000 in
theorem valid240 : ∀ p ∈ table, goodPair p = true :=
  List.all_eq_true.mp (by decide +kernel : table.all goodPair = true)

set_option maxHeartbeats 3000000 in
theorem balanced : table.length = 240 ∧ ∀ v : Fin 11,
    (table.filter (fun p => p.1.testBit v.val)).length = 80 ∧
    (table.filter (fun p => p.2.testBit v.val)).length = 80 := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem flat : ∀ e ∈ edges, count defect table e = 12 := by
  have h : edges.all (fun e => decide (count defect table e = 12)) = true := by
    decide +kernel
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp h e he)

theorem exact_peak :
    (∀ xs : List Outcome, ∀ cap, (∀ p ∈ xs, goodPair p = true) →
      (∀ e ∈ edges, count defect xs e ≤ cap) → xs.length ≤ 20 * cap) ∧
    table.length = 240 ∧ (∀ p ∈ table, goodPair p = true) ∧
    (table.map Prod.fst).Perm (table.map Prod.snd) ∧
    (∀ v : Fin 11, (table.filter (fun p => p.1.testBit v.val)).length = 80 ∧
      (table.filter (fun p => p.2.testBit v.val)).length = 80) ∧
    ∀ e ∈ edges, count defect table e = 12 :=
  ⟨any_table, balanced.1, valid240, sameLaw, balanced.2, flat⟩
end Residual208
end

-- source Audit207
section
#print axioms ColorPair207.projected_CNF_unsat
#print axioms ColorPair207.pairwise_counterexample
#print axioms ColorPair207.no_joint_support
#print axioms ColorPair207.vertex_pair_profiles
#print axioms ColorPair207.finite_no_three_coloring
#check ColorPair207.pairwise_counterexample
example : (ColorPair207.edges.eraseDups).length = 20 := by decide +kernel
example : ColorPair207.outcomes.length = 30 := ColorPair207.coverage.1
end

-- source Audit208
section
#print axioms Residual208.cover
#print axioms Residual208.peak_bound
#print axioms Residual208.thin_projection
#print axioms Residual208.small_core_unsat
#print axioms Residual208.every_pair_fails
#print axioms Residual208.exact_peak
#check Residual208.exact_peak
end

-- source Boxes209
section
/-! Seven complete bipartite subgraphs. Direct verification on ordinary
signed clauses. Numbering of vertices starts at zero, variables at one. -/
namespace Boxes209
abbrev Color := Fin 3
abbrev Mask := Bool × Bool × Bool
def get (m : Mask) (c : Color) : Bool :=
  if c.val = 0 then m.1 else if c.val = 1 then m.2.1 else m.2.2

def masks : List Mask :=
  [(true,false,false),(false,true,false),(false,false,true),
   (false,true,true),(true,false,true),(true,true,false)]

abbrev sep (a b : Mask) := ∃ c : Color, get a c = true ∧ get b c = false
abbrev triple (a b c : Mask) := sep a b ∧ sep a c ∧ sep b c
abbrev to3 (p a b c : Mask) := sep p a ∧ sep p b ∧ sep p c
abbrev from3 (p a b c : Mask) := sep a p ∧ sep b p ∧ sep c p
abbrev pre (a b c : Mask) :=
  ∃ x ∈ masks, to3 x a b c ∧ ∃ y ∈ masks, to3 y a b c ∧ sep x y
abbrev post (a b c : Mask) :=
  ∃ x ∈ masks, from3 x a b c ∧ ∃ y ∈ masks, from3 y a b c ∧ sep x y

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8192
/-- Join over the three common palettes. Only 6^3 separator states. -/
theorem impossible : ∀ a ∈ masks, ∀ b ∈ masks, ∀ c ∈ masks,
    ¬ (triple a b c ∧ pre a b c ∧ post a b c) := by
  decide +kernel

abbrev Box := List Nat × List Nat
abbrev Cross (A B : Box) := ∃ x ∈ A.2, x ∈ B.1
abbrev Edge := Nat × Nat × Nat × Nat
abbrev Good (V : List Nat) (E : List Edge) (b : Box) :=
  b.1 ≠ [] ∧ b.2 ≠ [] ∧ (∀ i ∈ b.1, i ∈ V) ∧ (∀ j ∈ b.2, j ∈ V) ∧
  ∀ i ∈ b.1, ∀ j ∈ b.2, ∃ e ∈ E, e.1 = i ∧ e.2.1 = j

def pal (f : Nat → Color) (b : Box) : Mask :=
  (b.2.any (fun i => f i == 0), b.2.any (fun i => f i == 1), b.2.any (fun i => f i == 2))

theorem appear (f : Nat → Color) (b : Box) (c : Color) :
    get (pal f b) c = true ↔ ∃ i ∈ b.2, f i = c := by
  have h := (show ∀ q : Fin 3, q = 0 ∨ q = 1 ∨ q = 2 by decide) c
  rcases h with rfl|rfl|rfl <;> simp [get,pal,List.any_eq_true]

variable {V : List Nat} {E : List Edge} {f : Nat → Color}
abbrev Proper (E : List Edge) (f : Nat → Color) :=
  ∀ e ∈ E, f e.1 ≠ f e.2.1

theorem absent (pr : Proper E f) {b : Box} (g : Good V E b) (i) (hi : i ∈ b.1) :
    get (pal f b) (f i) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨j,hj,e⟩ := (appear f b (f i)).mp h
  obtain ⟨a,ha,u,v⟩ := g.2.2.2.2 i hi j hj
  apply pr a ha
  rw [u,v,e]

theorem goodMask (pr : Proper E f) {b : Box} (g : Good V E b) : pal f b ∈ masks := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ g.1
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ g.2.1
  have table : ∀ (m : Mask) (u v : Color), get m u = false → get m v = true → m ∈ masks := by
    rintro ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> decide
  exact table _ _ (f j) (absent pr g i hi) ((appear ..).mpr ⟨j,hj,rfl⟩)

theorem crosses (pr : Proper E f) {a b : Box} (g : Good V E b) (w : Cross a b) :
    sep (pal f a) (pal f b) := by
  obtain ⟨i,hj,hi⟩ := w
  exact ⟨f i,(appear ..).mpr ⟨i,hj,rfl⟩,absent pr g i hi⟩

/-- A signed literal is indexed by its positive variable number and its polarity. -/
abbrev Lit := Nat × Bool
abbrev CNF := List (List Lit)
abbrev Val := Nat → Bool
def Sat (s : Val) (A : CNF) : Prop :=
  ∀ c ∈ A, (c.any fun t => s t.1 == t.2) = true

def pin (x y : Nat) : List Lit := [(x,true),(y,true)]
def gate (full : Bool) (a b d : Nat) : CNF :=
  [[(a,true),(b,true),(d,false)]] ++
  (if full then [[(a,true),(b,false),(d,true)],[(a,false),(b,true),(d,true)]] else []) ++
  [[(a,false),(b,false),(d,false)]]
def x (i : Nat) := 2*i+1
def y (i : Nat) := 2*i+2
def block (full : Bool) (e : Edge) : CNF :=
  gate full (x e.1) (x e.2.1) e.2.2.1 ++
  gate full (y e.1) (y e.2.1) e.2.2.2 ++ [pin e.2.2.1 e.2.2.2]
def build (full : Bool) (U : List Nat) (A : List Edge) : CNF :=
  U.map (fun i => pin (x i) (y i)) ++ A.flatMap (block full)
def signed (A : CNF) : List (List Int) :=
  A.map (fun c => c.map (fun l => if l.2 then Int.ofNat l.1 else -Int.ofNat l.1))
def color (a b : Bool) : Color := if a then if b then 2 else 1 else 0
def paint (s : Val) (i : Nat) := color (s (x i)) (s (y i))

theorem pinOK (s : Val) (a b : Nat) {A : CNF} (h : Sat s A) (t : pin a b ∈ A) :
    (s a || s b) = true := by simpa [pin] using h _ t

theorem gateOK (s : Val) (a b d : Nat) (full : Bool) (h : Sat s (gate full a b d)) :
    s a = s b → s d = false := by
  have h₁ := h [(a,true),(b,true),(d,false)] (by simp [gate])
  have h₂ := h [(a,false),(b,false),(d,false)] (by simp [gate])
  cases h3 : s a <;> cases h4 : s b <;> cases h5 : s d <;> simp_all

theorem projection {s : Val} {full : Bool} (h : Sat s (build full V E))
    (valid : ∀ e ∈ E, e.1 ∈ V ∧ e.2.1 ∈ V) : Proper E (paint s) := by
  have pv (i) (hi : i ∈ V) : (s (x i) || s (y i)) = true :=
    pinOK s _ _ h (List.mem_append_left _ (List.mem_map.mpr ⟨i,hi,rfl⟩))
  intro e he
  have be : Sat s (block full e) := fun c hc =>
    h _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,he,hc⟩))
  have gx := gateOK s (x e.1) (x e.2.1) e.2.2.1 full (fun c hc =>
    be c (List.mem_append_left _ (List.mem_append_left _ hc)))
  have gy := gateOK s (y e.1) (y e.2.1) e.2.2.2 full (fun c hc =>
    be c (List.mem_append_left _ (List.mem_append_right _ hc)))
  have pd := pinOK s e.2.2.1 e.2.2.2 be (by simp [block])
  have small : ∀ a b c d u v : Bool,
      (a || b) = true → (c || d) = true → (u || v) = true →
      (a = c → u = false) → (b = d → v = false) → color a b ≠ color c d := by decide
  exact small _ _ _ _ _ _ (pv _ (valid e he).1) (pv _ (valid e he).2) pd gx gy

end Boxes209
end

-- source Raw209
section
namespace Boxes209
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 16384
def b0 : Box := ([0],[6, 7, 8, 9])
def b1 : Box := ([6],[12, 13, 14])
def b2 : Box := ([7, 12],[18, 19, 20, 21])
def b3 : Box := ([8, 13, 18],[23, 24, 25])
def b4 : Box := ([9, 14, 19, 23],[27, 28])
def b5 : Box := ([20, 24, 27],[30])
def b6 : Box := ([21, 25, 28, 30],[32])
def V771 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]
def E771 : List Edge := [(0, 6, 67, 68),
  (0, 7, 69, 70),
  (0, 8, 71, 72),
  (0, 9, 73, 74),
  (0, 10, 75, 76),
  (0, 11, 77, 78),
  (1, 12, 79, 80),
  (1, 13, 81, 82),
  (1, 14, 83, 84),
  (1, 15, 85, 86),
  (1, 16, 87, 88),
  (1, 17, 89, 90),
  (2, 18, 91, 92),
  (2, 19, 93, 94),
  (2, 20, 95, 96),
  (2, 21, 97, 98),
  (2, 22, 99, 100),
  (3, 23, 101, 102),
  (3, 24, 103, 104),
  (3, 25, 105, 106),
  (3, 26, 107, 108),
  (4, 27, 109, 110),
  (4, 28, 111, 112),
  (4, 29, 113, 114),
  (5, 30, 115, 116),
  (5, 31, 117, 118),
  (6, 12, 119, 120),
  (6, 13, 121, 122),
  (6, 14, 123, 124),
  (6, 15, 125, 126),
  (6, 16, 127, 128),
  (6, 17, 129, 130),
  (7, 18, 131, 132),
  (7, 19, 133, 134),
  (7, 20, 135, 136),
  (7, 21, 137, 138),
  (7, 22, 139, 140),
  (8, 23, 141, 142),
  (8, 24, 143, 144),
  (8, 25, 145, 146),
  (8, 26, 147, 148),
  (9, 27, 149, 150),
  (9, 28, 151, 152),
  (9, 29, 153, 154),
  (10, 30, 155, 156),
  (10, 31, 157, 158),
  (11, 32, 159, 160),
  (12, 18, 161, 162),
  (12, 19, 163, 164),
  (12, 20, 165, 166),
  (12, 21, 167, 168),
  (12, 22, 169, 170),
  (13, 23, 171, 172),
  (13, 24, 173, 174),
  (13, 25, 175, 176),
  (13, 26, 177, 178),
  (14, 27, 179, 180),
  (14, 28, 181, 182),
  (14, 29, 183, 184),
  (15, 30, 185, 186),
  (15, 31, 187, 188),
  (16, 32, 189, 190),
  (18, 23, 191, 192),
  (18, 24, 193, 194),
  (18, 25, 195, 196),
  (18, 26, 197, 198),
  (19, 27, 199, 200),
  (19, 28, 201, 202),
  (19, 29, 203, 204),
  (20, 30, 205, 206),
  (20, 31, 207, 208),
  (21, 32, 209, 210),
  (23, 27, 211, 212),
  (23, 28, 213, 214),
  (23, 29, 215, 216),
  (24, 30, 217, 218),
  (24, 31, 219, 220),
  (25, 32, 221, 222),
  (27, 30, 223, 224),
  (27, 31, 225, 226),
  (28, 32, 227, 228),
  (30, 32, 229, 230)]
def cnf771 := build true V771 E771
def raw771 : List (List Int) := [[1, 2],
  [3, 4],
  [5, 6],
  [7, 8],
  [9, 10],
  [11, 12],
  [13, 14],
  [15, 16],
  [17, 18],
  [19, 20],
  [21, 22],
  [23, 24],
  [25, 26],
  [27, 28],
  [29, 30],
  [31, 32],
  [33, 34],
  [35, 36],
  [37, 38],
  [39, 40],
  [41, 42],
  [43, 44],
  [45, 46],
  [47, 48],
  [49, 50],
  [51, 52],
  [53, 54],
  [55, 56],
  [57, 58],
  [59, 60],
  [61, 62],
  [63, 64],
  [65, 66],
  [1, 13, -67],
  [1, -13, 67],
  [-1, 13, 67],
  [-1, -13, -67],
  [2, 14, -68],
  [2, -14, 68],
  [-2, 14, 68],
  [-2, -14, -68],
  [67, 68],
  [1, 15, -69],
  [1, -15, 69],
  [-1, 15, 69],
  [-1, -15, -69],
  [2, 16, -70],
  [2, -16, 70],
  [-2, 16, 70],
  [-2, -16, -70],
  [69, 70],
  [1, 17, -71],
  [1, -17, 71],
  [-1, 17, 71],
  [-1, -17, -71],
  [2, 18, -72],
  [2, -18, 72],
  [-2, 18, 72],
  [-2, -18, -72],
  [71, 72],
  [1, 19, -73],
  [1, -19, 73],
  [-1, 19, 73],
  [-1, -19, -73],
  [2, 20, -74],
  [2, -20, 74],
  [-2, 20, 74],
  [-2, -20, -74],
  [73, 74],
  [1, 21, -75],
  [1, -21, 75],
  [-1, 21, 75],
  [-1, -21, -75],
  [2, 22, -76],
  [2, -22, 76],
  [-2, 22, 76],
  [-2, -22, -76],
  [75, 76],
  [1, 23, -77],
  [1, -23, 77],
  [-1, 23, 77],
  [-1, -23, -77],
  [2, 24, -78],
  [2, -24, 78],
  [-2, 24, 78],
  [-2, -24, -78],
  [77, 78],
  [3, 25, -79],
  [3, -25, 79],
  [-3, 25, 79],
  [-3, -25, -79],
  [4, 26, -80],
  [4, -26, 80],
  [-4, 26, 80],
  [-4, -26, -80],
  [79, 80],
  [3, 27, -81],
  [3, -27, 81],
  [-3, 27, 81],
  [-3, -27, -81],
  [4, 28, -82],
  [4, -28, 82],
  [-4, 28, 82],
  [-4, -28, -82],
  [81, 82],
  [3, 29, -83],
  [3, -29, 83],
  [-3, 29, 83],
  [-3, -29, -83],
  [4, 30, -84],
  [4, -30, 84],
  [-4, 30, 84],
  [-4, -30, -84],
  [83, 84],
  [3, 31, -85],
  [3, -31, 85],
  [-3, 31, 85],
  [-3, -31, -85],
  [4, 32, -86],
  [4, -32, 86],
  [-4, 32, 86],
  [-4, -32, -86],
  [85, 86],
  [3, 33, -87],
  [3, -33, 87],
  [-3, 33, 87],
  [-3, -33, -87],
  [4, 34, -88],
  [4, -34, 88],
  [-4, 34, 88],
  [-4, -34, -88],
  [87, 88],
  [3, 35, -89],
  [3, -35, 89],
  [-3, 35, 89],
  [-3, -35, -89],
  [4, 36, -90],
  [4, -36, 90],
  [-4, 36, 90],
  [-4, -36, -90],
  [89, 90],
  [5, 37, -91],
  [5, -37, 91],
  [-5, 37, 91],
  [-5, -37, -91],
  [6, 38, -92],
  [6, -38, 92],
  [-6, 38, 92],
  [-6, -38, -92],
  [91, 92],
  [5, 39, -93],
  [5, -39, 93],
  [-5, 39, 93],
  [-5, -39, -93],
  [6, 40, -94],
  [6, -40, 94],
  [-6, 40, 94],
  [-6, -40, -94],
  [93, 94],
  [5, 41, -95],
  [5, -41, 95],
  [-5, 41, 95],
  [-5, -41, -95],
  [6, 42, -96],
  [6, -42, 96],
  [-6, 42, 96],
  [-6, -42, -96],
  [95, 96],
  [5, 43, -97],
  [5, -43, 97],
  [-5, 43, 97],
  [-5, -43, -97],
  [6, 44, -98],
  [6, -44, 98],
  [-6, 44, 98],
  [-6, -44, -98],
  [97, 98],
  [5, 45, -99],
  [5, -45, 99],
  [-5, 45, 99],
  [-5, -45, -99],
  [6, 46, -100],
  [6, -46, 100],
  [-6, 46, 100],
  [-6, -46, -100],
  [99, 100],
  [7, 47, -101],
  [7, -47, 101],
  [-7, 47, 101],
  [-7, -47, -101],
  [8, 48, -102],
  [8, -48, 102],
  [-8, 48, 102],
  [-8, -48, -102],
  [101, 102],
  [7, 49, -103],
  [7, -49, 103],
  [-7, 49, 103],
  [-7, -49, -103],
  [8, 50, -104],
  [8, -50, 104],
  [-8, 50, 104],
  [-8, -50, -104],
  [103, 104],
  [7, 51, -105],
  [7, -51, 105],
  [-7, 51, 105],
  [-7, -51, -105],
  [8, 52, -106],
  [8, -52, 106],
  [-8, 52, 106],
  [-8, -52, -106],
  [105, 106],
  [7, 53, -107],
  [7, -53, 107],
  [-7, 53, 107],
  [-7, -53, -107],
  [8, 54, -108],
  [8, -54, 108],
  [-8, 54, 108],
  [-8, -54, -108],
  [107, 108],
  [9, 55, -109],
  [9, -55, 109],
  [-9, 55, 109],
  [-9, -55, -109],
  [10, 56, -110],
  [10, -56, 110],
  [-10, 56, 110],
  [-10, -56, -110],
  [109, 110],
  [9, 57, -111],
  [9, -57, 111],
  [-9, 57, 111],
  [-9, -57, -111],
  [10, 58, -112],
  [10, -58, 112],
  [-10, 58, 112],
  [-10, -58, -112],
  [111, 112],
  [9, 59, -113],
  [9, -59, 113],
  [-9, 59, 113],
  [-9, -59, -113],
  [10, 60, -114],
  [10, -60, 114],
  [-10, 60, 114],
  [-10, -60, -114],
  [113, 114],
  [11, 61, -115],
  [11, -61, 115],
  [-11, 61, 115],
  [-11, -61, -115],
  [12, 62, -116],
  [12, -62, 116],
  [-12, 62, 116],
  [-12, -62, -116],
  [115, 116],
  [11, 63, -117],
  [11, -63, 117],
  [-11, 63, 117],
  [-11, -63, -117],
  [12, 64, -118],
  [12, -64, 118],
  [-12, 64, 118],
  [-12, -64, -118],
  [117, 118],
  [13, 25, -119],
  [13, -25, 119],
  [-13, 25, 119],
  [-13, -25, -119],
  [14, 26, -120],
  [14, -26, 120],
  [-14, 26, 120],
  [-14, -26, -120],
  [119, 120],
  [13, 27, -121],
  [13, -27, 121],
  [-13, 27, 121],
  [-13, -27, -121],
  [14, 28, -122],
  [14, -28, 122],
  [-14, 28, 122],
  [-14, -28, -122],
  [121, 122],
  [13, 29, -123],
  [13, -29, 123],
  [-13, 29, 123],
  [-13, -29, -123],
  [14, 30, -124],
  [14, -30, 124],
  [-14, 30, 124],
  [-14, -30, -124],
  [123, 124],
  [13, 31, -125],
  [13, -31, 125],
  [-13, 31, 125],
  [-13, -31, -125],
  [14, 32, -126],
  [14, -32, 126],
  [-14, 32, 126],
  [-14, -32, -126],
  [125, 126],
  [13, 33, -127],
  [13, -33, 127],
  [-13, 33, 127],
  [-13, -33, -127],
  [14, 34, -128],
  [14, -34, 128],
  [-14, 34, 128],
  [-14, -34, -128],
  [127, 128],
  [13, 35, -129],
  [13, -35, 129],
  [-13, 35, 129],
  [-13, -35, -129],
  [14, 36, -130],
  [14, -36, 130],
  [-14, 36, 130],
  [-14, -36, -130],
  [129, 130],
  [15, 37, -131],
  [15, -37, 131],
  [-15, 37, 131],
  [-15, -37, -131],
  [16, 38, -132],
  [16, -38, 132],
  [-16, 38, 132],
  [-16, -38, -132],
  [131, 132],
  [15, 39, -133],
  [15, -39, 133],
  [-15, 39, 133],
  [-15, -39, -133],
  [16, 40, -134],
  [16, -40, 134],
  [-16, 40, 134],
  [-16, -40, -134],
  [133, 134],
  [15, 41, -135],
  [15, -41, 135],
  [-15, 41, 135],
  [-15, -41, -135],
  [16, 42, -136],
  [16, -42, 136],
  [-16, 42, 136],
  [-16, -42, -136],
  [135, 136],
  [15, 43, -137],
  [15, -43, 137],
  [-15, 43, 137],
  [-15, -43, -137],
  [16, 44, -138],
  [16, -44, 138],
  [-16, 44, 138],
  [-16, -44, -138],
  [137, 138],
  [15, 45, -139],
  [15, -45, 139],
  [-15, 45, 139],
  [-15, -45, -139],
  [16, 46, -140],
  [16, -46, 140],
  [-16, 46, 140],
  [-16, -46, -140],
  [139, 140],
  [17, 47, -141],
  [17, -47, 141],
  [-17, 47, 141],
  [-17, -47, -141],
  [18, 48, -142],
  [18, -48, 142],
  [-18, 48, 142],
  [-18, -48, -142],
  [141, 142],
  [17, 49, -143],
  [17, -49, 143],
  [-17, 49, 143],
  [-17, -49, -143],
  [18, 50, -144],
  [18, -50, 144],
  [-18, 50, 144],
  [-18, -50, -144],
  [143, 144],
  [17, 51, -145],
  [17, -51, 145],
  [-17, 51, 145],
  [-17, -51, -145],
  [18, 52, -146],
  [18, -52, 146],
  [-18, 52, 146],
  [-18, -52, -146],
  [145, 146],
  [17, 53, -147],
  [17, -53, 147],
  [-17, 53, 147],
  [-17, -53, -147],
  [18, 54, -148],
  [18, -54, 148],
  [-18, 54, 148],
  [-18, -54, -148],
  [147, 148],
  [19, 55, -149],
  [19, -55, 149],
  [-19, 55, 149],
  [-19, -55, -149],
  [20, 56, -150],
  [20, -56, 150],
  [-20, 56, 150],
  [-20, -56, -150],
  [149, 150],
  [19, 57, -151],
  [19, -57, 151],
  [-19, 57, 151],
  [-19, -57, -151],
  [20, 58, -152],
  [20, -58, 152],
  [-20, 58, 152],
  [-20, -58, -152],
  [151, 152],
  [19, 59, -153],
  [19, -59, 153],
  [-19, 59, 153],
  [-19, -59, -153],
  [20, 60, -154],
  [20, -60, 154],
  [-20, 60, 154],
  [-20, -60, -154],
  [153, 154],
  [21, 61, -155],
  [21, -61, 155],
  [-21, 61, 155],
  [-21, -61, -155],
  [22, 62, -156],
  [22, -62, 156],
  [-22, 62, 156],
  [-22, -62, -156],
  [155, 156],
  [21, 63, -157],
  [21, -63, 157],
  [-21, 63, 157],
  [-21, -63, -157],
  [22, 64, -158],
  [22, -64, 158],
  [-22, 64, 158],
  [-22, -64, -158],
  [157, 158],
  [23, 65, -159],
  [23, -65, 159],
  [-23, 65, 159],
  [-23, -65, -159],
  [24, 66, -160],
  [24, -66, 160],
  [-24, 66, 160],
  [-24, -66, -160],
  [159, 160],
  [25, 37, -161],
  [25, -37, 161],
  [-25, 37, 161],
  [-25, -37, -161],
  [26, 38, -162],
  [26, -38, 162],
  [-26, 38, 162],
  [-26, -38, -162],
  [161, 162],
  [25, 39, -163],
  [25, -39, 163],
  [-25, 39, 163],
  [-25, -39, -163],
  [26, 40, -164],
  [26, -40, 164],
  [-26, 40, 164],
  [-26, -40, -164],
  [163, 164],
  [25, 41, -165],
  [25, -41, 165],
  [-25, 41, 165],
  [-25, -41, -165],
  [26, 42, -166],
  [26, -42, 166],
  [-26, 42, 166],
  [-26, -42, -166],
  [165, 166],
  [25, 43, -167],
  [25, -43, 167],
  [-25, 43, 167],
  [-25, -43, -167],
  [26, 44, -168],
  [26, -44, 168],
  [-26, 44, 168],
  [-26, -44, -168],
  [167, 168],
  [25, 45, -169],
  [25, -45, 169],
  [-25, 45, 169],
  [-25, -45, -169],
  [26, 46, -170],
  [26, -46, 170],
  [-26, 46, 170],
  [-26, -46, -170],
  [169, 170],
  [27, 47, -171],
  [27, -47, 171],
  [-27, 47, 171],
  [-27, -47, -171],
  [28, 48, -172],
  [28, -48, 172],
  [-28, 48, 172],
  [-28, -48, -172],
  [171, 172],
  [27, 49, -173],
  [27, -49, 173],
  [-27, 49, 173],
  [-27, -49, -173],
  [28, 50, -174],
  [28, -50, 174],
  [-28, 50, 174],
  [-28, -50, -174],
  [173, 174],
  [27, 51, -175],
  [27, -51, 175],
  [-27, 51, 175],
  [-27, -51, -175],
  [28, 52, -176],
  [28, -52, 176],
  [-28, 52, 176],
  [-28, -52, -176],
  [175, 176],
  [27, 53, -177],
  [27, -53, 177],
  [-27, 53, 177],
  [-27, -53, -177],
  [28, 54, -178],
  [28, -54, 178],
  [-28, 54, 178],
  [-28, -54, -178],
  [177, 178],
  [29, 55, -179],
  [29, -55, 179],
  [-29, 55, 179],
  [-29, -55, -179],
  [30, 56, -180],
  [30, -56, 180],
  [-30, 56, 180],
  [-30, -56, -180],
  [179, 180],
  [29, 57, -181],
  [29, -57, 181],
  [-29, 57, 181],
  [-29, -57, -181],
  [30, 58, -182],
  [30, -58, 182],
  [-30, 58, 182],
  [-30, -58, -182],
  [181, 182],
  [29, 59, -183],
  [29, -59, 183],
  [-29, 59, 183],
  [-29, -59, -183],
  [30, 60, -184],
  [30, -60, 184],
  [-30, 60, 184],
  [-30, -60, -184],
  [183, 184],
  [31, 61, -185],
  [31, -61, 185],
  [-31, 61, 185],
  [-31, -61, -185],
  [32, 62, -186],
  [32, -62, 186],
  [-32, 62, 186],
  [-32, -62, -186],
  [185, 186],
  [31, 63, -187],
  [31, -63, 187],
  [-31, 63, 187],
  [-31, -63, -187],
  [32, 64, -188],
  [32, -64, 188],
  [-32, 64, 188],
  [-32, -64, -188],
  [187, 188],
  [33, 65, -189],
  [33, -65, 189],
  [-33, 65, 189],
  [-33, -65, -189],
  [34, 66, -190],
  [34, -66, 190],
  [-34, 66, 190],
  [-34, -66, -190],
  [189, 190],
  [37, 47, -191],
  [37, -47, 191],
  [-37, 47, 191],
  [-37, -47, -191],
  [38, 48, -192],
  [38, -48, 192],
  [-38, 48, 192],
  [-38, -48, -192],
  [191, 192],
  [37, 49, -193],
  [37, -49, 193],
  [-37, 49, 193],
  [-37, -49, -193],
  [38, 50, -194],
  [38, -50, 194],
  [-38, 50, 194],
  [-38, -50, -194],
  [193, 194],
  [37, 51, -195],
  [37, -51, 195],
  [-37, 51, 195],
  [-37, -51, -195],
  [38, 52, -196],
  [38, -52, 196],
  [-38, 52, 196],
  [-38, -52, -196],
  [195, 196],
  [37, 53, -197],
  [37, -53, 197],
  [-37, 53, 197],
  [-37, -53, -197],
  [38, 54, -198],
  [38, -54, 198],
  [-38, 54, 198],
  [-38, -54, -198],
  [197, 198],
  [39, 55, -199],
  [39, -55, 199],
  [-39, 55, 199],
  [-39, -55, -199],
  [40, 56, -200],
  [40, -56, 200],
  [-40, 56, 200],
  [-40, -56, -200],
  [199, 200],
  [39, 57, -201],
  [39, -57, 201],
  [-39, 57, 201],
  [-39, -57, -201],
  [40, 58, -202],
  [40, -58, 202],
  [-40, 58, 202],
  [-40, -58, -202],
  [201, 202],
  [39, 59, -203],
  [39, -59, 203],
  [-39, 59, 203],
  [-39, -59, -203],
  [40, 60, -204],
  [40, -60, 204],
  [-40, 60, 204],
  [-40, -60, -204],
  [203, 204],
  [41, 61, -205],
  [41, -61, 205],
  [-41, 61, 205],
  [-41, -61, -205],
  [42, 62, -206],
  [42, -62, 206],
  [-42, 62, 206],
  [-42, -62, -206],
  [205, 206],
  [41, 63, -207],
  [41, -63, 207],
  [-41, 63, 207],
  [-41, -63, -207],
  [42, 64, -208],
  [42, -64, 208],
  [-42, 64, 208],
  [-42, -64, -208],
  [207, 208],
  [43, 65, -209],
  [43, -65, 209],
  [-43, 65, 209],
  [-43, -65, -209],
  [44, 66, -210],
  [44, -66, 210],
  [-44, 66, 210],
  [-44, -66, -210],
  [209, 210],
  [47, 55, -211],
  [47, -55, 211],
  [-47, 55, 211],
  [-47, -55, -211],
  [48, 56, -212],
  [48, -56, 212],
  [-48, 56, 212],
  [-48, -56, -212],
  [211, 212],
  [47, 57, -213],
  [47, -57, 213],
  [-47, 57, 213],
  [-47, -57, -213],
  [48, 58, -214],
  [48, -58, 214],
  [-48, 58, 214],
  [-48, -58, -214],
  [213, 214],
  [47, 59, -215],
  [47, -59, 215],
  [-47, 59, 215],
  [-47, -59, -215],
  [48, 60, -216],
  [48, -60, 216],
  [-48, 60, 216],
  [-48, -60, -216],
  [215, 216],
  [49, 61, -217],
  [49, -61, 217],
  [-49, 61, 217],
  [-49, -61, -217],
  [50, 62, -218],
  [50, -62, 218],
  [-50, 62, 218],
  [-50, -62, -218],
  [217, 218],
  [49, 63, -219],
  [49, -63, 219],
  [-49, 63, 219],
  [-49, -63, -219],
  [50, 64, -220],
  [50, -64, 220],
  [-50, 64, 220],
  [-50, -64, -220],
  [219, 220],
  [51, 65, -221],
  [51, -65, 221],
  [-51, 65, 221],
  [-51, -65, -221],
  [52, 66, -222],
  [52, -66, 222],
  [-52, 66, 222],
  [-52, -66, -222],
  [221, 222],
  [55, 61, -223],
  [55, -61, 223],
  [-55, 61, 223],
  [-55, -61, -223],
  [56, 62, -224],
  [56, -62, 224],
  [-56, 62, 224],
  [-56, -62, -224],
  [223, 224],
  [55, 63, -225],
  [55, -63, 225],
  [-55, 63, 225],
  [-55, -63, -225],
  [56, 64, -226],
  [56, -64, 226],
  [-56, 64, 226],
  [-56, -64, -226],
  [225, 226],
  [57, 65, -227],
  [57, -65, 227],
  [-57, 65, 227],
  [-57, -65, -227],
  [58, 66, -228],
  [58, -66, 228],
  [-58, 66, 228],
  [-58, -66, -228],
  [227, 228],
  [61, 65, -229],
  [61, -65, 229],
  [-61, 65, 229],
  [-61, -65, -229],
  [62, 66, -230],
  [62, -66, 230],
  [-62, 66, 230],
  [-62, -66, -230],
  [229, 230]]
theorem identical771 : signed cnf771 = raw771 := by rfl
theorem size771 : cnf771.length = 771 := by decide +kernel
theorem unsat771 : ¬ ∃ s, Sat s cnf771 := by
  rintro ⟨s,h⟩
  have pr := projection (V := V771) (E := E771) (full := true) h (by decide +kernel)
  have g0 : Good V771 E771 b0 := by decide +kernel
  have m0 := goodMask pr g0
  have g1 : Good V771 E771 b1 := by decide +kernel
  have m1 := goodMask pr g1
  have g2 : Good V771 E771 b2 := by decide +kernel
  have m2 := goodMask pr g2
  have g3 : Good V771 E771 b3 := by decide +kernel
  have m3 := goodMask pr g3
  have g4 : Good V771 E771 b4 := by decide +kernel
  have m4 := goodMask pr g4
  have g5 : Good V771 E771 b5 := by decide +kernel
  have m5 := goodMask pr g5
  have g6 : Good V771 E771 b6 := by decide +kernel
  have m6 := goodMask pr g6
  apply impossible _ m2 _ m3 _ m4
  exact ⟨⟨(crosses pr g3 (a := b2) (by decide +kernel)),(crosses pr g4 (a := b2) (by decide +kernel)),(crosses pr g4 (a := b3) (by decide +kernel))⟩,
    ⟨_,m0,⟨(crosses pr g2 (a := b0) (by decide +kernel)),(crosses pr g3 (a := b0) (by decide +kernel)),(crosses pr g4 (a := b0) (by decide +kernel))⟩,_,m1,⟨(crosses pr g2 (a := b1) (by decide +kernel)),(crosses pr g3 (a := b1) (by decide +kernel)),(crosses pr g4 (a := b1) (by decide +kernel))⟩,(crosses pr g1 (a := b0) (by decide +kernel))⟩,
    ⟨_,m5,⟨(crosses pr g5 (a := b2) (by decide +kernel)),(crosses pr g5 (a := b3) (by decide +kernel)),(crosses pr g5 (a := b4) (by decide +kernel))⟩,_,m6,⟨(crosses pr g6 (a := b2) (by decide +kernel)),(crosses pr g6 (a := b3) (by decide +kernel)),(crosses pr g6 (a := b4) (by decide +kernel))⟩,(crosses pr g6 (a := b5) (by decide +kernel))⟩⟩
def V214 : List Nat := [0, 6, 7, 8, 9, 12, 13, 14, 18, 19, 20, 21, 23, 24, 25, 27, 28, 30, 32]
def E214 : List Edge := [(0, 6, 67, 68),
  (0, 7, 69, 70),
  (0, 8, 71, 72),
  (0, 9, 73, 74),
  (6, 12, 119, 120),
  (6, 13, 121, 122),
  (6, 14, 123, 124),
  (7, 18, 131, 132),
  (7, 19, 133, 134),
  (7, 20, 135, 136),
  (7, 21, 137, 138),
  (8, 23, 141, 142),
  (8, 24, 143, 144),
  (8, 25, 145, 146),
  (9, 27, 149, 150),
  (9, 28, 151, 152),
  (12, 18, 161, 162),
  (12, 19, 163, 164),
  (12, 20, 165, 166),
  (12, 21, 167, 168),
  (13, 23, 171, 172),
  (13, 24, 173, 174),
  (13, 25, 175, 176),
  (14, 27, 179, 180),
  (14, 28, 181, 182),
  (18, 23, 191, 192),
  (18, 24, 193, 194),
  (18, 25, 195, 196),
  (19, 27, 199, 200),
  (19, 28, 201, 202),
  (20, 30, 205, 206),
  (21, 32, 209, 210),
  (23, 27, 211, 212),
  (23, 28, 213, 214),
  (24, 30, 217, 218),
  (25, 32, 221, 222),
  (27, 30, 223, 224),
  (28, 32, 227, 228),
  (30, 32, 229, 230)]
def cnf214 := build false V214 E214
def raw214 : List (List Int) := [[1, 2],
  [13, 14],
  [15, 16],
  [17, 18],
  [19, 20],
  [25, 26],
  [27, 28],
  [29, 30],
  [37, 38],
  [39, 40],
  [41, 42],
  [43, 44],
  [47, 48],
  [49, 50],
  [51, 52],
  [55, 56],
  [57, 58],
  [61, 62],
  [65, 66],
  [1, 13, -67],
  [-1, -13, -67],
  [2, 14, -68],
  [-2, -14, -68],
  [67, 68],
  [1, 15, -69],
  [-1, -15, -69],
  [2, 16, -70],
  [-2, -16, -70],
  [69, 70],
  [1, 17, -71],
  [-1, -17, -71],
  [2, 18, -72],
  [-2, -18, -72],
  [71, 72],
  [1, 19, -73],
  [-1, -19, -73],
  [2, 20, -74],
  [-2, -20, -74],
  [73, 74],
  [13, 25, -119],
  [-13, -25, -119],
  [14, 26, -120],
  [-14, -26, -120],
  [119, 120],
  [13, 27, -121],
  [-13, -27, -121],
  [14, 28, -122],
  [-14, -28, -122],
  [121, 122],
  [13, 29, -123],
  [-13, -29, -123],
  [14, 30, -124],
  [-14, -30, -124],
  [123, 124],
  [15, 37, -131],
  [-15, -37, -131],
  [16, 38, -132],
  [-16, -38, -132],
  [131, 132],
  [15, 39, -133],
  [-15, -39, -133],
  [16, 40, -134],
  [-16, -40, -134],
  [133, 134],
  [15, 41, -135],
  [-15, -41, -135],
  [16, 42, -136],
  [-16, -42, -136],
  [135, 136],
  [15, 43, -137],
  [-15, -43, -137],
  [16, 44, -138],
  [-16, -44, -138],
  [137, 138],
  [17, 47, -141],
  [-17, -47, -141],
  [18, 48, -142],
  [-18, -48, -142],
  [141, 142],
  [17, 49, -143],
  [-17, -49, -143],
  [18, 50, -144],
  [-18, -50, -144],
  [143, 144],
  [17, 51, -145],
  [-17, -51, -145],
  [18, 52, -146],
  [-18, -52, -146],
  [145, 146],
  [19, 55, -149],
  [-19, -55, -149],
  [20, 56, -150],
  [-20, -56, -150],
  [149, 150],
  [19, 57, -151],
  [-19, -57, -151],
  [20, 58, -152],
  [-20, -58, -152],
  [151, 152],
  [25, 37, -161],
  [-25, -37, -161],
  [26, 38, -162],
  [-26, -38, -162],
  [161, 162],
  [25, 39, -163],
  [-25, -39, -163],
  [26, 40, -164],
  [-26, -40, -164],
  [163, 164],
  [25, 41, -165],
  [-25, -41, -165],
  [26, 42, -166],
  [-26, -42, -166],
  [165, 166],
  [25, 43, -167],
  [-25, -43, -167],
  [26, 44, -168],
  [-26, -44, -168],
  [167, 168],
  [27, 47, -171],
  [-27, -47, -171],
  [28, 48, -172],
  [-28, -48, -172],
  [171, 172],
  [27, 49, -173],
  [-27, -49, -173],
  [28, 50, -174],
  [-28, -50, -174],
  [173, 174],
  [27, 51, -175],
  [-27, -51, -175],
  [28, 52, -176],
  [-28, -52, -176],
  [175, 176],
  [29, 55, -179],
  [-29, -55, -179],
  [30, 56, -180],
  [-30, -56, -180],
  [179, 180],
  [29, 57, -181],
  [-29, -57, -181],
  [30, 58, -182],
  [-30, -58, -182],
  [181, 182],
  [37, 47, -191],
  [-37, -47, -191],
  [38, 48, -192],
  [-38, -48, -192],
  [191, 192],
  [37, 49, -193],
  [-37, -49, -193],
  [38, 50, -194],
  [-38, -50, -194],
  [193, 194],
  [37, 51, -195],
  [-37, -51, -195],
  [38, 52, -196],
  [-38, -52, -196],
  [195, 196],
  [39, 55, -199],
  [-39, -55, -199],
  [40, 56, -200],
  [-40, -56, -200],
  [199, 200],
  [39, 57, -201],
  [-39, -57, -201],
  [40, 58, -202],
  [-40, -58, -202],
  [201, 202],
  [41, 61, -205],
  [-41, -61, -205],
  [42, 62, -206],
  [-42, -62, -206],
  [205, 206],
  [43, 65, -209],
  [-43, -65, -209],
  [44, 66, -210],
  [-44, -66, -210],
  [209, 210],
  [47, 55, -211],
  [-47, -55, -211],
  [48, 56, -212],
  [-48, -56, -212],
  [211, 212],
  [47, 57, -213],
  [-47, -57, -213],
  [48, 58, -214],
  [-48, -58, -214],
  [213, 214],
  [49, 61, -217],
  [-49, -61, -217],
  [50, 62, -218],
  [-50, -62, -218],
  [217, 218],
  [51, 65, -221],
  [-51, -65, -221],
  [52, 66, -222],
  [-52, -66, -222],
  [221, 222],
  [55, 61, -223],
  [-55, -61, -223],
  [56, 62, -224],
  [-56, -62, -224],
  [223, 224],
  [57, 65, -227],
  [-57, -65, -227],
  [58, 66, -228],
  [-58, -66, -228],
  [227, 228],
  [61, 65, -229],
  [-61, -65, -229],
  [62, 66, -230],
  [-62, -66, -230],
  [229, 230]]
theorem identical214 : signed cnf214 = raw214 := by rfl
theorem size214 : cnf214.length = 214 := by decide +kernel
theorem unsat214 : ¬ ∃ s, Sat s cnf214 := by
  rintro ⟨s,h⟩
  have pr := projection (V := V214) (E := E214) (full := false) h (by decide +kernel)
  have g0 : Good V214 E214 b0 := by decide +kernel
  have m0 := goodMask pr g0
  have g1 : Good V214 E214 b1 := by decide +kernel
  have m1 := goodMask pr g1
  have g2 : Good V214 E214 b2 := by decide +kernel
  have m2 := goodMask pr g2
  have g3 : Good V214 E214 b3 := by decide +kernel
  have m3 := goodMask pr g3
  have g4 : Good V214 E214 b4 := by decide +kernel
  have m4 := goodMask pr g4
  have g5 : Good V214 E214 b5 := by decide +kernel
  have m5 := goodMask pr g5
  have g6 : Good V214 E214 b6 := by decide +kernel
  have m6 := goodMask pr g6
  apply impossible _ m2 _ m3 _ m4
  exact ⟨⟨(crosses pr g3 (a := b2) (by decide +kernel)),(crosses pr g4 (a := b2) (by decide +kernel)),(crosses pr g4 (a := b3) (by decide +kernel))⟩,
    ⟨_,m0,⟨(crosses pr g2 (a := b0) (by decide +kernel)),(crosses pr g3 (a := b0) (by decide +kernel)),(crosses pr g4 (a := b0) (by decide +kernel))⟩,_,m1,⟨(crosses pr g2 (a := b1) (by decide +kernel)),(crosses pr g3 (a := b1) (by decide +kernel)),(crosses pr g4 (a := b1) (by decide +kernel))⟩,(crosses pr g1 (a := b0) (by decide +kernel))⟩,
    ⟨_,m5,⟨(crosses pr g5 (a := b2) (by decide +kernel)),(crosses pr g5 (a := b3) (by decide +kernel)),(crosses pr g5 (a := b4) (by decide +kernel))⟩,_,m6,⟨(crosses pr g6 (a := b2) (by decide +kernel)),(crosses pr g6 (a := b3) (by decide +kernel)),(crosses pr g6 (a := b4) (by decide +kernel))⟩,(crosses pr g6 (a := b5) (by decide +kernel))⟩⟩
end Boxes209
end

-- source Weight209
section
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
end

-- source Lower209
section
namespace Balance209
open Boxes209
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
set_option synthInstance.maxSize 16384
abbrev Row := Nat → Fin 3
def blank (f : Row) (i : Nat) : Nat := if f i = 0 then 1 else 0
def legal (E : List Edge) (f : Row) : Prop := ∀ e ∈ E, f e.1 = f e.2.1 → f e.1 = 0
def bits (x y : Bool) : Tag := if x then if y then 3 else 1 else if y then 2 else 0
def seen (f : Row) (l : List Nat) (c : Fin 3) := l.any fun i => f i == c
def tag (f : Row) (l : List Nat) : Tag := bits (seen f l 1) (seen f l 2)

theorem topMiss : ∀ x y : Tag, miss 3 y ≤ miss x y := by decide
theorem oneStep {f : Row} (h : legal E214 f) (i : Nat) (l r : List Nat)
    (hi : i ∈ l) (adj : ∀ j ∈ r, ∃ e ∈ E214, e.1 = i ∧ e.2.1 = j) :
    miss (tag f l) (tag f r) ≤ blank f i := by
  have tr : seen f l (f i) = true := List.any_eq_true.mpr ⟨i,hi,by simp⟩
  by_cases z : f i = 0
  · simp only [blank,z,ite_true]; unfold miss; split <;> decide
  have fl : seen f r (f i) = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨j,hj,eq⟩ := List.any_eq_true.mp ht
    obtain ⟨e,he,u,v⟩ := adj j hj
    apply z
    have hh := h _ he
    rw [u,v] at hh
    exact hh (eq_of_beq eq).symm
  have pick : f i = 0 ∨ f i = 1 ∨ f i = 2 :=
    (show ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 by decide) _
  have small : ∀ x y w u : Bool,
      ((x = true ∧ w = false) ∨ (y = true ∧ u = false)) → miss (bits x y) (bits w u) = 0 := by decide
  have drop : miss (tag f l) (tag f r) = 0 := by
    apply small
    rcases pick with e|e|e
    · exact (z e).elim
    · rw [e] at tr fl;exact Or.inl ⟨tr,fl⟩
    · rw [e] at tr fl;exact Or.inr ⟨tr,fl⟩
  rw [drop];exact Nat.zero_le _

def fl (f : Row) := forced (tag f b0.2) (tag f b1.2) (tag f b2.2) (tag f b3.2) (tag f b4.2) (tag f b5.2) (tag f b6.2)
theorem dominates {f : Row} (h : legal E214 f) (i) (hi : i ∈ V214) : fl f i ≤ blank f i := by
  simp only [V214,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Nat.le_trans (topMiss _ _) (oneStep h 0 [0] b0.2 (by decide +kernel) (by decide +kernel))
  · exact oneStep h 6 b0.2 b1.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 7 b0.2 b2.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 8 b0.2 b3.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 9 b0.2 b4.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 12 b1.2 b2.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 13 b1.2 b3.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 14 b1.2 b4.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 18 b2.2 b3.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 19 b2.2 b4.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 20 b2.2 b5.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 21 b2.2 b6.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 23 b3.2 b4.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 24 b3.2 b5.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 25 b3.2 b6.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 27 b4.2 b5.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 28 b4.2 b6.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 30 b5.2 b6.2 (by decide +kernel) (by decide +kernel)
  · exact oneStep h 32 b6.2 [] (by decide +kernel) (by decide +kernel)

theorem mapMon {α : Type} (U : List α) (p q : α → Nat) (h : ∀ i ∈ U, p i ≤ q i) :
    (U.map p).sum ≤ (U.map q).sum := by
  induction U with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun a ha => h a (by simp [ha])))

theorem weight {f : Row} (h : legal E214 f) : 12 ≤ score (blank f) := by
  have idx : ∀ i ∈ vlist, i ∈ V214 := by decide +kernel
  have eidx : ∀ e ∈ elist, e.1 ∈ V214 ∧ e.2 ∈ V214 := by decide +kernel
  have h1 : 12 ≤ score (fl f) := localBound .. 
  refine Nat.le_trans h1 (Nat.add_le_add (mapMon _ _ _ ?_) (mapMon _ _ _ ?_))
  · exact fun i hi => dominates h i (idx i hi)
  · exact fun t ht => Nat.mul_le_mul (dominates h t.1 (eidx t ht).1) (dominates h t.2 (eidx t ht).2)

def count (T : List Row) (i : Nat) := (T.map fun f => blank f i).sum
def faults (T : List Row) (e : Nat × Nat) :=
  (T.map fun f => blank f e.1 * blank f e.2).sum

theorem swapSum {α β : Type} (U : List α) (T : List β) (p : α → β → Nat) :
    (U.map fun i => (T.map (p i)).sum).sum =
    (T.map fun f => (U.map fun i => p i f).sum).sum := by
  induction U with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    induction T with
    | nil => rfl
    | cons x l ih => rw [List.map_cons,List.sum_cons,Nat.zero_add];exact ih
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    clear ih
    induction T with
    | nil => simp
    | cons x t ht => simp only [List.map_cons,List.sum_cons];omega

theorem total (T : List Row) (valid : ∀ f ∈ T, legal E214 f) :
    12*T.length ≤ (vlist.map (count T)).sum + (elist.map (faults T)).sum := by
  unfold count faults
  rw [swapSum vlist T (fun i f => blank f i),
    swapSum elist T (fun e f => blank f e.1*blank f e.2)]
  induction T with
  | nil => simp
  | cons t l ih =>
    have hh := weight (valid t (by simp))
    change 12 ≤ (vlist.map fun i => blank t i).sum + (elist.map fun i => blank t i.1 * blank t i.2).sum at hh
    have u := ih (fun f hf => valid f (by simp [hf]))
    simp only [List.map_cons,List.length_cons,List.sum_cons]
    omega

theorem cap {α : Type} (U : List α) (p : α → Nat) (d : Nat) (h : ∀ i ∈ U, p i ≤ d) :
    (U.map p).sum ≤ U.length*d := by
  induction U with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := ih (fun x hx => h x (by simp [hx]))
    have := h i (by simp)
    omega

/-- Every uniform table with residual mass 1/3 per vertex.
    No symmetry in the two other colors is needed for the lower bound. -/
theorem rate (T : List Row) (d : Nat) (valid : ∀ f ∈ T, legal E214 f)
    (fair : ∀ i ∈ V214, 3 * count T i = T.length)
    (maxedge : ∀ e ∈ E214, faults T (e.1,e.2.1) ≤ d) : T.length ≤ 30*d := by
  have idx : ∀ i ∈ vlist, i ∈ V214 := by decide +kernel
  have ei : ∀ p ∈ elist, ∃ e ∈ E214, (e.1,e.2.1) = p := by decide +kernel
  have h := total T valid
  have u := cap vlist (count T) (T.length/3) (fun i hi => by have := fair i (idx i hi);omega)
  have v := cap elist (faults T) d (by
    intro p hp;obtain ⟨e,he,rfl⟩ := ei p hp; exact maxedge e he)
  rw [show vlist.length = 34 by rfl] at u
  rw [show elist.length = 20 by rfl] at v
  omega

theorem rateFull (T : List Row) (d : Nat) (valid : ∀ f ∈ T, legal E771 f)
    (fair : ∀ i ∈ V771, 3 * count T i = T.length)
    (maxedge : ∀ e ∈ E771, faults T (e.1,e.2.1) ≤ d) : T.length ≤ 30*d := by
  have si : ∀ i ∈ V214, i ∈ V771 := by decide +kernel
  have se : ∀ e ∈ E214, e ∈ E771 := by decide +kernel
  exact rate T d (fun f hf e he => valid f hf e (se e he)) (fun i hi => fair i (si i hi))
    (fun e he => maxedge e (se e he))
end Balance209
end

-- source Upper209
section
namespace Balance209
open Boxes209
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
set_option synthInstance.maxSize 16384
set_option Elab.async false

def packed : List Nat := [1748159077753035,
  3808890358269849,
  2051666978623347,
  3805974518993898,
  3503091724277064,
  4533725257756521,
  3805246169008053,
  4636433826879558,
  3507201869892027,
  2058634078188522,
  1753276657316051,
  1650981761397101,
  4636371222301124,
  3683185517375192,
  106757400942182,
  2054295831407339,
  1749957628167263,
  4550548291405517,
  3504819566202692,
  1696695723481487,
  854024397908738,
  3502068623460887,
  1029223595804567,
  1936866242925680,
  1022822623319000,
  1750122049635887,
  3809033313186749,
  4686165300535781,
  3622243610666408,
  1860644774560985]
def entry (a i : Nat) : Fin 3 := ⟨a / 3^i % 3,Nat.mod_lt _ (by decide)⟩
def swap (c : Fin 3) : Fin 3 := if c = 0 then 0 else if c = 1 then 2 else 1
def flip (r : Row) : Row := fun i => swap (r i)
def seed : List Row := packed.map entry
def tab : List Row := seed ++ seed.map flip

theorem symmetric : tab.map flip = seed.map flip ++ seed := by
  have twice : flip ∘ flip = id := by
    funext r i
    exact (show ∀ c, swap (swap c) = c by decide) (r i)
  rw [tab,List.map_append,List.map_map,twice,List.map_id]

theorem size : tab.length = 60 := by decide +kernel

theorem tableLegal : ∀ f ∈ tab, legal E771 f := by
  unfold legal
  decide +kernel
theorem tableFair : ∀ i ∈ V771, 3 * count tab i = tab.length := by decide +kernel
theorem tableEdge : ∀ e ∈ E771, faults tab (e.1,e.2.1) ≤ 2 := by decide +kernel

theorem tableCore : (∀ f ∈ tab, legal E214 f) ∧ (∀ i ∈ V214, 3 * count tab i = tab.length) ∧
    ∀ e ∈ E214, faults tab (e.1,e.2.1) ≤ 2 := by
  have si : ∀ i ∈ V214, i ∈ V771 := by decide +kernel
  have se : ∀ e ∈ E214, e ∈ E771 := by decide +kernel
  exact ⟨fun f hf e he => tableLegal f hf e (se e he),
    fun i hi => tableFair i (si i hi), fun e he => tableEdge e (se e he)⟩

theorem tight : ∃ e ∈ E214, faults tab (e.1,e.2.1) = 2 := by
  apply Classical.byContradiction
  intro h
  have hh : ∀ e ∈ E214, faults tab (e.1,e.2.1) ≤ 1 := by
    intro e he
    have ne : faults tab (e.1,e.2.1) ≠ 2 := fun eq => h ⟨e,he,eq⟩
    have := tableCore.2.2 e he; omega
  have := rate tab 1 tableCore.1 tableCore.2.1 hh
  rw [size] at this;omega
end Balance209
end

#check Boxes209.unsat771
#check Boxes209.unsat214
#check Balance209.rateFull
#check Balance209.tableFair
#print axioms Boxes209.impossible
#print axioms Boxes209.identical771
#print axioms Boxes209.identical214
#print axioms Boxes209.size771
#print axioms Boxes209.size214
#print axioms Boxes209.unsat771
#print axioms Boxes209.unsat214
#print axioms Balance209.localBound
#print axioms Balance209.weight
#print axioms Balance209.rate
#print axioms Balance209.rateFull
#print axioms Balance209.symmetric
#print axioms Balance209.size
#print axioms Balance209.tableLegal
#print axioms Balance209.tableFair
#print axioms Balance209.tableEdge
#print axioms Balance209.tableCore
#print axioms Balance209.tight
