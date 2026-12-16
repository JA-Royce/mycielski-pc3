import PairCNF207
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
