import Bridge211

/-! Section 212. Exact single-step test for extension of all lower moments,
    and finite certificates giving a degree filtration. -/
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column Sect210 Sect211
noncomputable section
namespace Sect212
set_option maxHeartbeats 1200000
variable {V : Type} {F : Set (P V)} {d D : ℕ} {p : P V}

/-- One simultaneous multiplication layer. Crucially, the argument of 'timesX'
    must already be available at budget d, with no use of the new layer. -/
inductive Sweep (F : Set (P V)) (d : ℕ) : P V → Prop where
  | old {p : P V} : Dv F d p → Sweep F d p
  | input {p : P V} : p ∈ F → p.totalDegree ≤ d+1 → Sweep F d p
  | timesX (i : V) {p : P V} : Dv F d p → (X i*p).totalDegree ≤ d+1 → Sweep F d (X i*p)
  | sum {p q : P V} : Sweep F d p → Sweep F d q → Sweep F d (p+q)
  | scale (a : K) {p : P V} : Sweep F d p → Sweep F d (a • p)

lemma raiseBudget (h : Dv F d p) (le : d ≤ D) : Dv F D p := by
  induction h with
  | ax m t => exact .ax m (t.trans le)
  | zero => exact .zero
  | add _ _ a b => exact a.add b
  | smul r _ a => exact a.smul r
  | mulX i _ t a => exact a.mulX i (t.trans le)

lemma swept (h : Sweep F d p) : Dv F (d+1) p := by
  induction h with
  | old a => exact raiseBudget a (by omega)
  | input m t => exact .ax m t
  | timesX i a t => exact (raiseBudget a (Nat.le_succ d)).mulX i t
  | sum _ _ a b => exact a.add b
  | scale r _ a => exact a.smul r

def FlatStep (F : Set (P V)) (d : ℕ) : Prop :=
  ∀ p, Sweep F d p → p.totalDegree ≤ d → Dv F d p

theorem sweepClosed (h : FlatStep F d) (g : Dv F (d+1) p) : Sweep F d p := by
  induction g with
  | ax m t => exact .input m t
  | zero => exact .old .zero
  | add _ _ a b => exact .sum a b
  | smul r _ a => exact .scale r a
  | @mulX i q _ t ih =>
    by_cases z : q=0
    · rw [z,mul_zero];exact .old .zero
    have u := deg_of_mulX i z
    exact .timesX i (h q ih (by omega)) t

/-- Failure to extend *some* test can be witnessed by one multiplication layer.
    This does not replace the test-specific obstruction by a single layer. -/
theorem sweepIff (F : Set (P V)) (d : ℕ) :
    (∀ L : Test V, Kills F d L → ∃ T : Test V, Kills F (d+1) T ∧
        ∀ p : P V, p.totalDegree ≤ d → T p=L p) ↔ FlatStep F d := by
  rw [all_extend_iff]
  exact ⟨fun a p b c => a p (swept b) c,fun a p b c => a p (sweepClosed a b) c⟩

theorem flatLower (h : FlatStep F d) (n : ¬ PC3Refutable F d) :
    ¬ PC3Refutable F (d+1) :=
  fun u => n (h 1 (sweepClosed h u) (by simp))

theorem diagonalFlat (r : ℕ) (hr : 1 ≤ r)
    (h : FlatStep (color3System (genMycielski (2*r+1) r)) r)
    (n : ¬ PC3Refutable (color3System (genMycielski (2*r+1) r)) r) :
    ¬ PC3Refutable (color3System (genMycielski (2*r+1) r)) (r+1) ∧
    PC3Refutable (color3System (genMycielski (2*r+1) r)) (r+2) :=
  ⟨flatLower h n,allLayers _ _ (by omega) (by omega) hr⟩

/-- A machine-independent interface for certificates in a filtered row space.
    All finite checks (inclusion, overlap cancellation and ranks) are separate. -/
structure FilterRows (F : Set (P V)) (D : ℕ) (W : Submodule K (P V)) : Prop where
  inputs : ∀ q ∈ F, q.totalDegree ≤ D → q ∈ W
  times : ∀ (i : V) (q : P V), q ∈ W → (X i*q).totalDegree ≤ D → X i*q ∈ W
  low : ∀ (j : ℕ), j < D → ∀ q : P V, q ∈ W → q.totalDegree ≤ j → Dv F j q

lemma FilterRows.sound {W : Submodule K (P V)}
    (f : FilterRows F D W) (h : Dv F D p) : p ∈ W := by
  induction h with
  | ax a b => exact f.inputs _ a b
  | zero => exact W.zero_mem
  | add _ _ a b => exact W.add_mem a b
  | smul r _ a => exact W.smul_mem r a
  | mulX i _ b a => exact f.times i _ a b

theorem filteredExtension {W : Submodule K (P V)} (h : FilterRows F D W) (lt : d < D)
    {L : Test V} (l : Kills F d L) :
    ∃ T : Test V, Kills F D T ∧ ∀ p : P V, p.totalDegree ≤ d → T p=L p := by
  apply (extension_iff F D d L).mpr
  exact fun q g e => l q (h.low d lt q (h.sound g) e)

/-- Every test annihilating a degree-D row family also kills dynamic PC. -/
theorem filteredDual {W : Submodule K (P V)} (h : FilterRows F D W)
    {L : Test V} (l : ∀ q ∈ W, L q=0) : Kills F D L :=
  fun q g => l q (h.sound g)

#check sweepIff
#print axioms sweepIff
#check diagonalFlat
#print axioms diagonalFlat
#check filteredExtension
#print axioms filteredExtension
#check filteredDual
#print axioms filteredDual
end Sect212
end
