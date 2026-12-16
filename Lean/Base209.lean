import PEqualNP.Defs.ProofComplexityPC3
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Strict PC3. All auxiliary operations here are derived from the five rules. -/
open MvPolynomial PEqualNP.ProofComplexity
noncomputable section
namespace Research209
abbrev K := ZMod 3
abbrev P (V : Type) := MvPolynomial V K
variable {V : Type} {F : Set (P V)} {D : ℕ} {f g : P V}

lemma three : (3 : P V) = 0 := by
  simpa only [map_ofNat, map_zero] using congrArg (C : K →+* P V) (show (3 : K) = 0 by decide)

lemma minus (h : PC3Derivable F D f) (j : PC3Derivable F D g) :
    PC3Derivable F D (f-g) := by
  simpa [sub_eq_add_neg] using h.add (j.smul (-1))

lemma cmul (c : K) (h : PC3Derivable F D f) :
    PC3Derivable F D (C c * f) := by simpa only [C_mul'] using h.smul c

lemma subdeg (i j : V) : (X i - X j : P V).totalDegree ≤ 1 :=
  (totalDegree_sub ..).trans (by simp)

lemma deg_of_mulX (i : V) (hf : f ≠ 0) :
    f.totalDegree + 1 ≤ (X i * f).totalDegree := by
  rw [totalDegree_eq f]
  have ne : f.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by simpa using hf)
  obtain ⟨s,hs,hsup⟩ := Finset.exists_mem_eq_sup f.support ne
    (fun m => (Finsupp.toMultiset m).card)
  rw [hsup]
  have hx : Finsupp.single i 1 + s ∈ (X i * f).support := by
    rw [MvPolynomial.mem_support_iff, coeff_X_mul]
    exact MvPolynomial.mem_support_iff.mp hs
  have ht : (Finsupp.single i 1 + s).toMultiset.card ≤ (X i * f).totalDegree := by
    rw [totalDegree_eq]
    exact Finset.le_sup (f := fun m => (Finsupp.toMultiset m).card) hx
  simpa only [Finsupp.toMultiset_add, Finsupp.toMultiset_single, one_nsmul,
    Multiset.card_add, Multiset.card_singleton, Nat.add_comm] using ht

/-- Induction through actual support, avoiding a hidden degree increase at a cancellation. -/
lemma support_sum (R : P V → Prop) (hz : R 0)
    (plus : ∀ a b, R a → R b → R (a+b)) (p : P V)
    (mo : ∀ a : P V, a.totalDegree ≤ p.totalDegree →
       (∃ m c, a = monomial m c) → R a) : R p := by
  suffices h : R (∑ m ∈ p.support, monomial m (p.coeff m)) by
    rwa [← p.as_sum] at h
  refine Finset.sum_induction _ _ plus hz ?_
  intro m hm
  refine mo _ ?_ ⟨m,_,rfl⟩
  rw [totalDegree_monomial _ (MvPolynomial.mem_support_iff.mp hm)]
  exact le_totalDegree hm

/-- Multiplication by an arbitrary polynomial with an explicit degree budget. -/
theorem times (h : PC3Derivable F D f) (q : P V)
    (bd : q.totalDegree + f.totalDegree ≤ D) : PC3Derivable F D (q*f) := by
  apply support_sum (fun t => PC3Derivable F D (t*f)) (by simp; exact .zero)
    (by intro a b ha hb; rw [add_mul]; exact ha.add hb) q
  rintro a ha ⟨m,c,rfl⟩
  have hm : ∀ t b, (monomial t b : P V).totalDegree + f.totalDegree ≤ D →
      PC3Derivable F D (monomial t b * f) := by
    apply induction_on_monomial (motive := fun x : P V => x.totalDegree + f.totalDegree ≤ D →
      PC3Derivable F D (x*f))
    · intro b _; exact cmul b h
    · intro p i ih hb
      by_cases hp : p = 0
      · rw [hp,zero_mul,zero_mul]; exact .zero
      rw [mul_comm p] at hb ⊢
      rw [mul_assoc]
      have hi := deg_of_mulX i hp
      apply (ih (by omega)).mulX
      exact (totalDegree_mul ..).trans (by rw [totalDegree_X]; have := totalDegree_mul p f; omega)
  exact hm _ _ (by omega)

lemma affineDeg (v : V → P V) (hv : ∀ i, (v i).totalDegree ≤ 1) (p : P V) :
    (aeval v p).totalDegree ≤ p.totalDegree := by
  apply support_sum (fun t => (aeval v t).totalDegree ≤ p.totalDegree)
    (by simp) (by
      intro a b ha hb; rw [map_add]; exact (totalDegree_add ..).trans (max_le ha hb)) p
  rintro a ha ⟨m,c,rfl⟩
  refine le_trans ?_ ha
  apply induction_on_monomial (motive := fun t : P V => (aeval v t).totalDegree ≤ t.totalDegree)
  · intro b; simp
  · intro t i ih
    by_cases ht : t = 0
    · simp [ht]
    rw [mul_comm t,map_mul,aeval_X]
    exact (totalDegree_mul ..).trans (by have := hv i; have := deg_of_mulX i ht; omega)

lemma edgeD (G : SimpleGraph V) {u v : V} (e : G.Adj u v) (hd : 2 ≤ D) :
    PC3Derivable (color3System G) D ((X u - X v)^2-1) :=
  .ax (Or.inr ⟨u,v,e,rfl⟩) ((totalDegree_sub ..).trans
    (max_le ((totalDegree_pow ..).trans (by have := subdeg u v; omega)) (by simp)))

lemma fieldD (G : SimpleGraph V) (i : V) (hd : 3 ≤ D) :
    PC3Derivable (color3System G) D (X i^3-X i) :=
  .ax (Or.inl ⟨i,rfl⟩) ((totalDegree_sub ..).trans (by simp; omega))

lemma diffD (G : SimpleGraph V) (i j : V) (hd : 3 ≤ D) :
    PC3Derivable (color3System G) D ((X i-X j)^3-(X i-X j)) := by
  have eq : ((X i-X j)^3-(X i-X j) : P V) = (X i^3-X i)-(X j^3-X j) := by
    linear_combination (-X i * X j * (X i - X j)) * (three (V:=V))
  rw [eq]; exact minus (fieldD G i hd) (fieldD G j hd)

end Research209
end
