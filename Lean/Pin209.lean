import Base209

/-! Removing two adjacent pins. A pair of affine substitutions replaces
homogeneous-component bookkeeping. Only the current predecessor is shifted. -/
open MvPolynomial PEqualNP.ProofComplexity
noncomputable section
namespace Research209.Pin
variable {V : Type} (a b : V) (α β : K)

def z : P V := X b-X a
def side (i : V) : P V := C (β-α) * (X i-X a)
def pos (i : V) : P V := C α + side a α β i
def neg (i : V) : P V := C α - side a α β i
def T (p : P V) := (1+z a b)*aeval (pos a α β) p + (1-z a b)*aeval (neg a α β) p
def U (p : P V) := (1+z a b)*aeval (pos a α β) p - (1-z a b)*aeval (neg a α β) p

lemma sd (i : V) : (side a α β i).totalDegree ≤ 1 :=
  (totalDegree_mul ..).trans (by rw [totalDegree_C,zero_add]; exact subdeg ..)
lemma pd (i : V) : (pos a α β i).totalDegree ≤ 1 :=
  (totalDegree_add ..).trans (max_le (by simp) (sd ..))
lemma nd (i : V) : (neg a α β i).totalDegree ≤ 1 :=
  (totalDegree_sub ..).trans (max_le (by simp) (sd ..))

lemma degT (p : P V) : (T a b α β p).totalDegree ≤ p.totalDegree+1 := by
  have h₁ : (1+z a b).totalDegree ≤ 1 :=
    (totalDegree_add ..).trans (max_le (by simp) (subdeg b a))
  have h₂ : (1-z a b).totalDegree ≤ 1 :=
    (totalDegree_sub ..).trans (max_le (by simp) (subdeg b a))
  rw [Nat.add_comm]
  exact (totalDegree_add ..).trans (max_le
    ((totalDegree_mul ..).trans (Nat.add_le_add h₁ (affineDeg _ (pd a α β) p)))
    ((totalDegree_mul ..).trans (Nat.add_le_add h₂ (affineDeg _ (nd a α β) p))))

lemma mo (i : V) (p : P V) :
    T a b α β (X i*p) = C α * T a b α β p + side a α β i * U a b α β p := by
  unfold T U; rw [map_mul,map_mul,aeval_X,aeval_X]; unfold pos neg; ring

lemma flip (p : P V) :
    U a b α β p = z a b * T a b α β p -
      (aeval (pos a α β) p - aeval (neg a α β) p)*(z a b^2-1) := by
  unfold U T; ring

lemma cube (u : K) : (C u : P V)^3 = C u := by
  rw [← map_pow, (show ∀ t : K, t^3 = t by decide) u]

lemma cubeSum (x y : P V) : (x+y)^3 = x^3+y^3 := by
  linear_combination (x*y*(x+y))*(three (V:=V))

lemma fieldMap (i : V) :
    T a b α β (X i^3-X i) =
      z a b * (C (β-α)*((X i-X a)^3-(X i-X a))) +
      z a b * (C (β-α)*((X i-X a)^3-(X i-X a))) := by
  unfold T
  simp only [map_sub,map_pow,aeval_X,pos,neg,side]
  let t : P V := (C β - C α) * (X i - X a)
  have c1 : (C α - t)^3 = (C α)^3 - t^3 := by
    rw [sub_eq_add_neg,cubeSum]; ring
  have c2 : (C β-C α : P V)^3 = C β-C α := by rw [← map_sub,cube]
  rw [cubeSum (C α) t,c1]
  unfold t
  rw [mul_pow,c2,cube]
  ring

lemma edgeMap (ne : α ≠ β) (i j : V) :
    T a b α β ((X i-X j)^2-1) = ((X i-X j)^2-1)+((X i-X j)^2-1) := by
  have e : (C (β-α) : P V)^2 = 1 := by
    rw [← map_pow,(show ∀ s t : K, s ≠ t → (t-s)^2 = 1 by decide) α β ne,map_one]
  unfold T
  simp only [map_sub,map_pow,aeval_X,map_one]
  have p : pos a α β i-pos a α β j = C (β-α)*(X i-X j) := by unfold pos side; ring
  have n : neg a α β i-neg a α β j = -(C (β-α)*(X i-X j)) := by unfold neg side; ring
  rw [p,n,neg_sq,mul_pow,e]; ring

lemma pinA : T a b α β (X a-C α) = 0 := by
  simp [T,pos,neg,side]

lemma pinB : T a b α β (X b-C β) = C (β-α)*(z a b^2-1)+C (β-α)*(z a b^2-1) := by
  simp only [T,map_sub,aeval_X,aeval_C,pos,neg,side,z]
  rw [show algebraMap K (P V) β = C β by rfl]; ring

variable {G : SimpleGraph V} {D : ℕ}
def pinned (G : SimpleGraph V) := color3System G ∪ {X a-C α, X b-C β}

lemma transform (e : G.Adj a b) (ne : α ≠ β) {p : P V}
    (h : PC3Derivable (pinned a b α β G) D p) :
    PC3Derivable (color3System G) (D+1) (T a b α β p) := by
  induction h with
  | @ax p hp bd =>
    rcases hp with (⟨i,rfl⟩ | ⟨i,j,ij,rfl⟩) | (rfl | h)
    · have t := totalDegree_add (X i^3-X i : P V) (X i)
      rw [sub_add_cancel,totalDegree_X_pow,totalDegree_X] at t
      have lo : 3 ≤ D := by omega
      have q := cmul (β-α) (diffD G i a (show 3 ≤ D+1 by omega))
      have s : ((X i-X a)^3-(X i-X a) : P V).totalDegree ≤ 3 :=
        (totalDegree_sub ..).trans (max_le ((totalDegree_pow ..).trans
          (by have := subdeg i a; omega)) ((subdeg i a).trans (by decide)))
      have w := times q (z a b) (by
        have h1 : (z a b).totalDegree ≤ 1 := subdeg b a
        have h2 : (C (β-α)*((X i-X a)^3-(X i-X a)) : P V).totalDegree ≤ 3 :=
          (totalDegree_mul ..).trans (by rw [totalDegree_C,zero_add]; exact s)
        omega)
      rw [fieldMap]; exact w.add w
    · rw [edgeMap a b α β ne]
      have u : PC3Derivable (color3System G) (D+1) ((X i-X j)^2-1) :=
        .ax (Or.inr ⟨i,j,ij,rfl⟩) (by omega)
      exact u.add u
    · rw [pinA]; exact .zero
    · change p = X b-C β at h; subst p
      have t := totalDegree_add (X b-C β : P V) (C β)
      rw [sub_add_cancel,totalDegree_X,totalDegree_C] at t
      have w := cmul (β-α) (edgeD G e.symm (show 2 ≤ D+1 by omega))
      rw [pinB]; exact w.add w
  | zero => simp only [T,map_zero,mul_zero,add_zero]; exact .zero
  | @add p q _ _ hp hq =>
    rw [show T a b α β (p+q) = T a b α β p + T a b α β q by
      unfold T; rw [map_add,map_add];ring]
    exact hp.add hq
  | @smul c p _ ih =>
    rw [show T a b α β (c • p) = c • T a b α β p by
      simp only [T,map_smul,mul_smul_comm,smul_add]]
    exact ih.smul c
  | @mulX i p _ bd ih =>
    by_cases h0 : p = 0
    · simp only [h0,mul_zero] at ih ⊢; exact ih
    have lt := deg_of_mulX i h0
    have z1 : (z a b).totalDegree ≤ 1 := subdeg b a
    have hq : PC3Derivable (color3System G) (D+1) (U a b α β p) := by
      rw [flip]
      apply minus
      · exact times ih _ (by have := degT a b α β p; omega)
      · apply times (edgeD G e.symm (show 2 ≤ D+1 by omega))
        have s : (aeval (pos a α β) p - aeval (neg a α β) p).totalDegree ≤ p.totalDegree :=
          (totalDegree_sub ..).trans (max_le (affineDeg _ (pd a α β) _) (affineDeg _ (nd a α β) _))
        have t : (z a b^2-1).totalDegree ≤ 2 :=
          (totalDegree_sub ..).trans (max_le ((totalDegree_pow ..).trans (by omega)) (by simp))
        change (aeval (pos a α β) p - aeval (neg a α β) p).totalDegree + (z a b^2-1).totalDegree ≤ D+1
        omega
    have du : (U a b α β p).totalDegree ≤ 1+p.totalDegree :=
      (totalDegree_sub ..).trans (max_le
        ((totalDegree_mul ..).trans (Nat.add_le_add
          ((totalDegree_add ..).trans (max_le (by simp) z1)) (affineDeg _ (pd a α β) p)))
        ((totalDegree_mul ..).trans (Nat.add_le_add
          ((totalDegree_sub ..).trans (max_le (by simp) z1)) (affineDeg _ (nd a α β) p))))
    rw [mo]; exact (cmul α ih).add (times hq _ (by have := sd a α β i; omega))

end Research209.Pin
open Research209 Research209.Pin
theorem PEqualNP.Outside.L_pcx_762 :
    ∀ (V : Type) (G : SimpleGraph V) (a b : V) (α β : ZMod 3) (D : ℕ), G.Adj a b → α ≠ β →
      PC3Refutable (color3System G ∪ {X a-C α,X b-C β}) D →
      PC3Refutable (color3System G) (D+1) := by
  intro V G a b α β D e ne h
  have w := transform a b α β e ne h
  rw [show T a b α β 1 = 1+1 by unfold T; rw [map_one,map_one];ring] at w
  have r := w.add w
  rw [show (1+1 : P V)+(1+1) = 1 by linear_combination (three (V:=V))] at r
  exact r
end
