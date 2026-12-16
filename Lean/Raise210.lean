import Local210
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column
noncomputable section
namespace Sect210
variable {V : Type} {A : Set (P V)} {d k n : ℕ} {f : ℕ → ℕ → P V}
set_option maxHeartbeats 2300000

def shift (x : V) (A : Set (P V)) : Set (P V) := {p | ∃ q ∈ A, p=X x*q}
lemma injX (x : V) {p q : P V} (e : X x*p = X x*q) : p=q := by
  apply MvPolynomial.ext
  intro m
  rw [←coeff_X_mul m x p,←coeff_X_mul m x q,e]

lemma clear (x : V) {p : P V} (h : (X x*p).totalDegree ≤ d+1) : p.totalDegree ≤ d := by
  by_cases q : p=0
  · simp [q]
  · have := deg_of_mulX x q;omega

lemma scaleStep (x : V) {p : P V} (h : Dv A d p) :
    Dv (shift x A) (d+1) (X x*p) := by
  induction h with
  | ax e u => exact .ax ⟨_,e,rfl⟩ ((totalDegree_mul ..).trans (by rw [totalDegree_X];omega))
  | zero => rw [mul_zero];exact .zero
  | add _ _ e f => rw [mul_add]; exact e.add f
  | smul c _ e => rw [mul_smul_comm];exact e.smul c
  | @mulX i p _ hp ih =>
    rw [mul_left_comm]
    exact ih.mulX _ (by rw [mul_left_comm]; exact (totalDegree_mul ..).trans (by rw [totalDegree_X];omega))

lemma desc (x : V) {p : P V} (h : Dv (shift x A) (d+1) p) :
    ∃ q, Dv A d q ∧ p=X x*q := by
  induction h with
  | ax e u =>
    obtain ⟨q,b,rfl⟩ := e
    exact ⟨q,.ax b (clear x u),rfl⟩
  | zero => exact ⟨0,.zero,(mul_zero _).symm⟩
  | add _ _ e f =>
    obtain ⟨q,s,rfl⟩ := e
    obtain ⟨r,t,rfl⟩ := f
    exact ⟨_,s.add t,(mul_add ..).symm⟩
  | smul c _ e =>
    obtain ⟨q,s,rfl⟩ := e
    exact ⟨_,s.smul c,(mul_smul_comm ..).symm⟩
  | mulX i _ h e =>
    obtain ⟨q,s,rfl⟩ := e
    rw [mul_left_comm] at h
    exact ⟨_,s.mulX i (clear x h),mul_left_comm ..⟩

def shifts (x : V) (A : Set (P V)) : ℕ → Set (P V)
 | 0 => A
 | t+1 => shift x (shifts x A t)

theorem raiseIff (x : V) (A : Set (P V)) (d t : ℕ) (p : P V) :
    Dv (shifts x A t) (d+t) (X x^t*p) ↔ Dv A d p := by
  induction t with
  | zero => simp [shifts]
  | succ t ih =>
    rw [shifts,pow_succ',mul_assoc,←Nat.add_assoc,←ih]
    refine ⟨?_,scaleStep x⟩
    intro h
    obtain ⟨u,hu,eq⟩ := desc x h
    rwa [injX x eq]

theorem shiftDegree (x : V) (a : ℕ) (ha : ∀ p ∈ A, p.totalDegree ≤ a) (t : ℕ) :
    ∀ p ∈ shifts x A t, p.totalDegree ≤ a+t := by
  induction t with
  | zero => exact ha
  | succ t ih =>
    intro p hp
    obtain ⟨q,l,rfl⟩ := hp
    exact (totalDegree_mul ..).trans (by have := ih _ l;rw [totalDegree_X];omega)

def Normal (A : Set (P V)) (d : ℕ) (L : Test V) := Kills A d L ∧ L 1=1
def Extends (A : Set (P V)) (d D : ℕ) (L : Test V) :=
  ∃ T : Test V, Kills A D T ∧ ∀ p, p.totalDegree ≤ d → T p = L p
def Obstruct (A : Set (P V)) (d D : ℕ) :=
  ∃ L, Normal A d L ∧ ¬ Extends A d D L

lemma normalIff : (∃ L, Normal A d L) ↔ ¬PC3Refutable A d := by
  constructor
  · rintro ⟨l,h,g⟩ e;exact one_ne_zero (g.symm.trans (h 1 e))
  · intro e
    obtain ⟨_,s,l,b,h⟩ := (stable_iff _ _).mp e
    exact ⟨l,fun _ p => stable_sound s p _ b,h⟩

theorem obstructIff (A : Set (P V)) (d D : ℕ) :
    Obstruct A d D ↔ (¬ PC3Refutable A d) ∧
      ∃ p : P V, p.totalDegree ≤ d ∧ Dv A D p ∧ ¬Dv A d p := by
  constructor
  · rintro ⟨l,n,f⟩
    refine ⟨normalIff.mp ⟨l,n⟩,?_⟩
    by_contra h
    apply f
    apply (extension_iff A D d l).mpr
    exact fun p u v => n.1 _ (by by_contra b; exact h ⟨p,v,u,b⟩)
  · rintro ⟨e,p,low,high,out⟩
    obtain ⟨l,n⟩ := normalIff.mpr e
    obtain ⟨g,ne,u⟩ := Submodule.exists_le_ker_of_notMem (K:=K) (V:=P V)
      (p:=space A d) (v:=p) (show p ∉ space A d from out)
    have v : Kills A d g := fun _ b => u b
    have use (s : Test V) (ns : Normal A d s) (nz : s p ≠ 0) : Obstruct A d D :=
      ⟨s,ns,fun h => nz ((extension_iff A D d s).mp h _ high low)⟩
    by_cases z : l p = 0
    · apply use (g + (1-g 1) • l)
      · refine ⟨?_,?_⟩
        · intro q h; simp only [LinearMap.add_apply,LinearMap.smul_apply,v q h,n.1 q h,smul_zero,add_zero]
        · rw [LinearMap.add_apply,LinearMap.smul_apply,n.2,smul_eq_mul];ring
      · simpa only [LinearMap.add_apply,LinearMap.smul_apply,z,smul_zero,add_zero] using ne
    · exact use l n z

end Sect210
end
