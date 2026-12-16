import Raise210
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column
noncomputable section
namespace Sect210
variable {V : Type} {A : Set (P V)} {d k n : ℕ} {f : ℕ → ℕ → P V}
set_option maxHeartbeats 270000

def below (R : ℕ → Set (P V)) (n : ℕ) : Submodule K (P V) :=
  Submodule.span K {p | ∃ i < n, p ∈ R i}

/-- Group monic rewrite rows, including all allowed monomial multiples, by
    increasing nonconstant leading monomial. The overlap hypothesis is the
    triangular conclusion supplied by bounded S-pair reduction. -/
structure Certificate (A : Set (P V)) (d : ℕ) where
  N : ℕ
  cut : ℕ
  le : cut ≤ N
  R : ℕ → Set (P V)
  obs : ℕ → Test V
  monic : ∀ j < N, ∀ p ∈ R j, obs j p = 1
  tri : ∀ j < N, ∀ i < j, ∀ p ∈ R i, obs j p = 0
  overlap : ∀ j < N, ∀ p ∈ R j, ∀ q ∈ R j, p-q ∈ below R j
  nonconstant : ∀ j < N, obs j 1 = 0
  degree : ∀ j < N, cut ≤ j → ∀ p : P V, p.totalDegree < d → obs j p = 0
  product : ∀ i j, j < cut → ∀ p ∈ R j, X i * p ∈ below R N
  inputs : ∀ p ∈ A, p.totalDegree ≤ d → p ∈ below R N

namespace Certificate
variable (c : Certificate A d)

lemma drop (n : ℕ) (hn : n < c.N) (p : P V) (hp : p ∈ below c.R (n+1))
    (z : c.obs n p = 0) : p ∈ below c.R n := by
  by_cases u : ∃ a, a ∈ c.R n
  · obtain ⟨a,ha⟩ := u
    suffices g : p - (c.obs n p) • a ∈ below c.R n by simpa [z] using g
    clear z
    induction hp using Submodule.span_induction with
    | mem x e =>
      obtain ⟨j,lt,h⟩ := e
      by_cases b : j=n
      · subst j; rw [c.monic _ hn x h,one_smul];exact c.overlap _ hn _ h _ ha
      · have l : j<n := by omega
        rw [c.tri _ hn _ l x h,zero_smul,sub_zero]
        exact Submodule.subset_span ⟨j,l,h⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add,add_smul,add_sub_add_comm];exact (below c.R n).add_mem hx hy
    | smul r x _ hx =>
      rw [map_smul,smul_assoc r (c.obs n x) a]
      simpa only [smul_sub] using (below c.R n).smul_mem r hx
  · unfold below at hp ⊢
    refine Submodule.span_mono ?_ hp
    rintro x ⟨j,hj,b⟩
    refine ⟨j,?_,b⟩
    by_contra e
    have : j=n := by omega
    subst j;exact u ⟨x,b⟩

lemma descend (m n : ℕ) (hm : m ≤ n) (hn : n ≤ c.N)
    (p : P V) (hp : p ∈ below c.R n) (z : ∀ j < n, m ≤ j → c.obs j p = 0) :
    p ∈ below c.R m := by
  induction n with
  | zero => rwa [show m=0 by omega]
  | succ n ih =>
    by_cases l : m=n+1
    · rwa [l]
    exact ih (by omega) (by omega) (c.drop n (by omega) _ hp (z n (by omega) (by omega)))
      (fun j hj => z j (by omega))

lemma closed (i : V) (p : P V) (e : p ∈ below c.R c.N) (b : (X i*p).totalDegree ≤ d) :
    X i*p ∈ below c.R c.N := by
  by_cases z : p=0
  · simp [z]
  have deg : p.totalDegree < d := (deg_of_mulX i z).trans b
  have low := c.descend c.cut c.N c.le le_rfl p e (fun j h l => c.degree _ h l _ deg)
  clear e b z deg
  induction low using Submodule.span_induction with
  | mem x a =>
    obtain ⟨j,hj,t⟩ := a
    exact c.product _ _ hj x t
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add];exact (below c.R c.N).add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm];exact (below c.R c.N).smul_mem r hx

theorem sound (cert : Certificate A d) : ¬PC3Refutable A d := by
  have inside (p : P V) (h : Dv A d p) : p ∈ below cert.R cert.N := by
    induction h with
    | ax hp hd => exact cert.inputs _ hp hd
    | zero => exact (below cert.R cert.N).zero_mem
    | add _ _ e f => exact (below cert.R cert.N).add_mem e f
    | smul r _ e => exact (below cert.R cert.N).smul_mem r e
    | mulX i _ b h => exact cert.closed i _ h b
  intro bad
  have q := cert.descend 0 cert.N (by omega) le_rfl 1 (inside 1 bad)
    (fun j h _ => cert.nonconstant _ h)
  have z : (1 : P V) = 0 := by
    simp [below] at q
  exact one_ne_zero z
end Certificate

lemma affineCross {U : Type} (v : V → P U) (hv : ∀ i, (v i).totalDegree ≤ 1) (p : P V) :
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

/-- Set any selected variables to zero, and rename the rest. -/
theorem specialize {U : Type} (x : V → P U) (hx : ∀ i, x i = 0 ∨ ∃ j, x i = X j)
    {p : P V} (h : Dv A d p) : Dv (aeval x '' A) d (aeval x p) := by
  have low (i) : Low (x i) := by
    rcases hx i with e|⟨j,e⟩ <;> unfold Low <;> simp [e]
  induction h with
  | ax e z => exact .ax ⟨_,e,rfl⟩ ((affineCross x low _).trans z)
  | zero => rw [map_zero];exact .zero
  | add _ _ u v => rw [map_add];exact u.add v
  | smul r _ u => rw [map_smul];exact u.smul r
  | @mulX i p _ h ih =>
    have limit := (affineCross x low _).trans h
    rw [map_mul,aeval_X] at limit ⊢
    rcases hx i with e | ⟨j,e⟩
    · rw [e,zero_mul];exact .zero
    · rw [e] at limit ⊢;exact ih.mulX _ limit

def pin (n : ℕ) (v : Fin (n+1)) : P (Fin n) :=
  if h : v.val<n then X ⟨v.val,h⟩ else 0
def pinned115 := aeval (pin 55) '' color3System (genMycielski 11 5)

theorem fromCertificate (c : Certificate pinned115 6) :
    ¬PC3Refutable (color3System (genMycielski 11 5)) 6 := by
  intro h
  have q := specialize (pin 55) (by intro i;unfold pin;split;exact Or.inr ⟨_,rfl⟩;exact Or.inl rfl) h
  rw [map_one] at q
  exact c.sound q

end Sect210
end
