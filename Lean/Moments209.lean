import Base209
import Mathlib.Algebra.Field.ZMod

/-! Moment extension and the dual of strict, dynamic polynomial calculus. -/
open MvPolynomial PEqualNP.ProofComplexity
noncomputable section
namespace Research209
variable {V : Type}
abbrev Test (V : Type) := P V →ₗ[K] K

def space (F : Set (P V)) (D : ℕ) : Submodule K (P V) where
  carrier := {p | PC3Derivable F D p}
  zero_mem' := .zero
  add_mem' ha hb := PC3Derivable.add ha hb
  smul_mem' c _ ha := PC3Derivable.smul c ha

def cut (V : Type) (d : ℕ) : Submodule K (P V) where
  carrier := {p | p.totalDegree ≤ d}
  zero_mem' := by simp
  add_mem' {a b} ha hb := (totalDegree_add a b).trans (max_le ha hb)
  smul_mem' c a ha := (totalDegree_smul_le c a).trans ha

def Kills (F : Set (P V)) (D : ℕ) (L : Test V) :=
  ∀ p, PC3Derivable F D p → L p = 0

/-- Finite or infinite ambient space. The input functional is only used on U.
    Separate one nonzero value, then recover every other value by linearity. -/
theorem glue (E U : Submodule K (P V)) (L : Test V) :
    (∃ T : Test V, (∀ p ∈ E, T p = 0) ∧ (∀ p ∈ U, T p = L p)) ↔
    (∀ p ∈ E, p ∈ U → L p = 0) := by
  constructor
  · rintro ⟨T,h,g⟩ p hp hu; rw [← g p hu]; exact h p hp
  intro h
  by_cases z : ∀ p ∈ U, L p = 0
  · exact ⟨0,fun _ _ => rfl,fun p hp => (z p hp).symm⟩
  push Not at z
  obtain ⟨a,ha,na⟩ := z
  let W := E ⊔ (U ⊓ LinearMap.ker L)
  have out : a ∉ W := by
    intro hw
    obtain ⟨e,he,u,hu,rfl⟩ := Submodule.mem_sup.mp hw
    have hU : e ∈ U := by simpa using U.sub_mem ha hu.1
    apply na
    rw [map_add, h e he hU, (show L u = 0 from hu.2), zero_add]
  obtain ⟨T,ht,ta⟩ := LinearMap.exists_extend_of_notMem (K := K) (V := P V) (p := W) (v := a) (0 : W →ₗ[K] K) out (L a)
  have vanish (p) (hp : p ∈ W) : T p = 0 := DFunLike.congr_fun ht ⟨p,hp⟩
  refine ⟨T,fun p hp => vanish p (Submodule.mem_sup_left hp),?_⟩
  intro p hp
  have hw : (L a) • p - (L p) • a ∈ W :=
    Submodule.mem_sup_right ⟨U.sub_mem (U.smul_mem _ hp) (U.smul_mem _ ha), by
      change L ((L a) • p - (L p) • a) = 0
      rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]⟩
  have e := vanish _ hw
  rw [map_sub,map_smul,map_smul,ta,smul_eq_mul,smul_eq_mul,sub_eq_zero] at e
  exact mul_left_cancel₀ na (e.trans (mul_comm _ _))

/-- Exact obstruction to extending prescribed moments through order d into a
    test vanishing on every row of a strict degree-D derivation. -/
theorem extension_iff (F : Set (P V)) (D d : ℕ) (L : Test V) :
    (∃ T : Test V, Kills F D T ∧ ∀ p, p.totalDegree ≤ d → T p = L p) ↔
    (∀ p, PC3Derivable F D p → p.totalDegree ≤ d → L p = 0) :=
  glue (space F D) (cut V d) L

theorem all_extend_iff (F : Set (P V)) (D d : ℕ) :
    (∀ L : Test V, Kills F d L →
      ∃ T : Test V, Kills F D T ∧ ∀ p, p.totalDegree ≤ d → T p = L p) ↔
    (∀ p, PC3Derivable F D p → p.totalDegree ≤ d → PC3Derivable F d p) := by
  constructor
  · intro ext p hp hd
    by_contra h
    obtain ⟨L,ne,van⟩ := Submodule.exists_le_ker_of_notMem (K := K) (V := P V) (p := space F d) (v := p) (show p ∉ space F d from h)
    exact ne ((extension_iff F D d L).mp (ext L (fun _ hx => van hx)) p hp hd)
  · intro c L h; exact (extension_iff F D d L).mpr fun p hp hd => h p (c p hp hd)

def Stable (F : Set (P V)) (D : ℕ) (A : Set (Test V)) : Prop :=
  (∀ L ∈ A, ∀ p ∈ F, p.totalDegree ≤ D → L p = 0) ∧
  (∀ L ∈ A, ∀ i : V, ∃ M ∈ A, ∀ p : P V, p.totalDegree < D → M p = L (X i * p))

theorem largestStable (F : Set (P V)) (D : ℕ) : Stable F D {L | Kills F D L} := by
  refine ⟨fun _ h p hp hd => h p (.ax hp hd), ?_⟩
  intro L h i
  by_cases hD : D = 0
  · exact ⟨L,h,fun _ hd => by omega⟩
  let A : Test V := L.comp (LinearMap.mulLeft K (X i))
  obtain ⟨M,u,v⟩ := (extension_iff F D (D-1) A).mpr (by
    intro p hp hd
    exact h _ (hp.mulX i ((totalDegree_mul ..).trans (by rw [totalDegree_X]; omega))))
  exact ⟨M,u,fun p hp => v p (by omega)⟩

theorem stable_sound {F : Set (P V)} {D : ℕ} {A : Set (Test V)}
    (a : Stable F D A) {p : P V} (h : PC3Derivable F D p) : ∀ L ∈ A, L p = 0 := by
  induction h with
  | ax hp hd => exact fun L hL => a.1 L hL _ hp hd
  | zero => exact fun _ _ => map_zero _
  | add _ _ u v => intro L hL; rw [map_add,u L hL,v L hL,add_zero]
  | smul c _ u => intro L hL; rw [map_smul,u L hL,smul_zero]
  | @mulX i p _ bd ih =>
    intro L hL
    by_cases z : p = 0
    · simp [z]
    obtain ⟨M,hM,g⟩ := a.2 L hL i
    have t := deg_of_mulX i z
    rw [← g p (by omega)]
    exact ih M hM

theorem stable_iff (F : Set (P V)) (D : ℕ) :
    (¬ PC3Refutable F D) ↔
    ∃ A : Set (Test V), Stable F D A ∧ ∃ L ∈ A, L 1 = 1 := by
  constructor
  · intro hn
    obtain ⟨L,h,hl⟩ := LinearMap.exists_extend_of_notMem (K := K) (V := P V) (p := space F D) (v := (1 : P V)) (V' := K)
      (0 : (space F D) →ₗ[K] K) (show (1 : P V) ∉ space F D from hn) 1
    exact ⟨_,largestStable F D,L,fun p hp => DFunLike.congr_fun h ⟨p,hp⟩,hl⟩
  · rintro ⟨A,a,L,hL,u⟩ p
    exact one_ne_zero (u.symm.trans (stable_sound a p L hL))
end Research209
end
