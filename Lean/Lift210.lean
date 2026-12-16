import Transfer210
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column
noncomputable section
namespace Sect210
variable {V : Type} {A : Set (P V)} {d k n : ℕ} {f : ℕ → ℕ → P V}
set_option maxHeartbeats 2300000

variable {U : Type}

/-- The strict degree bound is preserved when variables are replaced by
    linear forms and each input has an actual derivation. -/
theorem realize {F₀ : Set (P U)} (x : U → P V) (hx : ∀ i, Low (x i))
    (source : ∀ p ∈ F₀, Dv A d (aeval x p)) {p : P U} (h : Dv F₀ d p) :
    Dv A d (aeval x p) := by
  induction h with
  | ax e _ => exact source _ e
  | zero => rw [map_zero];exact .zero
  | add _ _ u v => rw [map_add];exact u.add v
  | smul r _ u => rw [map_smul];exact u.smul r
  | @mulX i p _ h ih =>
    rw [map_mul,aeval_X]
    by_cases z : p=0
    · rw [z,map_zero,mul_zero];exact .zero
    · have l := deg_of_mulX i z
      have a := affineCross x hx p
      exact times ih _ ((Nat.add_le_add (hx i) a).trans (by omega))

def center (n : ℕ) (i : Fin n) : P (Fin (n+1)) := X i.castSucc-X (Fin.last n)

lemma centerX (n : ℕ) (v : Fin (n+1)) :
    aeval (center n) (pin n v) = X v-X (Fin.last n) := by
  unfold pin
  split
  · rw [aeval_X];rfl
  · have eq : v=Fin.last n := by apply Fin.ext;simp;omega
    rw [map_zero,eq,sub_self]

theorem pinnedIff (G : SimpleGraph (Fin (n+1))) (hd : 3 ≤ d) :
    PC3Refutable (aeval (pin n) '' color3System G) d ↔ PC3Refutable (color3System G) d := by
  constructor
  · intro h
    have inp : ∀ p ∈ aeval (pin n) '' color3System G, Dv (color3System G) d (aeval (center n) p) := by
      rintro _ ⟨p,eq,rfl⟩
      rcases eq with ⟨i,rfl⟩|⟨i,j,e,rfl⟩
      · rw [map_sub,map_pow,aeval_X,map_sub,map_pow,centerX]
        exact diffD G _ _ hd
      · simp only [map_sub,map_pow,map_one,aeval_X,centerX,sub_sub_sub_cancel_right]
        exact edgeD G e (by omega)
    have q := realize (center n) (fun _ => subdeg ..) inp h
    rwa [map_one] at q
  · intro h
    have q := specialize (pin n) (by intro i;unfold pin;split;exact Or.inr ⟨_,rfl⟩;exact Or.inl rfl) h
    rwa [map_one] at q

def pinned95 := aeval (pin 45) '' color3System (genMycielski 9 5)
theorem nineFromCentered (high : PC3Refutable pinned95 6) :
    PC3Refutable (color3System (genMycielski 9 5)) 6 :=
  (pinnedIff (n:=45) _ (by decide)).mp high

theorem threshold (prior : ¬PC3Refutable (color3System (genMycielski 9 4)) 5)
    (short : PC3Refutable pinned95 6) (long : Certificate pinned115 6) :
    Barrier (color3System (genMycielski 9 5)) 5 6 ∧
    ∀ k : ℕ, 11 ≤ k → k%2=1 → Barrier (color3System (genMycielski k 5)) 6 7 := by
  exact ⟨barrier (exactNine prior (nineFromCentered short)).2 (nineFromCentered short),sixToSeven long⟩
end Sect210
end
