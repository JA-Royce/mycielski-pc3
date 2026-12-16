import Grid210
open MvPolynomial PEqualNP.ProofComplexity Research209 Research209.Column
noncomputable section
namespace Sect210.Grid
open I
def seed (s : MS) : K :=
  if s.count a + s.count b + s.count d = 0 ∧ s.card % 2 = 0 then
    (if s.count c = 0 then 1 else if s.count c % 2 = 1 then -1 else 0)
  else 0

lemma seedOk : Ok seed 2 := by
  constructor
  · intro i s _
    have par (n : ℕ) : (n+1+1)%2=n%2 := by omega
    cases i <;> simp [seed,par]
  · intro s _
    have par (n : ℕ) : (n+1+1)%2=n%2 := by omega
    simp [seed,par]
  · intro s hs
    rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 by omega) with h|h|h
    · rw [Multiset.card_eq_zero.mp h];decide
    · obtain ⟨x,rfl⟩ := Multiset.card_eq_one.mp h
      cases x <;> decide
    · obtain ⟨x,y,rfl⟩ := Multiset.card_eq_two.mp h
      cases x <;> cases y <;> decide
end Sect210.Grid
end
